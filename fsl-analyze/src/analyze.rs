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

pub(crate) use fsl_engine_kernel::analyze::accounting;
test_support_public!(pub(crate), mod settlement;);
mod clause_item;
pub(crate) const DEFAULT_CLAUSE_MAX_CANDIDATES: u64 = clause_item::DEFAULT_MAX_CANDIDATES;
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
pub(crate) mod refinement_item;
pub(crate) mod request;
pub(crate) use request::dependency_packages;
pub use request::AssessmentMode;
mod schedule_item;
mod settle_frames;
use settle_frames::{boxed_arm, fallible_arm, settle_reference_output_error, terminal_by};
#[cfg(feature = "engine-probe")]
pub mod statistical_probe;
mod task_product_item;
pub use task_product_item::TaskProductReport;
mod operation_contract_item;

// Type-check the C6 join without installing an execution route. The
// discovery owner remains borrowed until the concrete prefix is lifted.
#[cfg(test)]
mod runtime_contract {
    use super::{EngineReport, ModelCheckRecord, TemporalCounterexample};
    use fsl_engine_kernel::model_check::graph::ProductStateId;
    use fsl_replay_base::model_check::{
        counterexample::{DiscoveryHistory, WitnessEnd, WitnessSelection},
        outcome::{BoundRuntimeOutcome, RuntimeOutcome},
    };
    use ix_trace_rs::trace;

    struct History;

    impl DiscoveryHistory for History {
        type State = ProductStateId;
        type Edge = std::convert::Infallible;
        type Error = std::io::Error;

        fn validate_end(
            &self,
            _: &WitnessSelection<Self::State, Self::Edge>,
        ) -> Result<(), Self::Error> {
            Err(std::io::ErrorKind::InvalidData.into())
        }

        fn reconstruct(_: WitnessEnd<'_, Self>) -> Result<TemporalCounterexample, Self::Error> {
            Err(std::io::ErrorKind::InvalidData.into())
        }
    }

    // Only the concrete engine can publish its own subject/claim/result bundle.
    enum CheckedResult {}
    impl BoundRuntimeOutcome for CheckedResult {
        type Subject = fsl_eval::model_subject::ModelSubject<'static>;
        type Claim = fsl_replay_base::model_check::item::ModelCheckItem<'static>;

        fn subject(&self) -> &Self::Subject {
            match *self {}
        }
        fn claim(&self) -> &Self::Claim {
            match *self {}
        }
        fn outcome(&self) -> &RuntimeOutcome {
            match *self {}
        }
    }

    struct Settlement;

    impl fsl_replay::RuntimeSettlement for Settlement {
        type BoundOutcome = CheckedResult;
        type Record = Box<ModelCheckRecord>;
        type Error = fsl_replay::ModelCheckSettlementError;

        fn settle(
            &mut self,
            _: Self::BoundOutcome,
            _: fsl_foundation::evidence::EvidenceMode,
        ) -> Result<Self::Record, Self::Error> {
            unreachable!("compile-only settlement adapter")
        }
    }

    #[test]
    #[trace("FR-127-AC-22")]
    fn settlement_and_history_types_join_at_the_analyzer() {
        fn bind<H, S>(_: &H, _: &mut S)
        where
            H: DiscoveryHistory<State = ProductStateId>,
            S: fsl_replay::RuntimeSettlement<Record = Box<ModelCheckRecord>>,
        {
            let _compose: fn(Box<ModelCheckRecord>) -> EngineReport = EngineReport::Model;
        }
        bind(&History, &mut Settlement);
    }
}
pub(crate) mod package_input;
pub(crate) use operation_contract_item::read_item as read_contract_item;
pub(crate) mod simulation_item;
mod state_graph_item;
mod timed_item;
mod value_validity_item;
pub(crate) use request::{analyze_bound, AnalyzeExecution};

pub use fsl_replay_base::source_provision::SourceProvision;
pub use request::{
    analyze, analyze_with_evidence, ClaimItem, ClaimRefusal, CompositionItem, FiniteHyperItem,
    HybridItem, ItemForm, ItemOptions, NegotiatedItem, ProbabilisticItem, ProbabilisticLimits,
    ProvisionRefusal, TemporalItem,
};

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_exact::{Bounds, Cancel, ObjectReference, PhysicalStop, Stop, ValueLimits};
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
pub use fsl_engine_kernel::model_check::runtime_contract::ExecutedRouteClass;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ExpansionLimits, SubjectRunLimits};
use fsl_eval::simulation::protocol::ProtocolTransition;
use fsl_foundation::budget::{Budget, DiagnosticGrant};
use fsl_foundation::diagnostic::exit_category_of;
use fsl_foundation::{BackendId, RequestIndex, Setting};
use fsl_package::CheckedPackage;
use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
use fsl_replay::planner::InterfaceMismatchWire;
use fsl_replay::settle::TerminalRecordSettlement;
use fsl_replay::statistical::StatisticalRecord;
use fsl_replay::CertificationPolicy;
use fsl_replay::{
    CounterexampleKind, CounterexampleWireError, OutcomeItemError, TemporalCounterexample,
};
use fsl_replay::{
    DeclineCode, IncompleteCause, ModelCheckRecord, Operation, OutcomeDiagnostic, OutcomeDocument,
    OutcomeItem, OutcomeStage, ProofRefusalCause, TerminalRecord, TerminalValue,
};
use fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail;
use fsl_route::routing::RouteDisposition;
use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, RegistrationRefusal};
use fsl_route::{NegotiationCause, NegotiationOutcome};
#[cfg(any(test, feature = "test-support"))]
use fsl_semantics::check::ALL_CAPABILITIES;
use fsl_semantics::check::{capability_applies_to_declaration, capability_wire};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{AdmissionFailure, ObservationLimits};
use ix_trace_rs::implements;

use crate::engine_kernel::admission_refusal::admission_refusal;
#[cfg(feature = "test-support")]
pub use crate::engine_kernel::claim_identity::claim_identity;
pub use clause_item::temporal_mutation;
pub(crate) use clause_item::{
    clock_selections, read_package, request_and_envelope, request_and_envelope_model_subject,
    trace_replay_data, ReplayShape, WireParts,
};
pub use clause_item::{
    ClauseExplorationLimits, ClauseItemRefusal, ClauseSubject, PackageClauseSubject,
    CLAUSE_TRANSCRIPT,
};
pub use derived_item::{deadlock_model_item, PackageDeadlockSubject};
pub(crate) use derived_item::{derived_target, NoLetters};
#[cfg(feature = "test-support")]
pub use diagnostics::{
    try_project_native_protocol_record, try_record_native_protocol_record,
    NativeCauseProtocolRecord, NativeProtocolRecord, RecordedProtocolRecord,
};
#[cfg(feature = "test-support")]
pub use exact::{
    acyclic_model_graph, acyclic_model_graph_with_identity, admit_cyclic_eventual_subject,
    admit_cyclic_eventual_subject_with_identity, admit_expected_reward_subject,
    admit_expected_reward_subject_with_identity, admit_fair_profile,
    exact_probabilistic_item_chain_tampered, exact_probabilistic_item_tampered,
    exact_probabilistic_item_witness_tampered, fairness_records, long_run_document,
    long_run_subject, proof_members, settle_exact_engine_report, weighted_long_run_document,
    write_timed_fair_document, LongRunSubject,
};
#[cfg(feature = "test-support")]
pub use exact::{claim_binding, monitor_context};
#[cfg(feature = "test-support")]
pub use exact::{
    cyclic_mdp_proof_document, partial_lower_proof_document, probability_proof_document,
};
pub use exact::{
    exact_probabilistic_item, exact_probabilistic_item_with_evidence, ExactProbabilityEvidence,
};
#[cfg(feature = "test-support")]
pub use exact::{
    measure_objective, measure_product_key, measure_rank, on_each_outcome, MeasureSelection, OnEach,
};
pub use invariant_item::{PackageInvariantSubject, PackageItemInputs};
pub(crate) use items::admission;
pub(crate) use items::model_settlement_refusal;
pub use items::{
    derived_model_item, derived_protocol_item, derived_zone_item, hyper_form_item, model_item,
    protocol_item, statistical_item, timed_refinement_item, zone_item, DerivedItemMismatch,
    ModelItem, ProtocolItem, TimedEvidence, TimedItem, TimedRefinementItem,
};
#[cfg(feature = "test-support")]
pub use items::{settle_protocol_item_retaining_native, ProtocolSettlementInputs};
pub use operation_contract_item::contract_item;
pub(crate) use operation_contract_item::{
    package_contract_item, package_simulation_item, package_step_relation_item,
};
pub use simulation_item::{SimulationItem, SimulationMode, SimulationSelection};
#[cfg(feature = "test-support")]
pub use state_graph_item::AlterEvidence;
pub use state_graph_item::PackageStateGraphSubject;
pub use value_validity_item::value_item;
pub(crate) use value_validity_item::{incomplete_input, invalid_input, value_item_in};

use crate::provider::{
    ExternalProvider, ProviderOptions, ProviderRegistrationCause, ProviderRegistrationRefusal,
    ProviderReport,
};
use crate::{contract_check, model_check, statistical, value_check, zone_check};
use fsl_replay::settle::zone_check::ZoneCheckRecord;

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
    native_compiler: Option<std::sync::Arc<dyn fsl_eval::simulation::NativeKernelCompiler>>,
    /// The code that decides this engine's results (FSpec FR-331).
    tool: BackendTool,
    /// The external provider an [`Engine::external`] engine decides items
    /// with; absent for the in-process engines.
    provider: Option<std::sync::Arc<dyn ExternalProvider>>,
    /// The application host selected this provider as its linked SMT adapter.
    trusted_linked_smt_grant: bool,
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
            trusted_linked_smt_grant: false,
            hybrid: None,
            native_compiler: None,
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
            trusted_linked_smt_grant: false,
            hybrid: Some(provider.into()),
            native_compiler: None,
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
            trusted_linked_smt_grant: false,
            hybrid: Some(std::sync::Arc::new(fsl_hybrid_reference::ReferenceProvider)),
            native_compiler: None,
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
            trusted_linked_smt_grant: false,
            hybrid: Some(std::sync::Arc::new(fsl_hybrid_reference::ReferenceProvider)),
            native_compiler: None,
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
            trusted_linked_smt_grant: false,
            hybrid: None,
            native_compiler: None,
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
            trusted_linked_smt_grant: false,
            hybrid: None,
            native_compiler: None,
            hybrid_exchange: None,
            tool,
        })
    }

    /// Register the application's installed linked SMT adapter under the
    /// ordinary external-provider contract. The trusted host grants exact
    /// model admission authority to this specific first-party linked
    /// provider for the supported bounded temporal fragment. FSL prepares
    /// the selected query and owns its settlement and replay.
    ///
    /// # Errors
    /// Returns the same registration refusals as [`Self::external`].
    pub fn trusted_linked_smt(
        descriptor: BackendDescriptor,
        tool: BackendTool,
        provider: Box<dyn ExternalProvider>,
    ) -> Result<Self, ProviderRegistrationRefusal> {
        let mut engine = Self::external(descriptor, tool, provider)?;
        engine.trusted_linked_smt_grant = engine.descriptor.origin() == ProviderOrigin::Linked
            && engine.descriptor.party() == fsl_route::ProviderParty::FirstParty
            && engine
                .descriptor
                .advertises()
                .any(|pair| pair == (Capability::TemporalSatisfaction, Mode::Bounded));
        Ok(engine)
    }

    /// Whether the application host granted this engine exact model admission.
    pub(crate) fn has_trusted_linked_smt_grant(&self) -> bool {
        self.trusted_linked_smt_grant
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

    /// The FR-331 manifest member of this registered engine, including its
    /// existing tool and advertised capability pairs.
    pub fn manifest_wire(&self) -> serde_json::Value {
        hybrid_process::descriptor_wire(&self.descriptor, &self.tool)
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
        let advertisements = ALL_CAPABILITIES
            .iter()
            .map(|kind| (Some(capability_wire(*kind)), Some(Mode::Bounded.to_wire())))
            .collect::<Vec<_>>();
        Self::new(
            fsl_route::descriptor_from_manifest(
                Candidate::new(BackendId::new(id)),
                ProviderOrigin::Linked,
                fsl_route::ProviderParty::FirstParty,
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
        fsl_route::ProviderParty::FirstParty,
        [Mode::Bounded, Mode::Unbounded].map(|mode| {
            (
                Some(capability_wire(Capability::TemporalSatisfaction)),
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
        fsl_route::ProviderParty::FirstParty,
        [
            (
                Some(capability_wire(Capability::ValueValidity)),
                Some(Mode::Bounded.to_wire()),
            ),
            (
                Some(capability_wire(Capability::TemporalSatisfaction)),
                Some(Mode::Bounded.to_wire()),
            ),
            (
                Some(capability_wire(Capability::TemporalSatisfaction)),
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
pub use fsl_replay::{checked_subject, subject_binding};

/// [`checked_subject`] of a producer's model subject, with its proof bounds.
pub fn checked_model_subject<'a>(
    subject: &fsl_eval::model_subject::ModelSubject<'a>,
    exec: &EvalContext<'_>,
) -> Result<Option<fsl_replay::CheckedSubject<'a>>, filament_exact::Stop> {
    let proof_bounds = subject
        .proof_bounds
        .iter()
        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(fsl_replay::checked_subject(
        &subject.simulation,
        proof_bounds,
    ))
}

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

/// Copy replay document bytes under the originating request's storage owner.
/// Bytes are copied exactly in the order the supplied iterator yields them.
///
/// # Errors
/// Returns the actual stop, a checked-size overflow, or a host allocation failure.
#[implements("FR-128-AC-20")]
pub fn copy_replay_documents<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
    ctx: &EvalContext<'_>,
) -> Result<(Vec<Vec<u8>>, filament_exact::StorageLease), fsl_replay::ReplayRefusal> {
    let mut output = Vec::new();
    let mut storage = ctx
        .builder()
        .reserve(0)
        .map_err(fsl_replay::ReplayRefusal::ValueMaterialization)?;
    for bytes in documents {
        append_replay_document(&mut output, bytes, &mut storage, ctx)?;
    }
    Ok((output, storage))
}

fn reserve_replay_slot(
    output: &mut Vec<Vec<u8>>,
    initialized: usize,
    storage: &mut filament_exact::StorageLease,
    ctx: &EvalContext<'_>,
) -> Result<(), fsl_replay::ReplayRefusal> {
    use fsl_replay::ReplayRefusal;
    let requested = output
        .len()
        .checked_add(1)
        .and_then(|len| len.checked_mul(std::mem::size_of::<Vec<u8>>()))
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    ctx.bounds()
        .poll()
        .map_err(ReplayRefusal::ValueMaterialization)?;
    let reserved = storage
        .bytes()
        .checked_add(filament_exact::length_amount(initialized))
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    storage
        .resize(reserved)
        .map_err(ReplayRefusal::ValueMaterialization)?;
    output
        .try_reserve_exact(1)
        .map_err(|_| ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested })
}

fn append_replay_document(
    output: &mut Vec<Vec<u8>>,
    bytes: &[u8],
    storage: &mut filament_exact::StorageLease,
    ctx: &EvalContext<'_>,
) -> Result<(), fsl_replay::ReplayRefusal> {
    use fsl_replay::ReplayRefusal;
    let initialized = std::mem::size_of::<Vec<u8>>()
        .checked_add(bytes.len())
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    reserve_replay_slot(output, initialized, storage, ctx)?;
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

fn replay_documents(
    binding: &SubjectBinding<'_>,
    ctx: &EvalContext<'_>,
) -> Result<(Vec<Vec<u8>>, filament_exact::StorageLease), fsl_replay::ReplayRefusal> {
    let mut output = Vec::new();
    let mut storage = ctx
        .builder()
        .reserve(0)
        .map_err(fsl_replay::ReplayRefusal::ValueMaterialization)?;
    for document in binding.packages.values() {
        let measured = fsl_replay::measure_replay_document(
            document.tree(),
            ctx.bounds(),
            fsl_replay::ReplayRefusal::ValueMaterialization,
        )?;
        let initialized = std::mem::size_of::<Vec<u8>>()
            .checked_add(measured.byte_len())
            .ok_or(fsl_replay::ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
        reserve_replay_slot(&mut output, initialized, &mut storage, ctx)?;
        output.push(measured.write()?);
    }
    for bytes in binding.snapshots.values() {
        if !document::effect_decision::is_receipt(bytes)
            .map_err(document::effect_decision::ReceiptError::into_replay_error)?
        {
            append_replay_document(&mut output, bytes, &mut storage, ctx)?;
        }
    }
    Ok((output, storage))
}

/// Model bounds recorded as exact FR-331 accounting counts. This includes
/// the spill ceiling because EN-1 reports the supplied byte count.
const MODEL_CHECK_COUNTS: [Setting; 11] = [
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
    Setting::ModelCheckSpillMemoryCeilingBytes,
];

/// The analysis-item engine settings a caller can pass to `analyze`, and to
/// `monitor` beside routed `items`, that the item adapters enforce (FR-255
/// "Lifecycle caller-limit coverage"). A setting joins this list when its
/// engine reads the caller's bound. `certificate_check.max_rank` is the one
/// exception: it is accepted and carried in [`EngineBounds`], but no engine
/// in this repository reads it yet (FR-255 states only that it is carried).
/// `plan_search.*` is never listed: neither operation executes it.
pub const ENGINE_SETTINGS: [Setting; 60] = {
    let mut settings = [Setting::IdentityInputBytes; 60];
    settings[1] = Setting::ExpansionMaxCandidates;
    let (_, engines) = settings.split_at_mut(2);
    let (counts, other) = engines.split_at_mut(MODEL_CHECK_COUNTS.len());
    counts.copy_from_slice(&MODEL_CHECK_COUNTS);
    other.copy_from_slice(&[
        Setting::HybridMaxSolverSteps,
        Setting::HybridMaxSolverTime,
        Setting::SmtMaxSolverSteps,
        Setting::SmtMaxSolverTime,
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
        Setting::TaskProductMaxWork,
        Setting::AnalysisRetainedBytes,
        Setting::AnalysisPackingWorkspaceBytes,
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
        Setting::ExactProbMaxStateEdgeVisits,
        Setting::ExactProbMaxClocks,
        Setting::ExactProbMaxClockScale,
        Setting::ExactProbMaxClockCap,
        Setting::StatisticalMaxSamples,
        Setting::StatisticalMaxDraws,
        Setting::StatisticalMaxCycleSteps,
        Setting::StatisticalMaxSampleSteps,
        Setting::CertificateCheckMaxRank,
        Setting::ModelCheckNativeExecutionCandidateTileRows,
        Setting::ModelCheckNativeExecutionCandidateTileBytes,
        Setting::ModelCheckNativeExecutionStagedOutputSlots,
        Setting::ModelCheckNativeExecutionStagedOutputBytes,
        Setting::ModelCheckNativeExecutionMergeWorkspaceBytes,
        Setting::ModelCheckNativeExecutionParentTaskDescriptors,
    ]);
    settings
};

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

    /// The caller's optional capacity for a typed model product workspace.
    #[must_use]
    #[implements("FR-255-AC-82")]
    pub fn packing_workspace_bytes(&self) -> Option<u64> {
        self.get(Setting::AnalysisPackingWorkspaceBytes)
    }

    /// The published native execution defaults at the analysis boundary.
    ///
    /// An explicit override requires a search that enforces these capacities.
    #[must_use]
    #[implements("FR-255-AC-83")]
    pub fn native_execution_limits(
        &self,
    ) -> fsl_foundation::native_execution_limits::NativeExecutionLimitsV1 {
        use fsl_foundation::native_execution_limits::{
            NativeExecutionLimit as Resource, NativeExecutionLimitsV1,
        };

        let mut limits = NativeExecutionLimitsV1::default();
        for resource in Resource::ALL {
            if let Some(bound) = self.get(resource.setting()) {
                match resource {
                    Resource::CandidateTileRows => limits.candidate_tile_rows = bound,
                    Resource::CandidateTileBytes => limits.candidate_tile_bytes = bound,
                    Resource::StagedOutputSlots => limits.staged_output_slots = bound,
                    Resource::StagedOutputBytes => limits.staged_output_bytes = bound,
                    Resource::MergeWorkspaceBytes => limits.merge_workspace_bytes = bound,
                    Resource::ParentTaskDescriptors => limits.parent_task_descriptors = bound,
                }
            }
        }
        limits
    }

    /// The caller's admitted solver bounds over the existing FR-315 defaults.
    #[implements("FR-315-AC-42")]
    pub(crate) fn smt_run_limits(&self) -> fsl_replay::SmtRunLimits {
        let defaults = fsl_replay::SmtRunLimits::default();
        fsl_replay::SmtRunLimits {
            max_solver_steps: self
                .get(Setting::SmtMaxSolverSteps)
                .unwrap_or(defaults.max_solver_steps),
            max_solver_time: self
                .get(Setting::SmtMaxSolverTime)
                .unwrap_or(defaults.max_solver_time),
        }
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
    /// [`AnalyzeRefusal::EngineConflict`], [`AnalyzeRefusal::CallerBound`], or
    /// [`AnalyzeRefusal::ProtocolSelection`] for an incomplete obligation scan.
    #[implements("FR-255-AC-25", "FR-255-AC-49")]
    #[implements("FR-224-AC-9")]
    pub fn admit_items(
        &self,
        selections: &[document::ItemSelection],
        resolved: &[document::ResolvedItem],
        timed: impl Fn(&OccurrenceKey) -> bool,
    ) -> Result<(), AnalyzeRefusal> {
        self.admit_bounds()?;
        for item in resolved {
            if let document::ResolvedItem::SelectionStopped(stop, bound) = item {
                return Err(AnalyzeRefusal::ProtocolSelection {
                    stop: stop.clone(),
                    bound: *bound,
                });
            }
        }
        if let Some((position, setting)) = self
            .conflict(selections)
            .or_else(|| self.resolved_conflict(selections, resolved, timed))
        {
            return Err(AnalyzeRefusal::EngineConflict { position, setting });
        }
        Ok(())
    }

    #[implements("FR-255-AC-71")]
    fn admit_resolved_spill(
        &self,
        resolved: &[document::ResolvedItem],
        invariant: impl Fn(&OccurrenceKey) -> bool,
    ) -> Result<(), AnalyzeRefusal> {
        self.admit_spill(
            resolved.iter().filter_map(|resolved| match resolved {
                document::ResolvedItem::Claim(claim) if !claim.unrouted => Some((
                    &claim.item,
                    claim.item.candidates.as_slice(),
                    !claim.subject.initial_states.is_empty(),
                )),
                _ => None,
            }),
            invariant,
        )
    }

    /// A caller ceiling needs at least one search. The resolved candidates
    /// already reflect the timing and invariant tie rules. A recording checks
    /// a supplied history, even when it has the same protocol binding.
    #[implements("FR-255-AC-71")]
    fn admit_spill<'a>(
        &self,
        mut items: impl Iterator<Item = (&'a ClaimItem, &'a [Candidate], bool)>,
        invariant: impl Fn(&OccurrenceKey) -> bool,
    ) -> Result<(), AnalyzeRefusal> {
        if self
            .get(Setting::ModelCheckSpillMemoryCeilingBytes)
            .is_none()
        {
            return Ok(());
        }
        if items.any(|(item, candidates, model)| {
            candidates.iter().any(|candidate| {
                Self::state_search(item, candidate, |claim| model && invariant(claim))
            })
        }) {
            Ok(())
        } else {
            Err(AnalyzeRefusal::UnsupportedSpill)
        }
    }

    #[implements("FR-255-AC-71", "FSpec-FR-331-AC-75")]
    fn state_search(
        item: &ClaimItem,
        candidate: &Candidate,
        invariant: impl Fn(&OccurrenceKey) -> bool,
    ) -> bool {
        use fsl_route::request::ItemKind;
        let backend = match (item.kind, &item.form) {
            (Capability::GlobalConformance, Some(ItemForm::Temporal(form)))
                if item.options.recording.is_none()
                    && matches!(
                        form.item_kind,
                        ItemKind::Formula | ItemKind::DeadlockFreedom
                    ) =>
            {
                crate::protocol_analysis::manifest::BACKEND_ID
            }
            (Capability::TemporalSatisfaction, Some(ItemForm::Temporal(form)))
                if form.item_kind != ItemKind::TimeLockFreedom =>
            {
                crate::model_check::manifest::BACKEND_ID
            }
            (Capability::OperationContract, _) if invariant(&item.claim) => {
                crate::model_check::manifest::BACKEND_ID
            }
            _ => return false,
        };
        candidate.id().as_str() == backend
    }

    #[implements("FSpec-FR-331-AC-75")]
    fn source_invariant(package: &CheckedPackage, claim: &OccurrenceKey) -> bool {
        package.checked().state_clauses().iter().any(|clause| {
            clause.is_invariant()
                && clause.identity() == claim.node()
                && clause.claim() == claim.origin()
        })
    }

    /// [`EngineBounds::admit_items`] over a source package, whose models say
    /// which claim is timed.
    ///
    /// # Errors
    ///
    /// As [`EngineBounds::admit_items`], plus [`AnalyzeRefusal::UnsupportedSpill`]
    /// when a caller ceiling has no search.
    #[implements("FR-255-AC-71")]
    pub fn admit_source_items(
        &self,
        package: &CheckedPackage,
        binding: &SubjectBinding<'_>,
        selections: &[document::ItemSelection],
        resolved: &[document::ResolvedItem],
    ) -> Result<(), AnalyzeRefusal> {
        self.admit_items(selections, resolved, |claim| {
            document::claim_timed(package, claim, binding)
        })?;
        self.admit_resolved_spill(resolved, |claim| Self::source_invariant(package, claim))
    }

    /// Refuse caller bounds outside the model accounting count domain or
    /// the hybrid budget domain before running an item.
    ///
    /// # Errors
    ///
    /// [`AnalyzeRefusal::CallerBound`] naming the setting.
    #[implements("FR-255-AC-49")]
    pub fn admit_bounds(&self) -> Result<(), AnalyzeRefusal> {
        self.hybrid_budget(fsl_replay::SolverBudget::default())?;
        self.admit_smt_bounds()?;
        // FR-255's model-check engine rows are FR-331 counts. Preserve
        // zero witness samples and leave unrelated u64 allowances alone.
        for setting in MODEL_CHECK_COUNTS {
            let Some(value) = self.get(setting) else {
                continue;
            };
            if (value == 0 && setting.is_positive_count())
                || fsl_replay::outcome::accounting::AccountingCount::new(value).is_err()
            {
                return Err(AnalyzeRefusal::CallerBound {
                    setting,
                    refusal: fsl_replay::BudgetRefusal::OutOfDomain(setting.name()),
                });
            }
        }
        Ok(())
    }

    #[implements("FR-315-AC-42")]
    pub(crate) fn admit_smt_bounds(&self) -> Result<(), AnalyzeRefusal> {
        for setting in [Setting::SmtMaxSolverSteps, Setting::SmtMaxSolverTime] {
            if self.get(setting).is_some_and(|value| {
                value == 0 || fsl_replay::outcome::accounting::AccountingCount::new(value).is_err()
            }) {
                return Err(AnalyzeRefusal::CallerBound {
                    setting,
                    refusal: fsl_replay::BudgetRefusal::OutOfDomain(setting.name()),
                });
            }
        }
        Ok(())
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
    #[implements("FR-255-AC-25")]
    fn stated(&self, item: &document::ItemSelection) -> Vec<Setting> {
        use Setting as S;
        let mut stated = Vec::new();
        if let Some(limits) = item.temporal.as_ref().and_then(|temporal| temporal.limits) {
            if limits.max_solver_steps.is_some() {
                stated.push(S::SmtMaxSolverSteps);
            }
            if limits.max_solver_time.is_some() {
                stated.push(S::SmtMaxSolverTime);
            }
        }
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
        if let Some(probabilistic) = &item.probabilistic_input {
            // Preserve raw member presence for malformed values, while also
            // deriving presence from typed values. Library callers may build
            // a valid typed selection without the edge-populated presence list.
            for (field, setting) in [
                (
                    document::ProbabilisticLimitField::MaxStates,
                    S::ExactProbMaxStates,
                ),
                (
                    document::ProbabilisticLimitField::MaxTransitions,
                    S::ExactProbMaxTransitions,
                ),
                (
                    document::ProbabilisticLimitField::MaxAutomatonStates,
                    S::ExactProbMaxAutomatonStates,
                ),
                (
                    document::ProbabilisticLimitField::MaxIterations,
                    S::ExactProbMaxIterations,
                ),
                (
                    document::ProbabilisticLimitField::PrecisionBits,
                    S::ExactProbPrecisionBits,
                ),
                (
                    document::ProbabilisticLimitField::MaxPrecisionBits,
                    S::ExactProbMaxPrecisionBits,
                ),
                (
                    document::ProbabilisticLimitField::MaxRationalBits,
                    S::ExactProbMaxRationalBits,
                ),
                (
                    document::ProbabilisticLimitField::MaxPolicyIterations,
                    S::ExactProbMaxPolicyIterations,
                ),
                (
                    document::ProbabilisticLimitField::MaxWitnessPaths,
                    S::ExactProbMaxWitnessPaths,
                ),
                (
                    document::ProbabilisticLimitField::MaxClocks,
                    S::ExactProbMaxClocks,
                ),
                (
                    document::ProbabilisticLimitField::MaxClockScale,
                    S::ExactProbMaxClockScale,
                ),
                (
                    document::ProbabilisticLimitField::MaxClockCap,
                    S::ExactProbMaxClockCap,
                ),
                (
                    document::ProbabilisticLimitField::MaxSamples,
                    S::StatisticalMaxSamples,
                ),
                (
                    document::ProbabilisticLimitField::MaxDraws,
                    S::StatisticalMaxDraws,
                ),
                (
                    document::ProbabilisticLimitField::MaxCycleSteps,
                    S::StatisticalMaxCycleSteps,
                ),
                (
                    document::ProbabilisticLimitField::MaxSampleSteps,
                    S::StatisticalMaxSampleSteps,
                ),
            ] {
                let typed_stated = probabilistic
                    .selection
                    .as_ref()
                    .is_ok_and(|selection| typed_probabilistic_limit_stated(selection, field));
                if probabilistic.stated_limits.contains(&field) || typed_stated {
                    stated.push(setting);
                }
            }
        }
        stated
    }
}

#[implements("FR-255-AC-25")]
fn typed_probabilistic_limit_stated(
    selection: &document::ProbabilisticSelection,
    field: document::ProbabilisticLimitField,
) -> bool {
    use document::ProbabilisticLimitField as F;
    if field == F::MaxSampleSteps
        && selection
            .timed_sampling
            .is_some_and(|sampling| sampling.max_sample_steps.is_some())
    {
        return true;
    }
    let Some(limits) = selection.limits.as_ref() else {
        return false;
    };
    let exact = limits.exact.as_ref().is_ok_and(|exact| match field {
        F::MaxStates => exact.max_states.is_some(),
        F::MaxTransitions => exact.max_transitions.is_some(),
        F::MaxAutomatonStates => exact.max_automaton_states.is_some(),
        F::MaxIterations => exact.max_iterations.is_some(),
        F::PrecisionBits => exact.precision_bits.is_some(),
        F::MaxPrecisionBits => exact.max_precision_bits.is_some(),
        F::MaxRationalBits => exact.max_rational_bits.is_some(),
        F::MaxPolicyIterations => exact.max_policy_iterations.is_some(),
        F::MaxWitnessPaths => exact.max_witness_paths.is_some(),
        F::MaxClocks => exact.max_clocks.is_some(),
        F::MaxClockScale => exact.max_clock_scale.is_some(),
        F::MaxClockCap => exact.max_clock_cap.is_some(),
        F::MaxSamples | F::MaxDraws | F::MaxCycleSteps | F::MaxSampleSteps => false,
    });
    let statistical = limits
        .statistical
        .as_ref()
        .is_ok_and(|statistical| match field {
            F::MaxSamples => statistical.max_samples.is_some(),
            F::MaxDraws => statistical.max_draws.is_some(),
            F::MaxCycleSteps => statistical.max_cycle_steps.is_some(),
            F::MaxSampleSteps => false,
            _ => false,
        });
    exact || statistical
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
    pub fn item_budget(&self, cancel: &Cancel) -> Budget {
        Budget::from_settings(self, cancel)
    }
}

/// The owned value bounds of one route, which carry the request's cancel
/// handle.
///
/// A route root holds one and builds its [`EvalContext`] over it; nested work
/// borrows that context and never builds one of its own.
#[derive(Debug)]
pub struct RouteRoot {
    bounds: Bounds,
}

impl RouteRoot {
    /// The bounds of a route running under `value` limits and `cancel`.
    pub(crate) fn new(value: ValueLimits, cancel: &Cancel) -> Self {
        Self {
            bounds: fsl_replay_spine::route::route_bounds(value, cancel),
        }
    }

    /// The execution context of the route, which nested work borrows.
    pub fn exec(&self) -> EvalContext<'_> {
        let mut storage = filament_eval::StorageLimits::default();
        // The route builds under the published `storage.builder_bytes` bound:
        // a bounded expansion reaches its candidate bound before the builder
        // owner refuses.
        if let Some(bound) = Setting::StorageBuilderBytes.default_bound() {
            storage.builder_bytes = bound;
        }
        fsl_replay_spine::route::route_ctx(&self.bounds, storage)
    }
}

/// The context that writes and binds records the run has settled. A settled
/// record survives a cancellation or deadline that trips while it is written
/// (FR-276), so writing it is bounded by the run's value limits and storage
/// ledger, not by the run's cancel handle.
struct SettledProjection {
    bounds: Bounds,
    storage: filament_exact::StorageBudget,
}

impl SettledProjection {
    #[implements("FR-276-AC-4")]
    fn of(exec: &EvalContext<'_>) -> Self {
        Self {
            bounds: Bounds::new(*exec.bounds().limits(), Cancel::new()),
            storage: exec.builder().clone(),
        }
    }

    fn exec(&self) -> EvalContext<'_> {
        fsl_replay_spine::route::route_ctx_with_owner(
            &self.bounds,
            self.storage.clone(),
            self.bounds.cancel(),
        )
    }
}

/// The caller's shared value, observation, normalization and
/// deadline limits for one analyze request (FR-277, FR-281).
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
    /// Exercise selection independently of item execution settings.
    #[cfg(feature = "test-support")]
    pub protocol_selection_bound: Option<u64>,
    /// Explicit request-wide diagnostic policy, separate from semantic budgets.
    /// Absence supplies no diagnostic allowance and establishes no completion.
    pub diagnostics: Option<fsl_foundation::budget::DiagnosticGrant>,
    /// The model-subject limits: the snapshot observation and model
    /// normalization budgets, the work of each model expansion
    /// (`expansion.max_candidates`) and the ceiling on the canonical bytes of
    /// each package emission the analysis makes (`emit.output_bytes`,
    /// FR-264 Behavior 5).
    pub subject: SubjectRunLimits,
    /// The eight value limits every route of the request evaluates under.
    pub value: ValueLimits,
    /// The live evaluation occurrence ceiling for model-check clauses.
    pub evaluation: filament_eval::SessionLimits,
    /// The state exploration and trace length of a `model_based_test` plan
    /// step; an `analyze` item's own `simulation` member keeps its settings.
    pub simulation: SimulationLimits,
    /// The most model-domain positions of a model-based test. It has no
    /// FR-255 setting and is not the trace-step limit.
    pub position_limit: u64,
    /// The operation deadline in milliseconds, if one was supplied.
    pub deadline: DeadlineSupply,
    /// The strict reader's ceilings on each package the analysis reads back
    /// (`i2.*`, FR-255 "Lifecycle caller-limit coverage").
    pub read: fsl_package_base::V2ReadLimits,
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
    /// The execution context of one route of this request. The request's
    /// cancel handle, armed by the frontend's deadline, is the context's
    /// cancel handle, so every poll and kernel operation observes it.
    pub fn route_root(&self, cancel: &Cancel) -> RouteRoot {
        RouteRoot::new(self.value, cancel)
    }

    /// Search options shared by request identity and EN-1 execution.
    /// An explicit caller ceiling overrides the typed search option.
    #[must_use]
    #[implements("FR-255-AC-49")]
    pub fn effective_model_check_search(&self) -> ModelCheckSearchOptions {
        ModelCheckSearchOptions {
            spill_memory_ceiling_bytes: self
                .engines
                .get(Setting::ModelCheckSpillMemoryCeilingBytes)
                .or(self.model_check_search.spill_memory_ceiling_bytes),
            ..self.model_check_search
        }
    }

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
    #[implements("FR-281-AC-26", "FR-255-AC-63")]
    #[implements("FR-226-AC-13")]
    #[must_use]
    pub fn published(deadline: DeadlineSupply) -> Self {
        let read = fsl_package_base::V2ReadLimits::bounded(
            fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT,
        );
        Self {
            #[cfg(feature = "test-support")]
            protocol_selection_bound: None,
            diagnostics: None,
            value: fsl_foundation::default_value_limits(),
            evaluation: filament_eval::SessionLimits {
                live_occurrences: fsl_foundation::setting::DEFAULT_LIVE_OCCURRENCES,
                ..filament_eval::SessionLimits::default()
            },
            subject: SubjectRunLimits {
                observation: ObservationLimits::default(),
                normalization: ModelNormalizationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: const {
                        Setting::ExpansionMaxCandidates
                            .default_bound()
                            .expect("FR-255 tabulates a default")
                    },
                },
                // One source for the I2 read limits: `read` states them and
                // `emit` carries them to the model-check read-back
                // (FR-255-AC-24).
                emit: fsl_package_base::EmitLimits::new(
                    fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT,
                )
                .with_read(read),
            },
            simulation: SimulationLimits::default(),
            position_limit: crate::plan::MODEL_BASED_POSITIONS,
            deadline,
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
    exec: &EvalContext<'_>,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    if certification == CertificationPolicy::RequireCertified {
        let projection = SettledProjection::of(exec);
        let exec = &projection.exec();
        for index in 0..records.len() {
            let original = records.swap_remove(index);
            let result = original.require_certified(exec);
            let (record, failure) = match result {
                Ok(record) => (record, None),
                Err((record, failure)) => (*record, Some(failure)),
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
    /// The route context retained for any later document projection.
    pub(crate) route_root: RouteRoot,
    pub(crate) recording_settlements: Vec<RecordingSettlement>,
    /// The funded recording rows of each recording item, by request index.
    pub shared_recording_outputs:
        std::collections::BTreeMap<RequestIndex, fsl_replay::outcome::SharedRecordingOutput>,
    /// The per-item outcomes.
    pub records: Vec<TerminalRecord>,
    /// Original native output owners retained by request index for the document writer.
    pub(crate) precomputed_outcomes: PrecomputedOutcomes,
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

pub(crate) type PrecomputedOutcomes = std::collections::BTreeMap<RequestIndex, PrecomputedOutcome>;

#[derive(Debug)]
pub(crate) enum PrecomputedOutcome {
    /// A native item already admitted before H and consumed once by the writer.
    Item(Option<Result<OutcomeItem, OutcomeItemError>>),
    /// The original admitted accounting after first-party linked SMT settlement.
    LinkedSmtAccounting {
        backend: BackendId,
        accounting: ItemAccounting,
    },
}

/// The node graphs of the packages a run analyzed, which index the node ids of
/// its result document (FSpec FR-322 "Operand index segments"): the request's
/// own package and, for each item over a dependency, that dependency.
#[derive(Clone)]
pub struct DocumentGraphs {
    /// The graph of the request's own admitted package.
    pub own: Result<fsl_package_base::wire_id::WireGraph, GraphUnavailable>,
    /// The graph of each admitted dependency package of the request, by its
    /// package identity text: the graph an item over that dependency, and
    /// every id that names one of its nodes, indexes (FSpec FR-322).
    pub dependencies: std::collections::BTreeMap<
        String,
        Result<fsl_package_base::wire_id::WireGraph, GraphUnavailable>,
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
    EmitRefused(Box<fsl_package_base::EmitRefusal>),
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
    pub(crate) fn of_not_admitted(refusal: Option<Box<fsl_package_base::EmitRefusal>>) -> Self {
        refusal.map_or(Self::NotEmitted, Self::EmitRefused)
    }
}

impl DocumentGraphs {
    /// The graph of the package whose emission is `bytes`.
    pub fn of_bytes(
        bytes: &[u8],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        fsl_package_base::wire_id::WireGraph,
        fsl_package_base::wire_id::BoundedWireGraphError,
    > {
        fsl_package_base::wire_id::WireGraph::read_package_bytes_with_identity_bounds(
            bytes, identity, bounds, storage,
        )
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
        emit: fsl_package_base::EmitLimits,
        read_limits: fsl_package_base::V2ReadLimits,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &Cancel,
    ) -> Result<fsl_package_base::wire_id::WireGraph, AnalyzeRefusal> {
        Self::of_package_with_temporal_selections(
            package,
            packages,
            emit,
            read_limits,
            identity,
            cancel,
            &[],
        )
    }

    /// The original graph under the selections retained by the source call.
    ///
    /// # Errors
    /// Preserves strict admission, allocation and unavailable-graph refusals.
    #[implements("FR-621-AC-31", "FR-960-AC-5")]
    pub fn of_package_with_temporal_selections(
        package: &CheckedPackage,
        packages: &fsl_semantics::model::intake::ModelPackageInput,
        emit: fsl_package_base::EmitLimits,
        read_limits: fsl_package_base::V2ReadLimits,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &Cancel,
        selections: &[fsl_package_base::TemporalClockSelection],
    ) -> Result<fsl_package_base::wire_id::WireGraph, AnalyzeRefusal> {
        let (package_read, retained) = crate::provider::read_package_with_graph(
            package,
            packages,
            emit,
            read_limits,
            selections,
            cancel,
        );
        match package_read {
            Ok(read) => {
                use fsl_package_base::wire_id::BoundedWireGraphError;
                // The graph is analysis working storage, not a second read.
                let root = RouteRoot::new(read_limits.value_limits(), cancel);
                let exec = root.exec();
                Self::of_bytes(
                    read.emission().package().bytes(),
                    identity,
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(|error| match error {
                    BoundedWireGraphError::Stop(stop) => {
                        AnalyzeRefusal::Document(AdmissionFailure::Stopped(stop))
                    }
                    BoundedWireGraphError::Graph(error) => {
                        AnalyzeRefusal::Emission(GraphUnavailable::Unreadable(error.to_string()))
                    }
                })
            }
            Err(crate::provider::NotAdmitted::Refused(refusal)) => {
                Err(AnalyzeRefusal::Package(refusal))
            }
            Err(crate::provider::NotAdmitted::Stopped(stop)) => Err(stop.into_refusal()),
            Err(crate::provider::NotAdmitted::EmitterCancelled(cause)) => {
                Err(AnalyzeRefusal::Emission(GraphUnavailable::EmitRefused(
                    Box::new(fsl_package::EmitRefusal::Cancelled { cause }),
                )))
            }
            Err(crate::provider::NotAdmitted::Other(refusal)) => match retained {
                Some(retained) => Ok(fsl_package_base::EmissionGraph::into_parts(retained).0),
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
    /// Whether independently checked evidence was actually produced for this
    /// item. A checked label requires both request authorization and actual
    /// independent checker or replay results.
    pub checking: &'static str,
    /// The native engine settled a concrete finding without independent replay.
    pub(crate) engine_finding: bool,
    /// The terminal settlement basis of the model checker, when EN-1 ran.
    pub(crate) model_settlement: Option<fsl_replay::SettlementBasis>,
    /// Whether the item's concrete counterexample replay actually completed.
    /// An unchecked native finding is still a counterexample, but has no replay.
    pub(crate) replay_completed: bool,
    readmission_entered: bool,
    pub(crate) authored_induction: Option<Box<crate::provider::RetainedAuthoredInduction>>,
    readmission_stop: Option<Box<fsl_foundation::stop_record::StopRecord>>,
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
    fn for_evidence_mode(
        record: &mut AnalyzeRecord,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> Self {
        let mut detail = Self::of(record);
        if !evidence_mode.is_checked() {
            detail.checking = "not-checked";
            detail.replay_completed = false;
        }
        detail
    }

    #[implements("FR-621-AC-37", "FR-531-AC-30")]
    #[implements("FR-237-AC-16")]
    fn of(record: &mut AnalyzeRecord) -> Self {
        use fsl_replay::SettlementBasis::EngineFinding;

        let model = record.model_check.as_deref();
        let refinement = record.refinement_check.as_deref();
        let protocol = record.protocol_check.as_deref();
        let graph = record.state_graph.as_deref();
        let checked = model.is_some_and(|model| model.evidence_checked())
            || refinement.is_some_and(|refinement| {
            refinement.checker().is_some() || refinement.counterexample().is_some()
        }) || protocol.is_some_and(|protocol| protocol.evidence_checked())
            || record
                .hyper_check
                .as_ref()
                .is_some_and(|hyper| hyper.evidence_checked())
            || record.zone_check.as_ref().is_some_and(|zone| {
                zone.certificate_checked() || zone.replay_checked()
            })
            || record.provider_checker.is_some()
            || record.refinement_replay.is_some()
            || record.authored_induction.is_some()
            || record.terminal().is_some_and(|record| {
                record.exact_certificate().is_some()
                    || record.exact_certificate_document().is_some()
            })
            || record.probabilistic_counterexample.is_some()
            || record.hybrid_counterexample.is_some()
            || record.hybrid_certificate.as_ref().is_some_and(|certificate| {
                !matches!(certificate.outcome, fsl_replay::CertificateStatus::Unchecked)
            })
            || record.protocol_conformance_counterexample.is_some()
            || record.task_product_counterexample.is_some()
            || record.finite_hyper_checked
            || graph.is_some_and(|graph| graph.record.independently_checked() || graph.checker.is_some())
            || record.replayed_steps.is_some();
        Self {
            checking: if checked { "checked" } else { "not-checked" },
            model_settlement: model.map(|record| record.basis()),
            engine_finding: model.is_some_and(|record| record.basis() == EngineFinding)
                || protocol.is_some_and(|record| record.basis() == EngineFinding)
                || refinement.is_some_and(|record| record.basis() == EngineFinding)
                || record
                    .hyper_check
                    .as_ref()
                    .is_some_and(|record| record.basis() == EngineFinding)
                || (record.finite_hyper_counterexample.is_some() && !record.finite_hyper_checked)
                || graph.is_some_and(|graph| graph.record.basis() == EngineFinding)
                || record.native_probabilistic_witness().is_some(),
            replay_completed: model.is_some_and(|model| model.counterexample().is_some())
                || protocol.is_some_and(|protocol| protocol.counterexample().is_some())
                || record
                    .hyper_check
                    .as_ref()
                    .is_some_and(|hyper| hyper.counterexample().is_some())
                || record
                    .zone_check
                    .as_ref()
                    .is_some_and(|zone| zone.replay_checked())
                || refinement.is_some_and(|refinement| refinement.counterexample().is_some())
                || record.finite_hyper_checked
                || graph.is_some_and(|graph| {
                    graph.record.replay_reproduced() && graph.counterexample.is_some()
                })
                || record.probabilistic_replay_completed()
                || record.hybrid_counterexample.is_some(),
            authored_induction: record.authored_induction.take(),
            readmission_entered: record
                .task_product
                .as_ref()
                .is_some_and(|report| report.readmission_entered),
            readmission_stop: record
                .task_product
                .as_mut()
                .and_then(|report| report.readmission_stop.take()),
            refinement_replay: record.refinement_replay.take(),
            request_index: record.request_index,
            accounting: (*record.accounting).clone(),
            recording_identity: record.recording_identity.clone(),
            recording_refusal: record.recording_refusal.clone(),
            exploration: model
                .and_then(|model| model.exploration())
                .or_else(|| refinement.and_then(|record| record.exploration()))
                .or_else(|| {
                    record
                        .hyper_check
                        .as_ref()
                        .and_then(|hyper| hyper.exploration())
                })
                .or_else(|| protocol.and_then(|protocol| protocol.exploration()))
                .or_else(|| record.state_graph.as_ref().map(|graph| graph.exploration))
                .or(record.stopped_exploration),
            checker: model
                .and_then(|model| model.checker())
                .or(record.provider_checker)
                .or_else(|| refinement.and_then(|record| record.checker()))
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
                        (!hyper.certificates().is_empty())
                            .then_some(fsl_replay::CertificateChecker::ProductClosure)
                    })
                })
                .or_else(|| record.state_graph.as_ref().and_then(|graph| graph.checker))
                .or_else(|| {
                    record
                        .zone_check
                        .as_ref()
                        .filter(|zone| zone.certificate_checked())
                        .map(|_| fsl_replay::CertificateChecker::Zone)
                })
                .or_else(|| protocol.and_then(|protocol| protocol.checker())),
            replayed_steps: record.replayed_steps,
            non_zeno: record.non_zeno.or_else(|| {
                record
                    .zone_check
                    .as_deref()
                    .and_then(|zone| zone.non_zeno())
            }),
            memory_bound: protocol.and_then(|protocol| protocol.memory_bound()),
            finite_replay: record.finite_replay.take().map(|detail| *detail),
            unusable_counterexample: record.unusable_counterexample,
            item_admission_diagnostic: record.item_admission_diagnostic.as_deref().cloned(),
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

#[implements("FR-255-AC-68")]
fn output_retention_document(
    operation: Operation,
    failure: &fsl_foundation::budget::OutputAdmissionFailure,
) -> OutcomeDocument {
    let (code, cause) = fsl_replay::output_admission_catalog(failure);
    OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category()).with_diagnostics(
        vec![
            OutcomeDiagnostic::new(Some(cause), code.as_str(), None, "output retention")
                .with_output_admission_details(failure),
        ],
    )
}

fn stopped_retention_document(
    operation: Operation,
    failure: &filament_exact::Stop,
) -> OutcomeDocument {
    if let Some(requested) =
        fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes(failure)
    {
        return OutcomeDocument::native_allocation(operation, requested, None);
    }
    let (code, cause) = fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(failure);
    OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category()).with_diagnostics(
        vec![OutcomeDiagnostic::new(
            Some(cause),
            code.as_str(),
            None,
            "output retention stopped",
        )],
    )
}

#[implements("FR-255-AC-68")]
fn replay_materialization_document(
    operation: Operation,
    refusal: &fsl_replay::ReplayRefusal,
) -> OutcomeDocument {
    if let Some(failure) = refusal.output_admission_failure() {
        return output_retention_document(operation, failure);
    }
    if let fsl_replay::ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested } =
        refusal
    {
        return OutcomeDocument::native_allocation(operation, *requested, None);
    }
    OutcomeDocument::new(
        operation,
        Some(OutcomeStage::S6c),
        refusal.code().category(),
    )
    .with_diagnostics(vec![OutcomeDiagnostic::new(
        refusal.cause(),
        refusal.code().as_str(),
        None,
        refusal.to_string(),
    )])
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
    /// The default protocol obligation scan stopped before negotiation.
    #[error("protocol obligation selection stopped: {stop:?}, bound: {bound:?}")]
    ProtocolSelection {
        /// The original candidate or evaluation stop.
        stop: fsl_eval::simulation::ExpansionFailure,
        /// The bound of the exhausted limit, when one was reached.
        bound: Option<u64>,
    },
    /// Independent concrete task replay retained its original native refusal.
    #[error(transparent)]
    TaskReplay(Box<fsl_replay::outcome::TaskProductTraceReplayRefusal>),
    /// Automatic task counterexample readmission refused its native wire.
    #[error(transparent)]
    TaskCounterexampleWire(Box<fsl_replay::TemporalCounterexampleReadRefusal>),
    /// The originating request's output owner refused provider query, model,
    /// or result preparation; preserve the original funding fields.
    #[error("external provider output admission refused: {0:?}")]
    ProviderOutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Original declaration mismatch retained when its new context is refused.
    #[error("interface mismatch terminal retention refused: {failure:?}")]
    InterfaceMismatchRetention {
        /// The mismatch independently read from the actual checked declaration.
        original: fsl_replay::planner::InterfaceMismatch,
        /// The original invocation's first unpaid output charge.
        failure: filament_exact::Stop,
    },
    /// The package declaration checker keeps its original owner error and
    /// snapshots the same cumulative ledger's first denial before releasing it.
    #[error("package mismatch refused: {original}; original ledger: {denial:?}")]
    InterfaceMismatchPackage {
        /// Original typed native selection/read/identity/allocation refusal.
        original: fsl_replay::settle::mismatch::PackageMismatchRefusal,
        /// Original first-unpaid counters, ceiling and locus, without resetting it.
        denial: Option<fsl_package_base::NativeRowError>,
    },
    /// The existing shared invocation ledger cannot be borrowed after poisoning.
    #[error("the original composition native ledger is poisoned")]
    InterfaceMismatchLedger,
    /// Preserve the native component issuer's exact selection or custody refusal.
    #[error("native component refutation refused: {0:?}")]
    ComponentRefutation(fsl_replay::settle::composition::ComponentRefutationRefusal),
    /// The original invocation refused preparing a new native contract input.
    #[error("native contract output admission refused: {0}")]
    ContractOutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// Preparing the contract inputs stopped under the active request context.
    #[error("native contract input preparation stopped: {0:?}")]
    ContractInputStop(filament_exact::Stop),
    /// Native value validation stopped outside portable incomplete causes.
    #[error("native value validation stopped: {0:?}")]
    ValueKernelStop(filament_exact::Stop),
    /// Recording settlement could not retain the native prefix stop record.
    #[error("native recording preparation stopped: {0:?}")]
    RecordingStop(filament_exact::Stop),
    /// The original contract stop has no portable result record.
    #[error("native contract execution stopped: {0:?}")]
    ContractNativeStop(fsl_eval::simulation::ExpansionFailure),
    /// Preserve the native completion when its terminal context cannot be retained.
    #[error("native contract terminal retention refused: {failure:?}")]
    ContractTerminalRetention {
        /// The actual native completion, not a caller replacement result.
        outcome: Box<
            Result<
                crate::contract_check::ContractOutcome<
                    fsl_replay::contract_check::ReproducedContractViolation,
                >,
                crate::contract_check::ContractRefusal,
            >,
        >,
        /// The selected native operation-contract claim.
        selected: fsl_replay::contract_check::ContractClaim,
        /// The actual executed simulation query part, when present.
        query: Option<fsl_replay_base::proof_result::certificate_locus::QueryPart>,
        /// The original owner's first refusal.
        failure: filament_exact::Stop,
    },
    /// The canonical hyper constructor retained its original native report and refusal.
    #[error("hyper terminal retention refused: {0:?}")]
    HyperTerminalRetention(fsl_replay::HyperTerminalRetentionError),
    /// Replay byte materialization stopped with its original native denial.
    #[error(transparent)]
    ReplayMaterialization(Box<fsl_replay::ReplayRefusal>),
    /// Replacement native model metadata could not be admitted before consuming its original box.
    #[error("native model metadata retention refused: {failure:?}")]
    ModelMetadataRetention {
        /// The record as it was before the metadata replacement, still unconsumed.
        original: Box<ModelCheckRecord>,
        /// The output owner's denial of the replacement metadata.
        failure: filament_exact::Stop,
    },
    /// Replacement native protocol metadata could not be admitted before consuming its original box.
    #[error("native protocol metadata retention refused: {failure:?}")]
    ProtocolMetadataRetention {
        /// The record as it was before the metadata replacement, still unconsumed.
        original: Box<ModelCheckRecord<ProtocolTransition>>,
        /// The output owner's denial of the replacement metadata.
        failure: filament_exact::Stop,
    },
    /// A concrete refinement record could not be retained.
    #[error("native refinement metadata retention refused: {failure:?}")]
    RefinementMetadataRetention {
        /// Original record with the concrete transition identities.
        original: Box<ModelCheckRecord<fsl_replay::ConcreteTransition>>,
        /// The denial that prevented retention.
        failure: filament_exact::Stop,
    },
    /// The original refinement and terminal retention failure.
    #[error("refinement terminal retention refused: {0:?}")]
    RefinementTerminalRetention(
        Box<fsl_replay::ModelCheckTerminalRetentionError<fsl_replay::ConcreteTransition>>,
    ),
    /// The model's canonical retaining adapter returned its exact original record and failure.
    #[error("model terminal retention refused: {0:?}")]
    ModelTerminalRetention(Box<fsl_replay::ModelCheckTerminalRetentionError<ModelTransition>>),
    /// The protocol's canonical retaining adapter returned its exact original record and failure.
    #[error("protocol terminal retention refused: {0:?}")]
    ProtocolTerminalRetention(
        Box<fsl_replay::ModelCheckTerminalRetentionError<ProtocolTransition>>,
    ),
    /// The actual request owner refused retaining an original finite temporal cause.
    #[error("finite replay source retention refused: {failure:?}")]
    FiniteReplayRetention {
        /// Original claim in its original allocation, including reading and refutation.
        original: Box<crate::protocol_analysis::ClaimReport>,
        /// Original request-owner refusal.
        failure: filament_exact::Stop,
        /// The execution context's portable record, when the stop has one.
        record: Option<Box<fsl_foundation::stop_record::StopRecord>>,
    },
    /// An owned finite claim reached its borrowed projection before source retention.
    #[error("finite replay family cause was not retained before terminal projection")]
    FiniteReplaySourcePhase(Box<crate::protocol_analysis::ClaimReport>),
    /// The actual request owner refused retaining the original closed-form stop.
    #[error("closed-form source retention refused: {failure:?}")]
    ClosedFormRetention {
        /// Original checked scheduling subject.
        subject: Box<fsl_replay::ScheduleSubject>,
        /// Original native outcome, restored before returning denial.
        original: Box<fsl_replay::ClosedFormOutcome>,
        /// Native miss projection established before source retention.
        miss: Option<serde_json::Value>,
        /// Native accounting retained without substituting a successful record.
        accounting: Box<
            Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        /// Original request admission failure.
        failure: filament_exact::Stop,
    },
    /// Retention returned a terminal value that cannot represent a closed-form stop.
    #[error(
        "closed-form source retention returned a terminal outcome that does not represent a stop"
    )]
    ClosedFormRetentionInvariant {
        /// Original checked scheduling subject.
        subject: Box<fsl_replay::ScheduleSubject>,
        /// Unexpected terminal returned by retention.
        terminal: Box<fsl_replay::TerminalValue>,
        /// Native miss projection established before source retention.
        miss: Option<serde_json::Value>,
        /// Native accounting retained without substituting a successful record.
        accounting: Box<
            Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
    },
    /// A checked closed-form result belongs to a different selected occurrence.
    #[error("closed-form settlement belongs to another claim")]
    ClosedFormClaim(
        Box<fsl_replay_certificate_check::certificate::closed_form::settle::ClosedFormSettlement>,
    ),
    /// A provider returned a shared proof before the trust policy's owning phase.
    #[error("hybrid trust certification encountered a prematurely shared proof")]
    HybridCertificationPhase(Box<fsl_replay::HybridSettlement>),
    /// A protocol proof was shared before unchecked-premise certification was applied.
    #[error("protocol premise certification encountered a prematurely shared proof")]
    ProtocolCertificationPhase(Box<ModelCheckRecord<ProtocolTransition>>),
    /// The actual owner denied certification-policy retention; all original records remain in request order.
    #[error("certification policy source retention refused: {failure:?}")]
    CertificationRetention {
        /// Original records, including the denied record's original terminal allocation.
        records: Vec<AnalyzeRecord>,
        /// The originating request's actual admission refusal.
        failure: filament_exact::Stop,
    },
    /// The original typed refusal of a request-funded protocol witness comparison.
    #[error(transparent)]
    ProtocolComparison(fsl_replay::ReplayRefusal),
    /// The request owner refused sharing a proof stop; the complete original report remains owned here.
    #[error("task-product stop retention refused: {failure:?}")]
    TaskProofRetention {
        /// The original request admission failure.
        failure: filament_exact::Stop,
        /// The original report, including its proof and all native certificate metadata.
        report: Box<task_product_item::TaskProductReport>,
        /// The original native accounting established before retention was requested.
        accounting: Box<
            Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
    },
    /// The original typed source-key refusal and its checker-selected classification.
    #[error("zone certificate source key refused ({})", .code.as_str())]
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
        failure: filament_exact::Stop,
    },
    /// The request could not retain a zone value for both native and terminal output.
    #[error("zone value retention refused: {failure:?}")]
    ZoneValueRetention {
        /// The original native record, restored before returning the failure.
        original: Box<ZoneCheckRecord>,
        /// The actual originating request admission refusal.
        failure: filament_exact::Stop,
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
        failure: filament_exact::Stop,
    },
    /// The request owner refused retaining an original hybrid certificate rejection.
    #[error("hybrid certificate rejection retention refused: {failure:?}")]
    HybridCertificateRetention {
        /// The original native rule and pointer, moved from the provider refusal.
        rejection: fsl_replay::HybridCertificateRejection,
        /// The real cumulative request-owner denial.
        failure: filament_exact::Stop,
    },
    /// Preserve the native hybrid result when its original context cannot be retained.
    #[error("hybrid terminal context retention refused: {failure:?}")]
    HybridTerminalRetention {
        /// The same native result and its original counterexample/certificate.
        original: Box<fsl_replay::HybridSettlement>,
        /// The actual request owner's typed first refusal.
        failure: filament_exact::Stop,
    },
    /// A request owner refused state-graph settlement; the original native instance survives.
    #[error("state-graph admission refused: {refusal}")]
    StateGraphAdmission {
        /// The untouched failing native instance.
        original: Box<fsl_replay::StateGraphInstanceOutcome>,
        /// The complete original provider refusal, including its retained native source.
        refusal: fsl_replay::ModelCheckSettlementError,
    },
    /// A request owner refused retaining the original graph stop.
    #[error("graph stop retention refused: {failure:?}")]
    GraphStopRetention {
        /// The untouched native stop, including its original cause and named limit.
        original: Box<fsl_replay::RunEnd>,
        /// The actual originating request admission refusal.
        failure: filament_exact::Stop,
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
    /// The native protocol diagnostic stream could not pass its canonical codecs.
    #[error("native protocol diagnostic {0} failed its canonical codec")]
    NativeProtocolDiagnostic(&'static str),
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
    /// The original package process validation stopped before exchange.
    #[error(transparent)]
    HybridProcessPreparation(Box<fsl_package::input_preparation::InputPreparationFailure>),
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
    /// No item runs a state search under the caller's spill ceiling.
    #[error("`--limit {}` requires a state search", Setting::ModelCheckSpillMemoryCeilingBytes.name())]
    UnsupportedSpill,
    /// FR-255-AC-49: the caller's bound is one no item budget can carry; the
    /// run ends before any item runs.
    #[error("`--limit {}` must be from {} to 9007199254740991", .setting.name(), u8::from(.setting.is_positive_count()))]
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
    family: Option<filament_checked::model::capability::DeclarationFamily>,
) -> bool {
    let can_emit_function_target = (item.kind == Capability::FiniteReplay
        && family == Some(filament_checked::model::capability::DeclarationFamily::Protocol))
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
) -> Option<filament_checked::model::capability::DeclarationFamily> {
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
    /// A replayed refinement over concrete model or protocol transitions.
    Refinement(Box<TemporalCounterexample<fsl_replay::ConcreteTransition>>),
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
    /// EN-5's original producer witness when the caller did not request an
    /// independent replay.
    ProbabilisticUnchecked(
        Box<fsl_replay::ProbabilisticCounterexample>,
    ),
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
    /// Replayed witness paths in FSpec FR-393's spelling, with their source.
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
    #[implements("FR-237-AC-16")]
    #[implements("FR-255-AC-68")]
    #[implements("FR-1051-AC-43")]
    #[implements("FR-224-AC-9")]
    fn refusal_document(&self, operation: Operation) -> OutcomeDocument {
        match self {
            Self::InterfaceMismatchPackage { denial, .. } => {
                let code = if denial.is_some() {
                    fsl_foundation::Code::StageLimitExceeded
                } else {
                    fsl_foundation::Code::RuntimeInvariant
                };
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        None,
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::InterfaceMismatchLedger => {
                let code = fsl_foundation::Code::RuntimeInvariant;
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some("established-invariant-broken"),
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::ProtocolSelection { stop, bound } => {
                if let Some(requested) = stop.allocation_requested() {
                    return OutcomeDocument::native_allocation(operation, requested, None);
                }
                let catalog = stop.catalog_code();
                let category = exit_category_of(&catalog).unwrap_or(Category::Refusal);
                let details = stop.limit().zip(*bound).map(|(limit, value)| {
                    serde_json::Map::from_iter([
                        ("limit".to_owned(), serde_json::json!(limit.limit_name())),
                        ("value".to_owned(), serde_json::json!(value)),
                    ])
                });
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), category).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        Some(catalog.cause()),
                        catalog.code(),
                        None,
                        self.to_string(),
                    )
                    .with_details(details)],
                )
            }
            Self::TaskReplay(error) => {
                let code = fsl_replay::outcome::TaskProductTraceReplayRefusal::code(error);
                let mut detail = serde_json::Map::new();
                match error.as_ref() {
                    fsl_replay::outcome::TaskProductTraceReplayRefusal::InvalidRuntimeInput {
                        pointer,
                        supplied,
                        recomputed,
                    } => {
                        detail.insert("pointer".to_owned(), serde_json::json!(pointer));
                        detail.insert("supplied".to_owned(), serde_json::json!(supplied));
                        detail.insert("recomputed".to_owned(), serde_json::json!(recomputed));
                    }
                    fsl_replay::outcome::TaskProductTraceReplayRefusal::TraceAlphabet {
                        pointer,
                    } => {
                        detail.insert("pointer".to_owned(), serde_json::json!(pointer));
                    }
                    _ => {}
                }
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        None,
                        code.as_str(),
                        None,
                        error.to_string(),
                    )
                    .with_details(Some(detail))])
            }
            Self::TaskCounterexampleWire(error) => {
                let code = fsl_foundation::Code::InvalidRuntimeInput;
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        None,
                        code.as_str(),
                        None,
                        error.to_string(),
                    )])
            }
            Self::ProtocolComparison(refusal) => {
                let native = OutcomeDocument::from_replay_refusal(refusal);
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), native.category())
                    .with_diagnostics(native.diagnostics().to_vec())
            }
            Self::HybridCertificationPhase(_)
            | Self::ComponentRefutation(_)
            | Self::ProtocolCertificationPhase(_)
            | Self::FiniteReplaySourcePhase(_)
            | Self::ClosedFormClaim(_)
            | Self::ClosedFormRetentionInvariant { .. } => {
                let code = fsl_foundation::Code::RuntimeInvariant;
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some("established-invariant-broken"),
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::FiniteReplayRetention {
                failure, record, ..
            } => {
                if let Some(record) = record {
                    return OutcomeDocument::from_run_refusal(
                        operation,
                        &fsl_replay::spine::RunRefusal::Stopped(record.clone()),
                    );
                }
                if let Some(requested) =
                    fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes(failure)
                {
                    return OutcomeDocument::native_allocation(operation, requested, None);
                }
                let (code, cause) =
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(failure);
                OutcomeDocument::new(operation, None, code.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        None,
                        "finite replay source retention stopped",
                    ),
                ])
            }
            Self::ContractInputStop(failure)
            | Self::RecordingStop(failure)
            | Self::ClosedFormRetention { failure, .. }
            | Self::HybridCertificateRetention { failure, .. }
            | Self::HybridTerminalRetention { failure, .. }
            | Self::CertificateRetention { failure, .. }
            | Self::CertificationRetention { failure, .. }
            | Self::ContractTerminalRetention { failure, .. }
            | Self::InterfaceMismatchRetention { failure, .. }
            | Self::ModelMetadataRetention { failure, .. }
            | Self::RefinementMetadataRetention { failure, .. }
            | Self::ProtocolMetadataRetention { failure, .. }
            | Self::TaskProofRetention { failure, .. }
            | Self::ZoneValueRetention { failure, .. }
            | Self::GraphValueRetention { failure, .. }
            | Self::GraphStopRetention { failure, .. } => {
                stopped_retention_document(operation, failure)
            }
            Self::ProviderOutputAdmission(failure) | Self::ContractOutputAdmission(failure) => {
                output_retention_document(operation, failure)
            }
            Self::ContractNativeStop(stop) => {
                if let Some(requested) = stop.allocation_requested() {
                    return OutcomeDocument::native_allocation(operation, requested, None);
                }
                // A record with a kernel stop classifies as that stop does.
                let kernel = stop
                    .stop_record()
                    .and_then(fsl_eval::simulation::kernel_stop);
                let (code, cause) = if let Some(kernel) = kernel {
                    fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(&kernel)
                } else {
                    let catalog = stop.catalog_code();
                    let code = fsl_foundation::Code::from_code(catalog.code())
                        .unwrap_or(fsl_foundation::Code::RuntimeInvariant);
                    (code, catalog.cause())
                };
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::ValueKernelStop(stop) => {
                use fsl_replay_base::shared_wire::diagnostic::{
                    kernel_stop_catalog, stop_allocation_bytes,
                };
                if let Some(requested) = stop_allocation_bytes(stop) {
                    return OutcomeDocument::native_allocation(operation, requested, None);
                }
                let (code, cause) = kernel_stop_catalog(stop);
                OutcomeDocument::new(operation, Some(OutcomeStage::S6c), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        Some(cause),
                        code.as_str(),
                        None,
                        self.to_string(),
                    )])
            }
            Self::ReplayMaterialization(error) => replay_materialization_document(operation, error),
            Self::HyperTerminalRetention(error) => match error {
                fsl_replay::HyperTerminalRetentionError::OutputAdmission { failure, .. } => {
                    stopped_retention_document(operation, failure)
                }
                fsl_replay::HyperTerminalRetentionError::Terminal { .. } => {
                    retention_invariant_document(operation, self.to_string())
                }
            },
            Self::ModelTerminalRetention(error) => match error.as_ref() {
                fsl_replay::ModelCheckTerminalRetentionError::OutputAdmission {
                    failure, ..
                } => stopped_retention_document(operation, failure),
                fsl_replay::ModelCheckTerminalRetentionError::Terminal { .. } => {
                    retention_invariant_document(operation, self.to_string())
                }
            },
            Self::RefinementTerminalRetention(error) => match error.as_ref() {
                fsl_replay::ModelCheckTerminalRetentionError::OutputAdmission {
                    failure, ..
                } => stopped_retention_document(operation, failure),
                fsl_replay::ModelCheckTerminalRetentionError::Terminal { .. } => {
                    retention_invariant_document(operation, self.to_string())
                }
            },
            Self::ProtocolTerminalRetention(error) => match error.as_ref() {
                fsl_replay::ModelCheckTerminalRetentionError::OutputAdmission {
                    failure, ..
                } => stopped_retention_document(operation, failure),
                fsl_replay::ModelCheckTerminalRetentionError::Terminal { .. } => {
                    retention_invariant_document(operation, self.to_string())
                }
            },
            Self::StateGraphAdmission { refusal, .. } | Self::ModelSettlement(refusal) => {
                match refusal {
                    fsl_replay::ModelCheckSettlementError::ReplayMaterialization(original) => {
                        replay_materialization_document(operation, original)
                    }
                    fsl_replay::ModelCheckSettlementError::OutputAdmission { failure, .. }
                    | fsl_replay::ModelCheckSettlementError::RunEndAdmission { failure }
                    | fsl_replay::ModelCheckSettlementError::ReplayRetention { failure, .. } => {
                        stopped_retention_document(operation, failure)
                    }
                    fsl_replay::ModelCheckSettlementError::NativeConstruction(stop) => {
                        let catalog = if stop.allocation_requested().is_some() {
                            fsl_foundation::diagnostic::ALLOCATION_FAILED
                        } else {
                            stop.catalog_code()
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
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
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
                    ModelKeyError::KernelFailure(filament_exact::NotAStop(
                        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
                            requested_bytes,
                        }),
                    )) => Some(*requested_bytes),
                    ModelKeyError::KernelFailure(_) => None,
                    ModelKeyError::Stopped(_)
                    | ModelKeyError::SizeOverflow
                    | ModelKeyError::Unsupported(_)
                    | ModelKeyError::Encoding(_)
                    | ModelKeyError::Origins(_)
                    | ModelKeyError::TransitionIdentity(_)
                    | ModelKeyError::Fault(_) => None,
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
                    AdmissionFailure::Stopped(stop) => {
                        let (code, _) =
                            fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop);
                        code.category()
                    }
                    AdmissionFailure::Recorded(record) => {
                        let (code, _) =
                            fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record);
                        code.category()
                    }
                };
                let (_, diagnostic) = admission_refusal(failure, failure.to_string());
                OutcomeDocument::new(operation, None, category).with_diagnostics(vec![diagnostic])
            }
            Self::Binding(failure) => admission_document(operation, failure, failure.to_string())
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
            Self::HybridProcessPreparation(failure) => {
                let (code, cause) = failure.catalog();
                OutcomeDocument::new(operation, Some(OutcomeStage::S4), code.category())
                    .with_diagnostics(vec![OutcomeDiagnostic::new(
                        cause,
                        code.as_str(),
                        None,
                        failure.to_string(),
                    )])
            }
            Self::NativeProtocolDiagnostic(_) => {
                OutcomeDocument::new(operation, None, Category::InternalFailure).with_diagnostics(
                    vec![OutcomeDiagnostic::new(
                        None,
                        fsl_foundation::Code::RuntimeInvariant.as_str(),
                        None,
                        self.to_string(),
                    )],
                )
            }
            Self::Emission(cause) => {
                let code = cause.code();
                OutcomeDocument::new(operation, None, code.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(None, code.as_str(), None, self.to_string()),
                ])
            }
            Self::DiagnosticGrantRequired { .. }
            | Self::EngineConflict { .. }
            | Self::UnsupportedSpill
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
    #[implements("FR-237-AC-16")]
    #[implements("FR-621-AC-11")]
    pub fn document(&mut self) -> Result<OutcomeDocument, OutcomeItemError> {
        let mut output_admission = self.output_admission.borrow_mut();
        let conformance = std::mem::take(&mut self.protocol_conformance);
        let mut details = std::collections::BTreeMap::new();
        for detail in &self.details {
            details.entry(detail.request_index).or_insert(detail);
        }
        let exec = self.route_root.exec();
        let projection = SettledProjection::of(&exec);
        analyze_document_routed_with_precomputed(
            RoutedRecordViews {
                records: &mut self.records,
                counterexamples: &self.counterexamples,
                routes: &std::collections::BTreeMap::new(),
            },
            &mut self.precomputed_outcomes,
            conformance,
            &self.shared_recording_outputs,
            &self.item_diagnostics,
            |index| details.get(&index).copied(),
            &projection.exec(),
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
#[implements("FR-621-AC-42", "FR-237-AC-16", "FR-621-AC-11")]
pub fn analyze_document<A>(
    records: &mut [fsl_replay_base::proof_result::TerminalStorage<A>],
    counterexamples: &[ItemCounterexample],
    exec: &EvalContext<'_>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeDocument, OutcomeItemError> {
    analyze_document_routed(
        records,
        counterexamples,
        &std::collections::BTreeMap::new(),
        exec,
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
#[implements("FR-621-AC-42", "FR-237-AC-16", "FR-621-AC-11")]
pub fn analyze_document_routed<A>(
    records: &mut [fsl_replay_base::proof_result::TerminalStorage<A>],
    counterexamples: &[ItemCounterexample],
    routes: &std::collections::BTreeMap<RequestIndex, ItemRoute>,
    exec: &EvalContext<'_>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeDocument, OutcomeItemError> {
    analyze_document_routed_with_conformance(
        RoutedRecordViews {
            records,
            counterexamples,
            routes,
        },
        std::collections::BTreeMap::new(),
        &std::collections::BTreeMap::new(),
        &std::collections::BTreeMap::new(),
        |_| None,
        exec,
        output_admission,
    )
}

struct RoutedRecordViews<'records, 'counterexamples, 'routes, A> {
    records: &'records mut [fsl_replay_base::proof_result::TerminalStorage<A>],
    counterexamples: &'counterexamples [ItemCounterexample],
    routes: &'routes std::collections::BTreeMap<RequestIndex, ItemRoute>,
}

#[implements("FR-621-AC-42")]
#[implements("FR-237-AC-16")]
#[implements("FR-621-AC-11")]
fn analyze_document_routed_with_conformance<'a, A>(
    views: RoutedRecordViews<'_, '_, '_, A>,
    conformance: std::collections::BTreeMap<
        RequestIndex,
        fsl_replay::outcome::ProtocolConformanceOutput,
    >,
    shared_recording_outputs: &std::collections::BTreeMap<
        RequestIndex,
        fsl_replay::outcome::SharedRecordingOutput,
    >,
    item_diagnostics: &std::collections::BTreeMap<RequestIndex, Vec<OutcomeDiagnostic>>,
    detail_at: impl FnMut(RequestIndex) -> Option<&'a ItemDetail>,
    exec: &EvalContext<'_>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeDocument, OutcomeItemError> {
    analyze_document_routed_with_precomputed(
        views,
        &mut std::collections::BTreeMap::new(),
        conformance,
        shared_recording_outputs,
        item_diagnostics,
        detail_at,
        exec,
        output_admission,
    )
}

#[implements("FR-621-AC-42", "FR-237-AC-16", "FR-621-AC-11", "FR-621-AC-50")]
fn analyze_document_routed_with_precomputed<'a, A>(
    views: RoutedRecordViews<'_, '_, '_, A>,
    precomputed_outcomes: &mut PrecomputedOutcomes,
    mut conformance: std::collections::BTreeMap<
        RequestIndex,
        fsl_replay::outcome::ProtocolConformanceOutput,
    >,
    shared_recording_outputs: &std::collections::BTreeMap<
        RequestIndex,
        fsl_replay::outcome::SharedRecordingOutput,
    >,
    item_diagnostics: &std::collections::BTreeMap<RequestIndex, Vec<OutcomeDiagnostic>>,
    mut detail_at: impl FnMut(RequestIndex) -> Option<&'a ItemDetail>,
    exec: &EvalContext<'_>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeDocument, OutcomeItemError> {
    let RoutedRecordViews {
        records,
        counterexamples,
        routes,
    } = views;
    // A loop, not an iterator chain: each adapter adds a frame holding a whole
    // item, which the 512 KiB stack cannot hold.
    let mut items = Vec::with_capacity(records.len());
    let mut stage = OutcomeStage::S4;
    for record in records.iter_mut() {
        let index = record.request_index();
        let retained = precomputed_outcomes.get_mut(&index);
        let item = match retained {
            Some(PrecomputedOutcome::Item(item)) => match item.take() {
                Some(item) => item?,
                None => analyze_item(record, counterexamples, exec, output_admission)?,
            },
            Some(PrecomputedOutcome::LinkedSmtAccounting {
                backend,
                accounting,
            }) if record.backend() == Some(&*backend) && !record.settled_by_disposition() => {
                analyze_item(record, counterexamples, exec, output_admission)?
                    .with_recording_accounting(
                        accounting
                            .validate_identity(index, AccountingSettlement::Result)
                            .map(|()| accounting.clone()),
                    )
            }
            _ => analyze_item(record, counterexamples, exec, output_admission)?,
        };
        let item = match (
            shared_recording_outputs.get(&index),
            conformance.remove(&index),
        ) {
            (Some(output), _) => item.with_shared_recording_output(output.clone()),
            (None, Some(output)) => item.with_protocol_conformance(output),
            (None, None) => item,
        };
        let mut diagnostics = item_diagnostics.get(&index).cloned().unwrap_or_default();
        let detail = detail_at(index);
        if let Some(stop) = detail.and_then(|detail| detail.readmission_stop.as_deref()) {
            diagnostics.push(task_product_item::readmission_diagnostic(stop, exec)?);
        }
        items.push(item.with_outcome_diagnostics(diagnostics));
        let entered = item_stage(
            record,
            counterexamples,
            routes.get(&index).copied(),
            detail.is_some_and(|detail| detail.readmission_entered),
        );
        if stage_rank(entered) >= stage_rank(stage) {
            stage = entered;
        }
    }
    // FR-286: a cancelled request names no stage.
    let cancelled = records.iter().any(|record| {
        matches!(
            record.value().incomplete_cause(),
            Some(IncompleteCause::Stopped { stop })
                if fsl_foundation::stop_record::is_interruption(stop)
        )
    });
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
#[implements("FR-237-AC-16", "FR-621-AC-11")]
fn item_stage<A>(
    record: &fsl_replay_base::proof_result::TerminalStorage<A>,
    counterexamples: &[ItemCounterexample],
    route: Option<ItemRoute>,
    readmission_entered: bool,
) -> OutcomeStage {
    if readmission_entered {
        return OutcomeStage::S8;
    }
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
            | Counterexample::Refinement(_)
            | Counterexample::Temporal { .. }
            | Counterexample::Protocol { .. }
            | Counterexample::Probabilistic(_)
            | Counterexample::ProbabilisticUnchecked(_)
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
pub fn analyze_item<A>(
    record: &mut fsl_replay_base::proof_result::TerminalStorage<A>,
    counterexamples: &[ItemCounterexample],
    exec: &EvalContext<'_>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<OutcomeItem, OutcomeItemError> {
    let limits = fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.builder());
    let found = counterexamples
        .iter()
        .find(|found| found.request_index == record.request_index());
    if let Some(Counterexample::StateGraph(graph)) = found.map(|found| &found.counterexample) {
        let item =
            OutcomeItem::from_state_graph_using(record, &graph.record, output_admission, &limits)?;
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
            if !fsl_foundation::runtime_value_path::runtime_value_path_equal(
                root,
                &native.separating_witness().value_path,
                exec.bounds(),
                exec.builder(),
                output_admission,
            )
            .map_err(OutcomeItemError::PathComparison)?
            {
                return Err(OutcomeItemError::CounterexampleAssociation);
            }
            if found.wire.as_ref().map_err(Clone::clone)? != &native.to_wire(exec)? {
                return Err(OutcomeItemError::CounterexampleBodyMismatch);
            }
        }
    }
    let wire = found.map(|found| found.wire.clone()).transpose()?;
    let undefined = found.and_then(|found| found.counterexample.undefined_cause());
    OutcomeItem::from_analyze_using(record, wire, undefined, output_admission, &limits)
}

impl Engines {
    /// Bind a direct EN-1 producer request to the same implementation used
    /// by analysis settlement. An explicit caller choice takes precedence.
    pub fn bind_model_request(&self, request: &mut crate::model_check::ModelCheckRequest<'_>) {
        if let Some(engine) = self
            .engines
            .iter()
            .find(|engine| engine.id().as_str() == model_check::manifest::BACKEND_ID)
        {
            engine.bind_model_request(request);
        }
    }

    /// Supply the host's safe native compiler to the linked explicit model checker.
    #[must_use]
    pub fn with_native_model_compiler(
        mut self,
        compiler: std::sync::Arc<dyn fsl_eval::simulation::NativeKernelCompiler>,
    ) -> Self {
        if let Some(engine) = self.engines.iter_mut().find(|engine| {
            engine.id().as_str() == model_check::manifest::BACKEND_ID && engine.provider.is_none()
        }) {
            engine.native_compiler = Some(compiler);
        }
        self
    }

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
            .map(|(_, engine)| engine.manifest_wire())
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
    /// The required induction capability of a value-validity item.
    Induction,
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
        /// The checker's typed requires-bound, unchanged, when a protocol item refused
        /// it (FR-215-AC-6); absent for every other refusal.
        bound: Option<Box<fsl_eval::simulation::RequiresBound>>,
        /// An independently bounded Integer input read by an operation
        /// contract whose refusal also has an unbounded extent.
        operation_contract_bound: Option<(String, &'static str)>,
    },
    /// The symbolic protocol capacities that need caller bindings.
    UnboundProtocolCapacities(Vec<fsl_eval::simulation::protocol::UnboundCapacity>),
    /// An unbounded Integer in an operation contract, with the source name
    /// and syntax the author can use to make its domain finite.
    OperationContractBound {
        /// The parameter or field read by the contract.
        name: String,
        /// The bounded FSL type spelling to apply to that value.
        suggested_type: &'static str,
    },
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
    #[implements("FR-104-AC-20")]
    #[implements("FSpec-FR-785-AC-2", "FSpec-FR-347-AC-4")]
    pub fn detail(&self) -> serde_json::Map<String, serde_json::Value> {
        use serde_json::{json, Value};
        let entries: Vec<(&str, Value)> = match self {
            Self::None => Vec::new(),
            Self::Kind(kind) => vec![("kind", json!(capability_wire(*kind)))],
            Self::Induction => vec![("kind", json!("induction"))],
            Self::Backend(backend) => vec![("backend", json!(backend.as_str()))],
            Self::Inconsistent { candidate, .. } => {
                vec![("candidates", json!([candidate.as_str()]))]
            }
            Self::Unbounded {
                kind,
                candidate,
                modes,
                operation_contract_bound,
                ..
            } => {
                let mut entries = vec![
                    ("kind", json!(capability_wire(*kind))),
                    ("candidate", json!(candidate.as_str())),
                    (
                        "modes",
                        Value::Array(modes.iter().map(|mode| json!(mode.to_wire())).collect()),
                    ),
                ];
                if let Some((name, suggested_type)) = operation_contract_bound {
                    entries.push((
                        "integer_bound",
                        json!({"name": name, "suggested_type": suggested_type}),
                    ));
                }
                entries
            }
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
            Self::OperationContractBound {
                name,
                suggested_type,
            } => vec![
                ("name", json!(name)),
                ("suggested_type", json!(suggested_type)),
            ],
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
                ("kind", json!(capability_wire(*kind))),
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
                    ("capability", json!(capability_wire(*capability))),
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
    /// Producer-owned execution class carried to the shared route observer.
    ExecutionClass {
        original: Box<EngineReport>,
        class: ExecutedRouteClass,
    },
    /// A native protocol item already settled by the shared producer path.
    Settled(Box<AnalyzeRecord>),
    /// Actual route parameters captured before their original report is consumed.
    Accounted {
        original: Box<EngineReport>,
        accounting: Box<
            Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        /// The engine's counts, read before its outcome is settled.
        explored: Option<fsl_replay::RunStats>,
    },
    /// Provenance admitted before a recording assessment's terminal result.
    RecordingIdentity {
        original: Box<EngineReport>,
        identity: fsl_replay::ConformanceRecordingIdentity,
    },
    /// A same-query secondary solver result beside the original native report.
    SmtCrossChecked {
        original: Box<EngineReport>,
        run: fsl_replay::CrossCheckRun,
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
        Box<ModelCheckRecord<fsl_replay::ConcreteTransition>>,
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
    Statistical(
        Box<StatisticalRecord>,
        crate::statistical::StatisticalOutput,
    ),
    /// The value-validity arm's finding.
    Value(Box<value_check::ValueReport>),
    /// The operation-contract arm's closed terminal, native witness and
    /// unchanged native refusal retained by the actual issuing adapter.
    Contract(
        Box<(
            TerminalRecord,
            Option<(
                fsl_replay::contract_check::ContractCounterexample,
                crate::contract_check::ContractWire,
            )>,
            Option<crate::contract_check::ContractRefusal>,
        )>,
    ),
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
    /// The protocol analysis engine's replay of a supplied finite trace.
    FiniteReplay(Box<crate::protocol_analysis::FiniteReplayReport>),
    /// FR-896's result with the typed FR-990 item output.
    GlobalConformance(Box<crate::protocol_analysis::conformance::ConformanceReport>),
    /// A hybrid provider's answer, settled by FR-250 and FR-450.
    Hybrid(Box<hybrid_item::HybridReport>),
    /// A process entry admitted only as a nondecisive diagnostic result.
    HybridObservation(TerminalValue),
    /// FR-898's finite trace-set verdict and original tuple witness.
    FiniteHyper(Box<FiniteHyperReport>),
    /// The engine refused the item, and its settlement map gives the refusal
    /// no terminal record.
    Refused(Refusal),
}

/// The finite-hyperproperty result and its original population witness.
pub(crate) struct FiniteHyperReport {
    pub terminal: TerminalRecord,
    pub counterexample: Option<serde_json::Value>,
    pub checked: bool,
}

impl EngineReport {
    #[implements("FR-127-AC-23")]
    pub(crate) fn with_execution_class(
        self,
        class: Option<ExecutedRouteClass>,
    ) -> Self {
        match class {
            Some(class) => Self::ExecutionClass {
                original: Box::new(self),
                class,
            },
            None => self,
        }
    }

    #[implements("FR-127-AC-23")]
    fn take_execution_class(self) -> (Self, Option<ExecutedRouteClass>) {
        match self {
            Self::ExecutionClass { original, class } => (*original, Some(class)),
            report => (report, None),
        }
    }

    pub(crate) fn with_smt_cross_check(self, run: fsl_replay::CrossCheckRun) -> Self {
        Self::SmtCrossChecked {
            original: Box::new(self),
            run,
        }
    }

    /// Transform the retained report while preserving its route and accounting.
    #[implements("FR-621-AC-37", "FR-127-AC-23")]
    pub(crate) fn map_report(self, map: impl FnOnce(Self) -> Self) -> Self {
        match self {
            Self::ExecutionClass { original, class } => {
                original.map_report(map).with_execution_class(Some(class))
            }
            Self::Accounted {
                original,
                accounting,
                explored,
            } => (*original)
                .map_report(map)
                .with_accounting(*accounting)
                .with_exploration(explored),
            report => map(report),
        }
    }

    /// Keep the engine's counts beside its accounting, so a stop met while
    /// the outcome is settled does not lose them.
    #[implements("FR-621-AC-47")]
    pub(crate) fn with_exploration(mut self, stats: Option<fsl_replay::RunStats>) -> Self {
        if let Self::Accounted { explored, .. } = &mut self {
            *explored = stats;
        }
        self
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
            explored: None,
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

/// Split a native engine report into its ordinary result and the producer's
/// independent route observation before settlement consumes the report.
#[implements("FR-127-AC-23")]
fn take_native_return_observation<E>(
    outcome: Result<EngineReport, E>,
) -> (Result<EngineReport, E>, bool, Option<ExecutedRouteClass>) {
    let (outcome, execution_class) = match outcome {
        Ok(report) => {
            let (report, class) = report.take_execution_class();
            (Ok(report), class)
        }
        Err(refusal) => (Err(refusal), None),
    };
    let refused = matches!(&outcome, Err(_) | Ok(EngineReport::Refused(_)));
    (outcome, refused, execution_class)
}

/// The FR-281 "Engine refusals" table's rows.
pub(crate) enum Refusal {
    /// The original item-local replay acquisition allocation record.
    NativeReplayAllocation(Box<fsl_semantics::model::observation::AdmissionRecord>),
    /// Original independent task replay failure, retained through readmission.
    TaskReplay(Box<fsl_replay::outcome::TaskProductTraceReplayRefusal>),
    /// Original typed task counterexample wire refusal.
    TaskCounterexampleWire(Box<fsl_replay::TemporalCounterexampleReadRefusal>),
    /// Transport an actual replay byte materialization failure without a terminal stand-in.
    ReplayMaterialization(Box<fsl_replay::ReplayRefusal>),
    /// Canonical identity resource refusal, preserved through provider settlement.
    Identity(fsl_foundation::diagnostic::EncodingRefusal),
    /// The original recording owner's typed admission refusal and source chain.
    Recording(Box<crate::protocol_analysis::recording::RecordingRefusal>),
    /// Original typed catalog/codec output refusal, retained through settlement.
    ReferenceOutput(Box<fsl_replay::ReferenceOutputError>),
    /// The original owned or shared exact-product physical failure source.
    NativeExactBuild(fsl_replay::ExactProbBuildIssue),
    /// A graph stop whose original source survived refused request admission.
    GraphStopRetention {
        original: Box<fsl_replay::RunEnd>,
        failure: filament_exact::Stop,
    },
    /// The original product reconstruction failure with physical allocation evidence.
    NativeProduct(fsl_replay::ProductClosureRefusal),
    /// The original physical predicate-construction source returned by statistical settlement.
    NativeStatistical(fsl_replay::settle::UnsettledRefusal),
    /// A physical graph construction refusal and its original failing native instance.
    NativeGraphConstruction {
        original: fsl_replay::StateGraphInstanceOutcome,
        stop: fsl_eval::simulation::ExpansionFailure,
    },
    /// A graph replay allocation diagnostic and its original failing native instance.
    NativeGraphAllocation {
        _original: fsl_replay::StateGraphInstanceOutcome,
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
    #[cfg(test)]
    DeclinedWithAdmissionDiagnostic(
        ProofRefusalCause,
        DeclineCode,
        CatalogCode,
        Box<serde_json::Map<String, serde_json::Value>>,
        Box<OutcomeDiagnostic>,
    ),
    /// A declined input with its canonical item diagnostic and source locus.
    DeclinedWithOutcomeDiagnostic(
        ProofRefusalCause,
        DeclineCode,
        CatalogCode,
        Box<OutcomeDiagnostic>,
    ),
    /// An unbounded extent: `unsupported` with `unbounded-extent`.
    RequiresBound,
    /// A protocol item's requires-bound refusal with the checker's typed value:
    /// `unsupported` with `unbounded-extent`, the value kept in the payload.
    ProtocolRequiresBound(Box<fsl_eval::simulation::RequiresBound>),
    /// A protocol subject whose symbolic capacities are unbound.
    UnboundProtocolCapacities(Vec<fsl_eval::simulation::protocol::UnboundCapacity>),
    /// An operation-contract extent whose bound availability is request data.
    OperationContractRequiresBound {
        finite_bound_available: bool,
        name: Option<String>,
    },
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
    /// A kernel stop from the native value checker, retained until settlement.
    KernelStop(filament_exact::Stop),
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
    /// FR-621: the item needs a package emission the emitter refused with
    /// its own typed catalog cause (a missing temporal clock selection), so
    /// the item settles the unavailable-graph disposition carrying that
    /// original refusal.
    UnavailableEmission(Box<fsl_package_base::EmitRefusal>),
    /// A replay read the package past `replay.input_bytes`: the item settles the
    /// same `stage_limit_exceeded` disposition as an emit limit, naming the
    /// setting and the bytes reached.
    ReplayInputBytes(fsl_replay::BoundExceeded),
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
#[derive(Clone, Copy)]
pub(crate) struct DiagnosticExecution<'a> {
    pub(crate) load_buffering: &'a fsl_eval::simulation::protocol::LoadBufferingDiagnostics<'a>,
    pub(crate) checkpoint: ItemCheckpoint<'a>,
}

/// A frontend's sample at one item's terminal decision. Returning a cause
/// stops this item and leaves the already-settled records unchanged.
pub type ItemCheckpoint<'a> = &'a dyn Fn(RequestIndex) -> Option<filament_exact::CancelCause>;
/// The work an engine runs for one item.
type Work<'a> = Box<
    dyn for<'diagnostic> FnOnce(
            &Cancel,
            &Engine,
            Option<&OccurrenceKey>,
            Option<DiagnosticExecution<'diagnostic>>,
            &mut fsl_foundation::budget::OutputAdmission,
            Option<AnalyzePhaseObserver<'_>>,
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
    /// Reports a refusal already determined while preparing the item.
    ReportOnly(Work<'a>),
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
    /// Keep the existing settlement for a report determined before dispatch.
    pub(crate) fn report_only(mut self) -> Self {
        self.work = self.work.map(|work| match work {
            ItemWork::Engine(work) => ItemWork::ReportOnly(work),
            work => work,
        });
        self
    }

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
                .is_some_and(|family| capability_applies_to_declaration(self.kind, family))
            && matches!(
                &self.work,
                Some(ItemWork::Engine(_) | ItemWork::ReportOnly(_))
            )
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
            .is_none_or(|family| !capability_applies_to_declaration(self.kind, family))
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
                move |cancel, engine, _claim, diagnostic, _output, _phases| {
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
        Self::new_with_observed_work(
            index,
            kind,
            family,
            mode,
            backend,
            move |cancel, engine, claim, diagnostic, owner, _| {
                work(cancel, engine, claim, diagnostic, owner)
            },
        )
    }

    pub(crate) fn new_with_observed_work(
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
                Option<AnalyzePhaseObserver<'_>>,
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
            work: Some(ItemWork::Engine(Box::new(work))),
            required: false,
            claim: None,
            hybrid: false,
            operation_contract_finite_bound_available: None,
            diagnostic_grant_required: false,
        }
    }

    /// An item with no evaluator settles unsupported, naming its kind.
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

    /// A probe for [`Engine::probe`]. Its work sets `ran` and settles failed.
    /// [`Self::at_claim`] supplies the family.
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
    pub(crate) counterexample_owner:
        Option<crate::protocol_analysis::recording::RecordingCounterexampleOwner>,
    pub(crate) native_counterexample: Option<Box<serde_json::Value>>,
    pub(crate) counterexample_wire: Option<(serde_json::Value, BackendId)>,
    pub(crate) native_prefixes:
        Option<Vec<std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>>>,
    pub(crate) preparation_refusal: Option<crate::protocol_analysis::recording::RecordingRefusal>,
    pub(crate) payload: Option<serde_json::Value>,
    pub(crate) publication: fsl_replay::outcome::SharedRecordingOutput,
    pub(crate) assessment: std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>,
    pub(crate) accounting: fsl_replay::outcome::recording_accounting::RecordingAccountingStorage,
    /// The lease of the publication's bytes from the original native owner,
    /// held as long as the report keeps them.
    pub(crate) storage: Option<filament_exact::StorageLease>,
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
    counterexample_owner: Option<crate::protocol_analysis::recording::RecordingCounterexampleOwner>,
    native_prefixes:
        Option<Vec<std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>>>,
    preparation_refusal: Option<crate::protocol_analysis::recording::RecordingRefusal>,
    payload: Option<serde_json::Value>,
    publication: fsl_replay::outcome::SharedRecordingOutput,
    request_index: RequestIndex,
    accounting: fsl_replay::outcome::recording_accounting::RecordedRecordingAccounting,
    assessment: std::sync::Arc<crate::protocol_analysis::recording::RecordingAssessment>,
}
impl RecordingSettlement {
    #[implements("FR-621-AC-42")]
    pub(crate) fn take_preparation_refusal(
        &mut self,
    ) -> Option<crate::protocol_analysis::recording::RecordingRefusal> {
        self.preparation_refusal.take()
    }

    /// Move the original pre-prefix-funded payload into its single public item.
    #[implements("FR-621-AC-42")]
    pub(crate) fn take_payload(&mut self) -> Option<serde_json::Value> {
        self.payload.take()
    }

    /// The request item this recording settlement belongs to.
    #[implements("FR-621-AC-42")]
    pub fn request_index(&self) -> RequestIndex {
        self.request_index
    }
    /// The item's recorded accounting, or the error recorded in place of it.
    #[implements("FR-621-AC-42")]
    pub fn accounting(
        &self,
    ) -> &Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    > {
        self.accounting.original()
    }
    /// The lifecycle assessment of the recording.
    #[implements("FR-621-AC-42")]
    pub fn assessment(&self) -> &crate::protocol_analysis::recording::RecordingAssessment {
        &self.assessment
    }
    /// The original pre-prefix raw publication, sharing its funded rows.
    #[implements("FR-621-AC-42")]
    pub fn safe_output(
        &self,
    ) -> Option<&std::sync::Arc<fsl_replay::outcome::RecordingConformanceOutput>> {
        self.assessment.safe_output()
    }

    /// Share the original typed accounting handle without copying counters.
    #[implements("FR-621-AC-42")]
    pub fn accounting_owner(
        &self,
    ) -> fsl_replay::outcome::recording_accounting::RecordedRecordingAccounting {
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
            self.publication.published(),
            self.native_prefixes.as_deref(),
            self.counterexample_owner.as_ref(),
            value,
        )
    }
}

/// The FR-286 document of an `operation` refused by an admission `failure`.
fn admission_document(
    operation: Operation,
    failure: &AdmissionFailure,
    message: String,
) -> OutcomeDocument {
    let (category, diagnostic) = admission_refusal(failure, message);
    OutcomeDocument::new(operation, None, category).with_diagnostics(vec![diagnostic])
}

/// One item's settlement.
#[derive(Debug)]
pub struct AnalyzeRecord<Record = Box<TerminalRecord>> {
    /// An outcome item prepared while native protocol context is alive.
    /// Reuse it at the document boundary to avoid charging output twice.
    pub(crate) precomputed_outcome: Option<Result<OutcomeItem, OutcomeItemError>>,
    pub(crate) recording_owner: Option<Box<RecordingReportOwner>>,
    pub(crate) shared_recording_output: Option<fsl_replay::outcome::SharedRecordingOutput>,
    /// The actual route's accounting core, without a fabricated diagnostic stream.
    pub accounting: Box<
        Result<
            fsl_replay::outcome::accounting::ItemAccounting,
            fsl_replay::outcome::accounting::AccountingError,
        >,
    >,
    /// The provisioned identity admitted before recording correspondence.
    pub recording_identity: Option<fsl_replay::ConformanceRecordingIdentity>,
    /// The original typed recording admission refusal, without inferred lifecycle authority.
    pub recording_refusal: Option<Box<crate::protocol_analysis::recording::RecordingRefusal>>,
    /// Native contract failure, moved with its issuing record rather than
    /// reconstructed from the terminal's catalogue projection.
    pub(crate) contract_refusal: Option<crate::contract_check::ContractRefusal>,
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
    /// The concrete transition and fairness evidence retained by refinement replay.
    pub(crate) refinement_check:
        Option<Box<ModelCheckRecord<fsl_replay::ConcreteTransition, ProtocolDiagnosticSource>>>,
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
    /// EN-5's concrete native finding when independent replay was disabled.
    pub(crate) unchecked_probabilistic_counterexample:
        Option<Spelled<fsl_replay::ProbabilisticCounterexample>>,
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
    pub protocol_conformance: Option<Box<fsl_replay::outcome::ProtocolConformanceOutput>>,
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
    /// FR-898's original false-tuple witness.
    pub finite_hyper_counterexample: Option<serde_json::Value>,
    /// Whether independent replay reproduced FR-898's false tuples.
    pub finite_hyper_checked: bool,
    /// The number of steps of a supplied trace a `finite-replay` item
    /// replayed to its proof (FR-941).
    pub replayed_steps: Option<u64>,
    /// FR-941: what a `finite-replay` item reports of a protocol claim.
    pub finite_replay: Option<Box<FiniteReplayDetail>>,
    /// Why an external provider's refutation had no usable counterexample
    /// (FR-290): the item is `inconclusive`/`replay-parity` and writes one
    /// item diagnostic with this reason (FR-621 `diagnostics`).
    pub unusable_counterexample: Option<crate::provider::UnusableCounterexample>,
    /// The original first-admission diagnostic for a declined selected
    /// snapshot, carried beside the terminal record in FR-621 `diagnostics`.
    pub item_admission_diagnostic: Option<Box<OutcomeDiagnostic>>,
    /// Canonical source diagnostics owned by this item, separate from the
    /// terminal record's disposition diagnostic.
    pub item_diagnostics: Vec<OutcomeDiagnostic>,
    /// Item-associated provider diagnostic retained for the outcome document.
    pub provider_diagnostic: Option<Box<fsl_replay::OutcomeDiagnostic>>,
    pub(crate) provider_checker: Option<fsl_replay::CertificateChecker>,
    pub(crate) authored_induction: Option<Box<crate::provider::RetainedAuthoredInduction>>,
    /// What the engine had explored when a stop left the item no native record
    /// to hold its counts (FR-621 `exploration`).
    pub stopped_exploration: Option<fsl_replay::RunStats>,
}

/// The diagnostic storage belonging to a protocol record in its analyze parent.
#[derive(Debug)]
pub enum ProtocolDiagnosticSource<Stream = Box<fsl_replay::RecordedDiagnosticStream>> {
    /// An independently supplied original diagnostic stream.
    Owned(Stream),
    /// The canonical stream owned by this same analyze record's terminal.
    Terminal,
    /// The final stream was moved into this record's precomputed outcome item.
    Outcome,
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

    /// Map the original terminal once; dispositions keep their original owner.
    /// Every sibling field moves unchanged, without allocation or admission.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    fn map_terminal<E>(self, convert: impl FnOnce(Record) -> E) -> AnalyzeRecord<E> {
        let Self {
            precomputed_outcome,
            recording_owner,
            shared_recording_output,
            recording_refusal,
            contract_refusal,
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
            refinement_check,
            protocol_check,
            zone_check,
            value_check,
            contract_check,
            exact_probabilistic,
            probabilistic_counterexample,
            unchecked_probabilistic_counterexample,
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
            finite_hyper_checked,
            replayed_steps,
            finite_replay,
            unusable_counterexample,
            item_admission_diagnostic,
            item_diagnostics,
            provider_diagnostic,
            provider_checker,
            authored_induction,
            stopped_exploration,
        } = self;
        let settlement = match settlement {
            AnalysisSettlement::Terminal(original) => {
                AnalysisSettlement::Terminal(convert(original))
            }
            AnalysisSettlement::Disposed(original) => AnalysisSettlement::Disposed(original),
        };
        AnalyzeRecord {
            precomputed_outcome,
            recording_owner,
            shared_recording_output,
            recording_refusal,
            contract_refusal,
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
            refinement_check,
            protocol_check,
            zone_check,
            value_check,
            contract_check,
            exact_probabilistic,
            probabilistic_counterexample,
            unchecked_probabilistic_counterexample,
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
            finite_hyper_checked,
            replayed_steps,
            finite_replay,
            unusable_counterexample,
            item_admission_diagnostic,
            item_diagnostics,
            provider_diagnostic,
            provider_checker,
            authored_induction,
            stopped_exploration,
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
            precomputed_outcome,
            recording_owner,
            shared_recording_output,
            recording_refusal,
            contract_refusal,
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
            refinement_check,
            protocol_check,
            zone_check,
            value_check,
            contract_check,
            exact_probabilistic,
            probabilistic_counterexample,
            unchecked_probabilistic_counterexample,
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
            finite_hyper_checked,
            replayed_steps,
            finite_replay,
            unusable_counterexample,
            item_admission_diagnostic,
            item_diagnostics,
            provider_diagnostic,
            provider_checker,
            authored_induction,
            stopped_exploration,
        } = self;
        let settlement = match settlement {
            AnalysisSettlement::Terminal(original) => match convert(original) {
                Ok(record) => AnalysisSettlement::Terminal(record),
                Err((original, error)) => {
                    let settlement = AnalysisSettlement::Terminal(original);
                    return Err((
                        Self {
                            precomputed_outcome,
                            recording_owner,
                            shared_recording_output,
                            recording_refusal,
                            contract_refusal,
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
                            refinement_check,
                            protocol_check,
                            zone_check,
                            value_check,
                            contract_check,
                            exact_probabilistic,
                            probabilistic_counterexample,
                            unchecked_probabilistic_counterexample,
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
                            finite_hyper_checked,
                            replayed_steps,
                            finite_replay,
                            unusable_counterexample,
                            item_admission_diagnostic,
                            item_diagnostics,
                            provider_diagnostic,
                            provider_checker,
                            authored_induction,
                            stopped_exploration,
                        },
                        error,
                    ));
                }
            },
            AnalysisSettlement::Disposed(original) => AnalysisSettlement::Disposed(original),
        };
        Ok(AnalyzeRecord {
            precomputed_outcome,
            recording_owner,
            shared_recording_output,
            recording_refusal,
            contract_refusal,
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
            refinement_check,
            protocol_check,
            zone_check,
            value_check,
            contract_check,
            exact_probabilistic,
            probabilistic_counterexample,
            unchecked_probabilistic_counterexample,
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
            finite_hyper_checked,
            replayed_steps,
            finite_replay,
            unusable_counterexample,
            item_admission_diagnostic,
            item_diagnostics,
            provider_diagnostic,
            provider_checker,
            authored_induction,
            stopped_exploration,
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
            precomputed_outcome: None,
            diagnostic_route: false,
            request_index,
            accounting: Box::new(fsl_replay::outcome::accounting::ItemAccounting::new(
                request_index,
                settled_by,
            )),
            recording_owner: None,
            recording_identity: None,
            recording_refusal: None,
            contract_refusal: None,
            backend_counterexample: None,
            reference_output_error: None,
            hyper_check: None,
            claim: None,
            settlement,
            non_zeno: None,
            model_check: None,
            refinement_check: None,
            protocol_check: None,
            zone_check: None,
            value_check: None,
            contract_check: None,
            exact_probabilistic: None,
            probabilistic_counterexample: None,
            unchecked_probabilistic_counterexample: None,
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
            finite_hyper_checked: false,
            state_graph: None,
            unusable_counterexample: None,
            item_admission_diagnostic: None,
            item_diagnostics: Vec::new(),
            provider_diagnostic: None,
            authored_induction: None,
            provider_checker: None,
            stopped_exploration: None,
        }
    }

    /// Apply [`CertificationPolicy::RequireCertified`] to the settled item:
    /// its terminal record and, unless that record is a certified proof, the
    /// conformance labels it writes beside it.
    fn require_certified(
        mut self,
        exec: &EvalContext<'_>,
    ) -> Result<Self, (Box<Self>, filament_exact::Stop)> {
        let certified = match self.settlement {
            AnalysisSettlement::Terminal(record) => {
                let mut record = match record.require_certified(exec.bounds(), exec.builder()) {
                    Ok(record) => record,
                    Err((original, failure)) => {
                        self.settlement = AnalysisSettlement::Terminal(original);
                        return Err((Box::new(self), failure));
                    }
                };
                let certified = matches!(
                    record.value(),
                    TerminalValue::Proved {
                        certification: fsl_replay::Certification::Certified,
                        ..
                    }
                );
                let cached_proof = self.precomputed_outcome.as_ref().is_some_and(|outcome| {
                    outcome
                        .as_ref()
                        .is_ok_and(|item| item.result() == fsl_replay::ItemLabel::Proved)
                });
                if !certified && cached_proof {
                    if let Some(Ok(item)) = self.precomputed_outcome.take() {
                        let (item, terminal) = item.refresh_after_certification(*record);
                        record = Box::new(terminal);
                        self.precomputed_outcome = Some(Ok(item));
                    }
                }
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
                fsl_replay::outcome::WithholdConformanceProofs::withhold_proofs(&mut **output);
            }
            if let Some(Ok(item)) = &mut self.precomputed_outcome {
                item.withhold_conformance_proofs();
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
        exec: &EvalContext<'_>,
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
            .and_then(|artifact| artifact.counterexample_wire(exec))
        {
            return Some(wire);
        }
        if let Some(found) = self
            .hyper_check
            .as_ref()
            .and_then(|record| record.counterexample_or_finding())
        {
            return Some(fsl_replay::hyper_counterexample_wire(found, claim));
        }
        if let Some(found) = self.refinement_counterexample() {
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
        if let Some(found) = self.counterexample() {
            return Some(fsl_replay::temporal_wire(
                found,
                self.over_reference.as_ref(),
                claim,
            ));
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
            let scope = package.checked().scope();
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
        self.unchecked_probabilistic_counterexample
            .as_ref()
            .map(|found| found.wire.clone())
            .or_else(|| {
                self.probabilistic_counterexample
                    .as_ref()
                    .map(|found| found.wire.clone())
            })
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
            .take()
            .and_then(|record| record.into_counterexample_or_finding())
        {
            return Some(Counterexample::Hyper(Box::new(found)));
        }
        if let Some(found) = self
            .refinement_check
            .take()
            .and_then(|record| record.into_counterexample())
        {
            return Some(Counterexample::Refinement(found));
        }
        if let Some(found) = self
            .model_check
            .take()
            .and_then(|record| record.into_counterexample_or_finding())
        {
            return Some(Counterexample::Temporal {
                counterexample: found,
                over: self.over_reference.take(),
            });
        }
        if let Some(found) = self
            .zone_check
            .take_if(|record| record.counterexample().is_some())
            .and_then(|record| record.into_counterexample())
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
            .take()
            .and_then(|record| record.into_counterexample_or_finding())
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
        if let Some(found) = self.unchecked_probabilistic_counterexample.take() {
            return Some(Counterexample::ProbabilisticUnchecked(found.found));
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

    /// The exact probability producer's concrete native finding when
    /// independent replay was not requested or did not complete.
    pub fn native_probabilistic_witness(&self) -> Option<&fsl_replay::ProbabilisticCounterexample> {
        self.unchecked_probabilistic_counterexample
            .as_ref()
            .map(|spelled| spelled.found.as_ref())
    }

    /// Whether this item actually completed the independent probability
    /// witness replay. A retained native witness alone does not imply replay.
    pub fn probabilistic_replay_completed(&self) -> bool {
        self.probabilistic_counterexample.is_some()
    }

    /// The counterexample a `refuted` item carries, from whichever engine
    /// settled it.
    pub fn counterexample(&self) -> Option<&TemporalCounterexample> {
        self.model_check
            .as_ref()
            .and_then(|record| record.counterexample().or_else(|| record.finding()))
            .or_else(|| {
                self.zone_check
                    .as_ref()
                    .and_then(|record| record.counterexample())
            })
    }

    /// The recorded model or protocol trace of a replayed refinement.
    #[implements("FR-630-AC-14")]
    pub(crate) fn refinement_counterexample(
        &self,
    ) -> Option<&TemporalCounterexample<fsl_replay::ConcreteTransition>> {
        self.refinement_check
            .as_ref()
            .and_then(|record| record.counterexample().or_else(|| record.finding()))
    }

    /// The counterexample a `refuted` item over a protocol subject carries.
    pub fn protocol_counterexample(&self) -> Option<&TemporalCounterexample<ProtocolTransition>> {
        self.protocol_check
            .as_ref()
            .and_then(|record| record.counterexample().or_else(|| record.finding()))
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
        exec: &EvalContext<'_>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Option<Result<OutcomeItem, OutcomeItemError>> {
        if let Some(outcome) = self.precomputed_outcome.take() {
            return Some(outcome);
        }
        self.outcome_item_using(Some(package), exec, output_owner)
    }

    #[implements("FR-286-AC-14", "FSpec-FR-331-AC-87")]
    fn outcome_item_using(
        &mut self,
        package: Option<&CheckedPackage>,
        exec: &EvalContext<'_>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Option<Result<OutcomeItem, OutcomeItemError>> {
        let kind = self
            .counterexample()
            .map(|counterexample| &counterexample.kind)
            .or_else(|| self.refinement_counterexample().map(|item| &item.kind))
            .or_else(|| {
                self.protocol_counterexample()
                    .map(|counterexample| &counterexample.kind)
            });
        let undefined = undefined_cause(kind, self.value_check.as_deref());
        let wire = self.spell(package, exec).transpose();
        let limits = fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.builder());
        let terminal = match &mut self.settlement {
            AnalysisSettlement::Terminal(terminal) => terminal.as_mut(),
            AnalysisSettlement::Disposed(_) => return None,
        };
        Some(
            wire.map_err(OutcomeItemError::from)
                .and_then(|wire| {
                    OutcomeItem::from_analyze_using(
                        terminal,
                        wire,
                        undefined,
                        output_owner,
                        &limits,
                    )
                })
                .map(|item| {
                    if let Some(owner) = &self.recording_owner {
                        item.with_shared_recording_output(owner.publication.clone())
                    } else {
                        if let Some(output) = &self.shared_recording_output {
                            item.with_shared_recording_output(output.clone())
                        } else if let Some(output) = self.protocol_conformance.take() {
                            item.with_protocol_conformance(*output)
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
            Some(ProtocolDiagnosticSource::Outcome) => self
                .precomputed_outcome
                .as_ref()
                .and_then(|outcome| outcome.as_ref().ok())
                .and_then(OutcomeItem::load_buffering_diagnostics)
                .map(Some)
                .ok_or(MissingTerminalDiagnostic {
                    request_index: self.request_index,
                }),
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
                .and_then(|model| model.load_buffering_diagnostics()),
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
                .and_then(|model| model.load_buffering_diagnostics()),
        )
    }
}

/// The cause of a claim evaluation undefined at a state: where and why. An
/// item so refuted is `refuted`, category violation, with cause
/// `undefined-evaluation`, never the `undefined` label (FR-281).
fn undefined_cause(
    kind: Option<&CounterexampleKind>,
    value: Option<&value_check::ValueCounterexample>,
) -> Option<(String, String, Option<MalformedNumberDetail>)> {
    if let Some(undefined) = value.and_then(|found| found.reproduced.violation().undefined.as_ref())
    {
        return Some((
            format!(
                "node {}, occurrence {}/{}",
                fsl_foundation::identity_text::node_for_message(undefined.locus.node()),
                undefined.locus.origin().role().as_str(),
                undefined.locus.origin().ordinal()
            ),
            undefined.reason.to_owned(),
            undefined.detail,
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
            MalformedNumberDetail::from_cause(&evaluation.cause),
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
    fn undefined_cause(&self) -> Option<(String, String, Option<MalformedNumberDetail>)> {
        match self {
            Self::Refinement(counterexample) => undefined_cause(Some(&counterexample.kind), None),
            Self::Temporal { counterexample, .. } => {
                undefined_cause(Some(&counterexample.kind), None)
            }
            Self::Protocol { counterexample, .. } => {
                undefined_cause(Some(&counterexample.kind), None)
            }
            Self::Assignments(found) => undefined_cause(None, Some(found)),
            Self::Probabilistic(_)
            | Self::ProbabilisticUnchecked(_)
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
    exec: &EvalContext<'_>,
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
        exec,
        certification,
        fsl_foundation::evidence::EvidenceMode::Checked,
        None,
        output_admission,
        &|_| None,
        None,
        None,
    )
}

/// Entry into the native adapter for one admitted Analyze item.
///
/// This event records invocation, including work that subsequently refuses.
/// Static reports do not invoke an adapter. The event carries no result
/// or execution controls.
#[derive(Clone, Copy, Debug)]
pub struct NativeAnalyzeInvocation<'a> {
    /// Position in the original request.
    pub request_index: RequestIndex,
    /// The backend whose native work is being invoked.
    pub backend: &'a BackendId,
}

/// A caller-owned sink for native invocations. It must leave execution controls unchanged.
pub type NativeAnalyzeObserver<'a> = &'a mut dyn FnMut(NativeAnalyzeInvocation<'_>);

/// A stage observed in the shared Analyze item runner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AnalyzeRouteStage {
    /// The shared item runner started considering the item.
    Attempted,
    /// The runner found admissible native adapter work, before its cancellation check.
    Admitted,
    /// The native adapter was invoked after the cancellation check.
    NativeEntry,
    /// The invoked adapter returned. Terminal settlement may still be pending.
    NativeReturned {
        /// Whether the adapter directly returned a typed refusal or error.
        /// A non-refusal report can still settle inconclusive or incomplete.
        refused: bool,
    },
}

/// One observation from the shared runner. Earlier refusals and specialized
/// routes may bypass this runner; a provider's tool execution is unobserved.
#[derive(Clone, Copy, Debug)]
pub struct AnalyzeRouteObservation<'a> {
    /// Position in the original request.
    pub request_index: RequestIndex,
    /// The negotiated backend, when one is available at this stage.
    pub backend: Option<&'a BackendId>,
    /// The stage actually reached.
    pub stage: AnalyzeRouteStage,
    /// Execution class reported by the producer that ran this item.
    /// `None` means the producer did not expose the executed route.
    pub execution_class: Option<ExecutedRouteClass>,
    /// The completed ordinary row-discovery work reported by this item.
    #[cfg(feature = "engine-probe")]
    pub ordered_discovery: Option<fsl_engine_explicit::model_check::OrderedDiscoveryCounts>,
}

/// A caller-owned route observer. It must leave execution controls unchanged.
pub type AnalyzeRouteObserver<'a> = &'a mut dyn FnMut(AnalyzeRouteObservation<'_>);

/// An observed boundary of the ordinary Analyze path.
#[implements("FR-203-AC-42")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AnalyzePhase {
    /// Read and decode the request and its direct inputs.
    Intake,
    /// Prepare and negotiate the admitted request.
    Preparation,
    /// Execute one native item adapter.
    Evaluation,
    /// Enumerate or draw native simulation traces, including coverage.
    SimulationDraw,
    /// Retain full simulation traces and findings in the returned item.
    SimulationTraceProjection,
    /// Complete reference conversion and byte admission for a simulation item.
    SimulationReferenceOutput,
    /// Construct and prepare an EN-5 probabilistic product.
    ExactProductConstruction,
    /// Repeated sparse transition-row times probability-vector work.
    SparseRepeatedMatrix,
    /// Solve the prepared EN-5 probabilistic product exactly.
    ExactRationalSolve,
    /// Produce the EN-5 probabilistic certificate or witness evidence.
    ExactEvidence,
    /// Construct or validate the candidate used to establish an ordinary EN-5 answer.
    ExactValidation,
    /// Settle an item or assemble and validate the outcome.
    Settlement,
    /// Independently check a certificate or replay a returned witness.
    IndependentChecking,
}

/// Elapsed wall time inside one owner boundary.
#[implements("FR-203-AC-42")]
#[derive(Clone, Copy, Debug)]
pub struct AnalyzePhaseObservation {
    /// Observed boundary.
    pub phase: AnalyzePhase,
    /// Time elapsed until the owner returned or refused.
    pub elapsed: std::time::Duration,
    /// Completed work at the end of native exact product construction.
    pub exact_product: Option<ExactProductWork>,
}

/// Counts read from the completed product's owning vectors.
#[derive(Clone, Copy, Debug)]
pub struct ExactProductWork {
    /// Number of retained product states.
    pub states: usize,
    /// Number of retained product edges.
    pub transitions: usize,
}

/// Opt-in phase observer. Callbacks must leave execution controls unchanged.
pub type AnalyzePhaseObserver<'a> = &'a dyn Fn(AnalyzePhaseObservation);

/// A timed owner boundary, created only for an observed operation.
pub struct AnalyzePhaseInterval<'a> {
    phase: AnalyzePhase,
    start: std::time::Instant,
    excluded: std::time::Duration,
    observer: AnalyzePhaseObserver<'a>,
    exact_product: Option<ExactProductWork>,
}

impl AnalyzePhase {
    /// Start the interval when an observer is present.
    pub fn begin(
        self,
        observer: Option<AnalyzePhaseObserver<'_>>,
    ) -> Option<AnalyzePhaseInterval<'_>> {
        observer.map(|observer| AnalyzePhaseInterval {
            phase: self,
            start: std::time::Instant::now(),
            excluded: std::time::Duration::ZERO,
            observer,
            exact_product: None,
        })
    }
}

impl AnalyzePhaseInterval<'_> {
    fn complete_exact_product(&mut self, product: &crate::exact_probabilistic::ProbProduct) {
        self.exact_product = Some(ExactProductWork {
            states: product.states.len(),
            transitions: product.edges.len(),
        });
    }

    /// Exclude a separately observed subphase from this interval's elapsed
    /// time. The excluded duration must come from a direct clock around that
    /// subphase; this keeps phase observations disjoint.
    #[implements("FR-203-AC-42")]
    pub fn exclude(&mut self, elapsed: std::time::Duration) {
        self.excluded = self.excluded.saturating_add(elapsed);
    }
}

impl Drop for AnalyzePhaseInterval<'_> {
    fn drop(&mut self) {
        (self.observer)(AnalyzePhaseObservation {
            phase: self.phase,
            elapsed: self.start.elapsed().saturating_sub(self.excluded),
            exact_product: self.exact_product,
        });
    }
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
    exec: &EvalContext<'_>,
    certification: CertificationPolicy,
    grant: Option<DiagnosticGrant>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    analyze_items_with_diagnostics_and_checkpoint(
        engines,
        items,
        cancel,
        exec,
        certification,
        fsl_foundation::evidence::EvidenceMode::Checked,
        grant,
        output_admission,
        &|_| None,
        None,
        None,
    )
}

pub(crate) fn analyze_items_with_diagnostics_and_checkpoint(
    engines: &Engines,
    items: Vec<AnalyzeItem<'_>>,
    cancel: &Cancel,
    exec: &EvalContext<'_>,
    certification: CertificationPolicy,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    grant: Option<DiagnosticGrant>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    checkpoint: ItemCheckpoint<'_>,
    observer: Option<AnalyzeRouteObserver<'_>>,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    diagnostics::admit_request(engines, &items, grant.as_ref())?;
    let owned = grant.map(|grant| (grant.budget(cancel), grant));
    let load_buffering = owned.as_ref().map(|(budget, grant)| {
        fsl_eval::simulation::protocol::LoadBufferingDiagnostics::new(budget, grant)
    });
    let context = owned
        .as_ref()
        .zip(load_buffering.as_ref())
        .map(|((_, _), load_buffering)| DiagnosticExecution {
            load_buffering,
            checkpoint,
        });
    analyze_items_with_context(
        engines,
        items,
        cancel,
        exec,
        certification,
        evidence_mode,
        context,
        output_admission,
        checkpoint,
        observer,
        phases,
    )
}

#[implements("FSpec-FR-520-AC-12", "FSpec-FR-331-AC-81", "FR-1065-AC-9")]
fn analyze_items_with_context(
    engines: &Engines,
    items: Vec<AnalyzeItem<'_>>,
    cancel: &Cancel,
    exec: &EvalContext<'_>,
    certification: CertificationPolicy,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    diagnostic: Option<DiagnosticExecution<'_>>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    checkpoint: ItemCheckpoint<'_>,
    mut observer: Option<AnalyzeRouteObserver<'_>>,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> Result<Vec<AnalyzeRecord>, AnalyzeRefusal> {
    let mut settled = crate::provider::settle_items(
        engines,
        &items,
        cancel,
        exec,
        evidence_mode,
        output_admission,
    )
    .map_err(AnalyzeRefusal::ProviderOutputAdmission)?;
    let records: Vec<AnalyzeRecord> = items
        .into_iter()
        .map(|item| {
            run(
                engines,
                item,
                cancel,
                exec,
                &mut settled,
                diagnostic,
                output_admission,
                checkpoint,
                &mut observer,
                phases,
            )
        })
        .collect::<Result<_, _>>()?;
    apply_certification_policy(certification, records, exec)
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

/// Limits and source provision used to prepare one state-graph item.
#[cfg(feature = "test-support")]
pub struct StateGraphItemSource<'a> {
    /// The original analysis limits.
    pub limits: AnalyzeLimits,
    /// The caller's provision for source identities.
    pub provision: &'a SourceProvision,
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
    source: StateGraphItemSource<'a>,
    target: &StateGraphItemTarget<'_>,
    cancel: &Cancel,
    exec: &EvalContext<'_>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Option<AnalyzeRecord>, AnalyzeRefusal> {
    let StateGraphItemSource { limits, provision } = source;
    let Some(item) = state_graph_item::state_graph_item(
        analysis,
        binding,
        limits,
        provision,
        target.key,
        target.index,
        target.form,
        target.method,
        fsl_replay::CertificationPolicy::AdmitAny,
    ) else {
        return Ok(None);
    };
    Ok(analyze_items(
        engines,
        vec![item],
        cancel,
        exec,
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
    exec: &EvalContext<'_>,
) -> (Vec<TerminalRecord>, Vec<ItemCounterexample>) {
    split_records_over(records, Some(package), exec)
}

/// [`split_records`] over the checked package `package` of the source route,
/// or over none on the package route (FR-850), whose value-validity
/// counterexample over Boolean and integer parameters is spelled without a
/// checked graph and any other fails unspelled.
pub(crate) fn split_records_over(
    records: Vec<AnalyzeRecord>,
    package: Option<&CheckedPackage>,
    exec: &EvalContext<'_>,
) -> (Vec<TerminalRecord>, Vec<ItemCounterexample>) {
    let (records, counterexamples, _) = split_records_over_retaining(records, package, exec);
    (records, counterexamples)
}

#[implements("FR-621-AC-42")]
pub(crate) fn split_records_over_retaining(
    records: Vec<AnalyzeRecord>,
    package: Option<&CheckedPackage>,
    exec: &EvalContext<'_>,
) -> (
    Vec<TerminalRecord>,
    Vec<ItemCounterexample>,
    Vec<RecordingSettlement>,
) {
    let (terminals, counterexamples, recording_settlements, _) =
        split_records_over_retaining_with_precomputed(records, package, exec);
    (terminals, counterexamples, recording_settlements)
}

type RetainedRecordSplitWithPrecomputed = (
    Vec<TerminalRecord>,
    Vec<ItemCounterexample>,
    Vec<RecordingSettlement>,
    PrecomputedOutcomes,
);

#[implements("FR-621-AC-42")]
pub(crate) fn split_records_over_retaining_with_precomputed(
    records: Vec<AnalyzeRecord>,
    package: Option<&CheckedPackage>,
    exec: &EvalContext<'_>,
) -> RetainedRecordSplitWithPrecomputed {
    let projection = SettledProjection::of(exec);
    let exec = &projection.exec();
    let mut terminals = Vec::with_capacity(records.len());
    let mut counterexamples = Vec::new();
    let mut recording_settlements = Vec::new();
    let mut precomputed_outcomes = std::collections::BTreeMap::new();
    for mut record in records {
        if let Some(outcome) = record.precomputed_outcome.take() {
            precomputed_outcomes.insert(
                record.request_index,
                PrecomputedOutcome::Item(Some(outcome)),
            );
        }
        if let Some(graph) = record.state_graph.take() {
            let (terminal, retained) =
                into_terminal_with_recording(record, &mut precomputed_outcomes);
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
            None => (record.spell(package, exec), None),
        };
        let counterexample = record.take_counterexample();
        let (mut terminal, retained) =
            into_terminal_with_recording(record, &mut precomputed_outcomes);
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
    (
        terminals,
        counterexamples,
        recording_settlements,
        precomputed_outcomes,
    )
}

fn into_terminal(record: AnalyzeRecord) -> TerminalRecord {
    terminal_from_settlement(record.request_index, record.settlement)
}

#[implements("FR-621-AC-42")]
#[implements("FR-621-AC-50")]
fn into_terminal_with_recording(
    record: AnalyzeRecord,
    precomputed_outcomes: &mut PrecomputedOutcomes,
) -> (TerminalRecord, Option<RecordingSettlement>) {
    let AnalyzeRecord {
        request_index,
        settlement,
        accounting,
        recording_owner,
        ..
    } = record;
    let terminal = terminal_from_settlement(request_index, settlement);
    let Some(owner) = recording_owner else {
        if let (Some(backend), Ok(accounting)) = (terminal.backend(), *accounting) {
            if accounting.cross_check_tool().is_some() && !terminal.settled_by_disposition() {
                precomputed_outcomes.entry(request_index).or_insert(
                    PrecomputedOutcome::LinkedSmtAccounting {
                        backend: backend.clone(),
                        accounting,
                    },
                );
            }
        }
        return (terminal, None);
    };
    let retained = RecordingSettlement {
        native_prefixes: owner.native_prefixes,
        counterexample_owner: owner.counterexample_owner,
        preparation_refusal: owner.preparation_refusal,
        payload: owner.payload,
        request_index,
        accounting: owner.accounting.record(*accounting),
        assessment: owner.assessment,
        publication: owner.publication,
    };
    (terminal, Some(retained))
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
    #[trace("FR-127-AC-23")]
    fn refused_report_keeps_its_ordinary_result_and_general_route_observation() {
        let report = EngineReport::Refused(Refusal::NotEmitted);
        let observed = report.with_execution_class(Some(ExecutedRouteClass::General));
        let (observed_result, refused, class) =
            take_native_return_observation(Ok::<_, AnalyzeRefusal>(observed));

        assert!(refused);
        assert_eq!(class, Some(ExecutedRouteClass::General));
        assert!(matches!(
            observed_result,
            Ok(EngineReport::Refused(Refusal::NotEmitted))
        ));

        let ordinary = EngineReport::Refused(Refusal::NotEmitted);
        let (ordinary_result, ordinary_refused, ordinary_class) =
            take_native_return_observation(Ok::<_, AnalyzeRefusal>(ordinary));
        assert_eq!(ordinary_refused, refused);
        assert_eq!(ordinary_class, None);
        assert!(matches!(
            ordinary_result,
            Ok(EngineReport::Refused(Refusal::NotEmitted))
        ));
    }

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

        let (admission, retained) = into_terminal_with_recording(
            AnalyzeRecord::of(
                RequestIndex::new(1),
                AnalysisSettlement::Disposed(Disposed {
                    kind: DispositionKind::InvalidRequest,
                    backend: None,
                    diagnostic: diagnostic(),
                }),
            ),
            &mut PrecomputedOutcomes::new(),
        );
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
#[implements("FR-127-AC-23")]
fn run(
    engines: &Engines,
    item: AnalyzeItem<'_>,
    cancel: &Cancel,
    exec: &EvalContext<'_>,
    settled: &mut crate::provider::Settled,
    diagnostic_execution: Option<DiagnosticExecution<'_>>,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    checkpoint: ItemCheckpoint<'_>,
    observer: &mut Option<AnalyzeRouteObserver<'_>>,
    phases: Option<AnalyzePhaseObserver<'_>>,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    if let Some(observe) = observer.as_mut() {
        observe(AnalyzeRouteObservation {
            request_index: item.index,
            backend: item.disposition.target().map(|candidate| candidate.id()),
            stage: AnalyzeRouteStage::Attempted,
            execution_class: None,
            #[cfg(feature = "engine-probe")]
            ordered_discovery: None,
        });
    }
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
    if family.is_none_or(|family| !capability_applies_to_declaration(kind, family)) {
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
    // evaluator for its target. On the package route that includes an
    // operation-contract item naming a contract provider, which the package
    // route does not yet send to the provider (QSL-2934); a bounded `pre` or
    // `post` item routed to the contract check has an evaluator and is
    // answered.
    let Some(work) = work else {
        return disposed(DispositionKind::Unsupported, Some(unsupported_kind(kind)));
    };
    let invokes_native = matches!(&work, ItemWork::Engine(_));
    #[cfg(feature = "engine-probe")]
    let observe_discovery = invokes_native && observer.is_some();
    #[cfg(feature = "engine-probe")]
    let ordered_discovery = std::cell::Cell::new(None);
    let mut notify_native = |stage, execution_class| {
        if let Some(observe) = observer.as_mut().filter(|_| invokes_native) {
            observe(AnalyzeRouteObservation {
                request_index: index,
                backend: Some(&backend),
                stage,
                execution_class,
                #[cfg(feature = "engine-probe")]
                ordered_discovery: ordered_discovery.get(),
            });
        }
    };
    notify_native(AnalyzeRouteStage::Admitted, None);
    // Sample a frontend deadline before entering this item's work. The
    // settlement vector may contain provider answers for every item already,
    // but those answers are not terminal records until this item is projected.
    // If the deadline is reached at this boundary, preserve earlier records
    // and settle this and later supported items as incomplete without asking
    // result materialization to run under the newly cancelled context.
    if let Some(source) = checkpoint(index).or_else(|| cancel.cause()) {
        let mut interrupted = record(terminal(TerminalRecord::incomplete(
            index,
            backend,
            interrupted_cause(source),
        )))?;
        if let Some(Ok(answer)) = settled.remove(&index) {
            if let Some(accounting) = answer.into_cross_check_accounting() {
                *interrupted.accounting = Ok(accounting);
            }
        }
        return Ok(interrupted);
    }
    let report = match work {
        ItemWork::Engine(work) | ItemWork::ReportOnly(work) => {
            notify_native(AnalyzeRouteStage::NativeEntry, None);
            let evaluation = AnalyzePhase::Evaluation.begin(phases.filter(|_| invokes_native));
            let execute = || {
                work(
                    cancel,
                    engine,
                    claim.as_ref(),
                    diagnostic_execution.filter(|_| diagnostic_route),
                    output_admission,
                    phases,
                )
            };
            #[cfg(feature = "engine-probe")]
            let outcome = if observe_discovery {
                let (outcome, observed) =
                    fsl_engine_explicit::model_check::probe_ordered_discovery(execute);
                ordered_discovery.set(observed);
                outcome
            } else {
                execute()
            };
            #[cfg(not(feature = "engine-probe"))]
            let outcome = execute();
            drop(evaluation);
            let (outcome, refused, execution_class) = take_native_return_observation(outcome);
            notify_native(
                AnalyzeRouteStage::NativeReturned { refused },
                execution_class,
            );
            outcome?
        }
        ItemWork::Provider(work) => crate::provider::finish(
            *work,
            settled.remove(&index),
            cancel,
            engine,
            exec,
            output_admission,
        )?,
    };
    let _settlement = AnalyzePhase::Settlement.begin(phases);
    let report = match report {
        EngineReport::Settled(mut record) => {
            record.claim = claim;
            record.diagnostic_route = diagnostic_route;
            return Ok(*record);
        }
        report => report,
    };
    let report = match (report, kind, operation_contract_finite_bound_available) {
        (
            EngineReport::Refused(Refusal::RequiresBound),
            Capability::OperationContract,
            Some(finite_bound_available),
        ) => EngineReport::Refused(Refusal::OperationContractRequiresBound {
            finite_bound_available,
            name: None,
        }),
        (report, _, _) => report,
    };
    settle_finished_report(
        index,
        kind,
        engine,
        report,
        cancel,
        exec,
        claim,
        diagnostic_route,
        backend,
        output_admission,
        false,
        checkpoint(index),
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

fn is_nonportable_contract_stop(stop: &fsl_eval::simulation::ExpansionFailure) -> bool {
    stop.allocation_requested().is_some()
        || matches!(stop, fsl_eval::simulation::ExpansionFailure::Fault(_))
}

fn has_native_contract_stop(refusal: Option<&crate::contract_check::ContractRefusal>) -> bool {
    matches!(
        refusal,
        Some(crate::contract_check::ContractRefusal::Expansion(stop)) if is_nonportable_contract_stop(stop)
    )
}

fn provider_has_native_contract_stop(report: &crate::provider::ProviderReport) -> bool {
    use crate::provider::ProviderReport;
    match report {
        ProviderReport::Accounted { report, .. } | ProviderReport::Reported { report, .. } => {
            provider_has_native_contract_stop(report)
        }
        ProviderReport::Contract(report) => has_native_contract_stop(report.2.as_ref()),
        _ => false,
    }
}

fn must_settle_original_refusal(report: &EngineReport) -> bool {
    match report {
        EngineReport::Refused(Refusal::ReplayMaterialization(_)) => true,
        EngineReport::Contract(report) => has_native_contract_stop(report.2.as_ref()),
        EngineReport::Provider(report) => provider_has_native_contract_stop(report),
        EngineReport::Accounted { original, .. }
        | EngineReport::RecordingIdentity { original, .. }
        | EngineReport::SmtCrossChecked { original, .. }
        | EngineReport::ConsumingUse { original, .. } => must_settle_original_refusal(original),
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
#[implements("FR-621-AC-37", "FR-621-AC-47")]
fn settle_finished_report(
    index: RequestIndex,
    kind: Capability,
    engine: &Engine,
    report: EngineReport,
    cancel: &Cancel,
    exec: &EvalContext<'_>,
    claim: Option<OccurrenceKey>,
    diagnostic_route: bool,
    backend: BackendId,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    defer_accounting: bool,
    deadline_stop: Option<filament_exact::CancelCause>,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    if must_settle_original_refusal(&report) {
        return settle(index, kind, engine, report, output_admission, exec);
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
        _ => deadline_stop.or_else(|| {
            verdict_cancellation(&report)
                .map_or_else(|| cancel.tripped(), |settled| settled.cause())
        }),
    };
    if let Some(source) = verdict_cancel {
        let explored = explored_counts(&report);
        // The engine ran: keep its accounting owner so the incomplete item
        // still reports its limits, warnings and tool (FR-621-AC-37).
        let (terminal_record, owner) = if matches!(report, EngineReport::Provider(_)) {
            let ran = settle(index, kind, engine, report, output_admission, exec)?;
            (
                TerminalRecord::incomplete(index, backend, interrupted_cause(source)),
                Some(*ran.accounting),
            )
        } else {
            let owner = retained_accounting(&report).cloned();
            (cancelled_terminal(report, index, backend, source), owner)
        };
        let mut cancelled = record(terminal(terminal_record));
        cancelled.diagnostic_route = diagnostic_route;
        cancelled.stopped_exploration = explored;
        // Only a result-settled owner carries over: a report `settle` turned
        // into a disposition holds disposition identity, which the cancelled
        // (result-settled) item must not inherit.
        if let Some(Ok(owner)) = owner {
            if owner.settled_by() == fsl_replay::outcome::accounting::AccountingSettlement::Result {
                *cancelled.accounting = Ok(owner);
            }
        }
        if !defer_accounting {
            settlement::accounting::finish(&mut cancelled, engine, output_admission, exec);
        }
        return Ok(cancelled);
    }
    let mut record = AnalyzeRecord {
        claim,
        diagnostic_route,
        ..settle(index, kind, engine, report, output_admission, exec)?
    };
    if !defer_accounting {
        settlement::accounting::finish(&mut record, engine, output_admission, exec);
    }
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
    | EngineReport::SmtCrossChecked { original, .. }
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

/// What the engine explored for `report`, from its record or, where the
/// outcome was not settled, from the counts kept beside its accounting.
#[implements("FR-621-AC-47")]
fn explored_counts(report: &EngineReport) -> Option<fsl_replay::RunStats> {
    let mut report = report;
    let mut kept = None;
    loop {
        report = match report {
            EngineReport::Accounted {
                original, explored, ..
            } => {
                kept = kept.or(*explored);
                original
            }
            EngineReport::RecordingIdentity { original, .. }
            | EngineReport::SmtCrossChecked { original, .. }
            | EngineReport::ConsumingUse { original, .. } => original,
            _ => break,
        };
    }
    match report {
        EngineReport::Model(record) | EngineReport::Clause(record, ..) => record.exploration(),
        EngineReport::Protocol(record, _) => record.exploration(),
        EngineReport::StateGraph(graph) => Some(graph.exploration),
        _ => None,
    }
    .or(kept)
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
        | EngineReport::SmtCrossChecked { original, .. }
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
        | EngineReport::SmtCrossChecked { original, .. }
        | EngineReport::ConsumingUse { original, .. } => {
            cancelled_terminal(*original, index, backend, source)
        }
        EngineReport::Protocol(record, _) => {
            fsl_replay::cancelled_model_terminal(*record, index, backend, source)
        }
        EngineReport::FiniteReplay(report) => {
            use crate::protocol_analysis::FiniteReplayReport;
            match *report {
                FiniteReplayReport::Claim(claim) => match claim.refuted {
                    Some(refuted) => fsl_replay::cancelled_model_terminal(
                        *refuted.record,
                        index,
                        backend,
                        source,
                    ),
                    None => TerminalRecord::incomplete(index, backend, interrupted_cause(source)),
                },
                FiniteReplayReport::UndefinedStep { refuted, .. } => {
                    fsl_replay::cancelled_model_terminal(*refuted.record, index, backend, source)
                }
                FiniteReplayReport::Replayed(_) | FiniteReplayReport::Declined { .. } => {
                    TerminalRecord::incomplete(index, backend, interrupted_cause(source))
                }
            }
        }
        EngineReport::GlobalConformance(report) => {
            report.terminal.into_stopped(interrupted_record(source))
        }
        _ => TerminalRecord::incomplete(index, backend, interrupted_cause(source)),
    }
}

fn terminal(record: TerminalRecord) -> AnalysisSettlement {
    AnalysisSettlement::Terminal(Box::new(record))
}

/// Complete accounting once for a protocol verdict already decided by its
/// original native operation, before independently owned diagnostic output.
#[implements("FR-621-AC-37", "FR-226-AC-13")]
pub(crate) fn finish_protocol_analysis(
    index: RequestIndex,
    engine: &Engine,
    terminal_record: TerminalRecord,
    artifact: Option<crate::protocol_analysis::ProtocolAnalysisArtifact>,
    accounting: Result<
        fsl_replay::outcome::accounting::ItemAccounting,
        fsl_replay::outcome::accounting::AccountingError,
    >,
    output: &mut fsl_foundation::budget::OutputAdmission,
    exec: &EvalContext<'_>,
) -> EngineReport {
    let mut record = AnalyzeRecord::of(index, terminal(terminal_record));
    record.protocol_analysis = artifact.map(Box::new);
    *record.accounting = accounting;
    settlement::accounting::finish(&mut record, engine, output, exec);
    EngineReport::Settled(Box::new(record))
}

enum NativeModelRetention<T: fsl_eval::simulation::SubjectTransition> {
    Metadata {
        original: Box<ModelCheckRecord<T>>,
        failure: filament_exact::Stop,
    },
    Terminal(Box<fsl_replay::ModelCheckTerminalRetentionError<T>>),
}

/// Settle a model-check record without re-entering the large report dispatcher.
#[implements("FR-531-AC-30")]
fn settle_model_record(
    model: Box<ModelCheckRecord<ModelTransition>>,
    index: RequestIndex,
    backend: BackendId,
    exec: &EvalContext<'_>,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    let (terminal_record, model) =
        retain_model_record(model, index, backend, exec).map_err(model_retention_refusal)?;
    Ok(AnalyzeRecord {
        model_check: Some(model),
        ..AnalyzeRecord::of(index, terminal(terminal_record))
    })
}

/// The bytes reserved for a retained protocol or model record with its
/// diagnostic stream inline, whatever its stored layout.
#[implements("FR-226-AC-6", "FR-226-AC-16")]
const fn model_record_storage_bytes<T: fsl_eval::simulation::SubjectTransition>() -> usize {
    std::mem::size_of::<
        ModelCheckRecord<T, ProtocolDiagnosticSource<fsl_replay::RecordedDiagnosticStream>>,
    >()
}

/// A retained model terminal record beside the record it was settled from.
type RetainedModelRecord<T> = (
    TerminalRecord,
    Box<ModelCheckRecord<T, ProtocolDiagnosticSource>>,
);

/// The cancellation an item obeys and the output allowance it spends.
pub(crate) struct ItemControl<'a> {
    pub(crate) cancel: &'a filament_exact::Cancel,
    pub(crate) output_owner: &'a mut fsl_foundation::budget::OutputAdmission,
}

#[implements("FR-226-AC-6", "FR-226-AC-16")]
fn retain_model_record<T: fsl_eval::simulation::SubjectTransition>(
    model: Box<ModelCheckRecord<T>>,
    index: RequestIndex,
    backend: BackendId,
    exec: &EvalContext<'_>,
) -> Result<RetainedModelRecord<T>, NativeModelRetention<T>> {
    // Preserve the canonical evidence-validation precedence over materialization.
    if matches!(model.value().native_value(), TerminalValue::Refuted)
        && model.counterexample().is_none()
        && model.finding().is_none()
    {
        return Err(NativeModelRetention::Terminal(Box::new(
            fsl_replay::ModelCheckTerminalRetentionError::Terminal {
                original: *model,
                refusal: fsl_replay::TerminalRecordRefusal::RefutedWithoutCounterexample,
            },
        )));
    }
    let lease = match exec.bounds().poll().and_then(|()| {
        exec.builder().reserve(filament_exact::length_amount(
            model_record_storage_bytes::<T>(),
        ))
    }) {
        Ok(lease) => lease,
        Err(failure) => {
            return Err(NativeModelRetention::Metadata {
                original: model,
                failure,
            })
        }
    };
    let (terminal, original) = fsl_replay::retain_model_terminal(
        *model,
        index,
        backend,
        exec.bounds(),
        exec.builder(),
        |stream| stream.map(|_| ProtocolDiagnosticSource::Terminal),
    )
    .map_err(|error| NativeModelRetention::Terminal(Box::new(error)))?;
    Ok((terminal, original.into_retained_box(lease)))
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

/// The incomplete cause of a stopped context: a deadline is `TimedOut`, a
/// cancel is `Cancelled`, a search limit of an EN-6 or retained-state setting
/// is `LimitReached` naming it (FSpec FR-418-AC-20), and every other bound
/// stop is `ResourceExhausted`. None of them is a verdict.
pub(crate) fn stop_cause(record: &fsl_foundation::stop_record::StopRecord) -> IncompleteCause {
    IncompleteCause::Stopped {
        stop: Box::new(record.clone()),
    }
}

pub(crate) fn interrupted_cause(cause: filament_exact::CancelCause) -> IncompleteCause {
    IncompleteCause::Stopped {
        stop: Box::new(interrupted_record(cause)),
    }
}

/// The record of the caller's cancellation or expired deadline.
pub(crate) fn interrupted_record(
    cause: filament_exact::CancelCause,
) -> fsl_foundation::stop_record::StopRecord {
    fsl_foundation::stop_record::StopRecord::from_kernel(
        filament_exact::Stop::Cancelled { cause },
        fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
    )
    .expect("a cancellation is a common stop")
}

pub(crate) fn kernel_incomplete(stop: filament_exact::Stop) -> IncompleteCause {
    match fsl_foundation::stop_record::StopRecord::from_kernel(
        stop,
        fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
    ) {
        Ok(stop) => IncompleteCause::Stopped {
            stop: Box::new(stop),
        },
        Err(_) => IncompleteCause::ResourceExhausted,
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
        Ok(Outcome::Incomplete(stop)) => {
            TerminalRecord::incomplete(index, backend, stop_cause(stop))
        }
        Ok(Outcome::WindowLimitReached(reached)) => TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::Stopped {
                stop: Box::new(ModelCheckLimit::MaxWindowValues.stop_record(reached.limit, None)),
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

enum Overlay {
    Accounting(
        Box<
            Result<
                fsl_replay::outcome::accounting::ItemAccounting,
                fsl_replay::outcome::accounting::AccountingError,
            >,
        >,
        Option<fsl_replay::RunStats>,
    ),
    RecordingIdentity(fsl_replay::ConformanceRecordingIdentity),
    SmtCrossCheck(fsl_replay::CrossCheckRun),
    Clause(
        Option<ObjectReference>,
        Option<fsl_replay::NonZeno>,
        Option<fsl_replay::ReferenceOutput>,
    ),
    ConsumingUse(
        Box<fsl_package::occurrence_source::UseSourceRefusal>,
        OccurrenceKey,
    ),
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
#[implements("FR-237-AC-16")]
#[implements("FR-144-AC-12")]
#[implements("FR-255-AC-1")]
#[implements("FR-289-AC-3")]
#[implements("FR-731-AC-3", "FSpec-FR-051-AC-9")]
#[implements("FR-104-AC-20")]
#[implements("FR-356-AC-9")]
#[implements("FR-127-AC-23")]
fn settle(
    index: RequestIndex,
    kind: Capability,
    engine: &Engine,
    report: EngineReport,
    output_admission: &mut fsl_foundation::budget::OutputAdmission,
    exec: &EvalContext<'_>,
) -> Result<AnalyzeRecord, AnalyzeRefusal> {
    // Unwrap report decorators iteratively to avoid one large stack frame per
    // adapter layer.
    let mut overlays = Vec::new();
    let mut pending_report = report;
    let report = loop {
        match pending_report {
            EngineReport::ExecutionClass { original, .. } => {
                pending_report = *original;
            }
            EngineReport::Accounted {
                original,
                accounting,
                explored,
            } => {
                overlays.push(Overlay::Accounting(accounting, explored));
                pending_report = *original;
            }
            EngineReport::RecordingIdentity { original, identity } => {
                overlays.push(Overlay::RecordingIdentity(identity));
                pending_report = *original;
            }
            EngineReport::SmtCrossChecked { original, run } => {
                overlays.push(Overlay::SmtCrossCheck(run));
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
    let mut settled: Box<AnalyzeRecord> = match report {
        EngineReport::Settled(_) => {
            unreachable!("pre-settled protocol records return through run")
        }
        EngineReport::Accounted { .. }
        | EngineReport::ExecutionClass { .. }
        | EngineReport::RecordingIdentity { .. }
        | EngineReport::SmtCrossChecked { .. }
        | EngineReport::Clause(..) => {
            unreachable!("report decorators are unwrapped before settlement")
        }
        EngineReport::ConsumingUse { .. } => {
            unreachable!("consuming-use reports are unwrapped before settlement")
        }
        EngineReport::Hyper(hyper, wire) => fallible_arm(|| {
            let (terminal_record, hyper) = <TerminalRecord as TerminalRecordSettlement>::of_hyper(
                index,
                backend,
                hyper,
                exec.bounds(),
                exec.builder(),
            )
            .map_err(AnalyzeRefusal::HyperTerminalRetention)?;
            Ok::<_, AnalyzeRefusal>(AnalyzeRecord {
                hyper_check: Some(hyper),
                backend_counterexample: wire,
                ..AnalyzeRecord::of(index, terminal(terminal_record))
            })
        })?,
        EngineReport::Refinement(model, steps, wire, replay) => fallible_arm(|| {
            let (settled, refinement) =
                retain_model_record(model, index, backend, exec).map_err(|error| match error {
                    NativeModelRetention::Metadata { original, failure } => {
                        AnalyzeRefusal::RefinementMetadataRetention { original, failure }
                    }
                    NativeModelRetention::Terminal(error) => {
                        AnalyzeRefusal::RefinementTerminalRetention(error)
                    }
                })?;
            Ok::<_, AnalyzeRefusal>(AnalyzeRecord {
                refinement_check: Some(refinement),
                refinement_steps: steps,
                refinement_replay: replay,
                backend_counterexample: wire,
                ..AnalyzeRecord::of(index, terminal(settled))
            })
        })?,
        EngineReport::Model(model) => {
            fallible_arm(|| settle_model_record(model, index, backend, exec))?
        }
        EngineReport::Value(report) => boxed_arm(|| {
            let (settled_record, counterexample) = settlement::value(*report, index, backend);
            let mut settled = record(terminal(settled_record), None);
            settled.value_check = counterexample.map(Box::new);
            settled
        }),
        EngineReport::Provider(report) => boxed_arm(|| {
            let provider =
                crate::provider::settle_report(*report, index, backend, engine.descriptor.party());
            let mut settled = record(terminal(provider.record), None);
            settled.provider_diagnostic = provider.diagnostic.map(Box::new);
            settled.authored_induction = provider.authored_induction;
            settled.provider_checker = provider.checker;
            if let Some(accounting) = provider.accounting {
                *settled.accounting = Ok(accounting);
            }
            settled.contract_refusal = provider.contract_refusal;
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
        }),
        EngineReport::Contract(report) => boxed_arm(|| {
            let (settled_record, counterexample, original_refusal) = *report;
            let mut settled = record(terminal(settled_record), None);
            settled.contract_refusal = original_refusal;
            settled.contract_check = counterexample.map(|(found, wire)| Spelled {
                found: Box::new(found),
                wire,
            });
            settled
        }),
        EngineReport::Protocol(protocol, subject) => fallible_arm(|| {
            let (settled, protocol) = retain_model_record(protocol, index, backend, exec)
                .map_err(protocol_retention_refusal)?;
            Ok::<_, AnalyzeRefusal>(AnalyzeRecord {
                protocol_check: Some(protocol),
                protocol_subject: subject.map(|subject| *subject),
                ..AnalyzeRecord::of(index, terminal(settled))
            })
        })?,
        EngineReport::Statistical(statistical, output) => boxed_arm(|| {
            let mut terminal_record =
                fsl_replay::settle::statistical_terminal_record(*statistical, index, backend);
            if let Some(transition) = output.transition {
                terminal_record = terminal_record.with_backend_transition(transition);
            }
            if let Some(verdict) = output.verdict {
                terminal_record = terminal_record.with_backend_verdict(verdict);
            }
            record(terminal(terminal_record), None)
        }),
        EngineReport::FiniteReplay(report) => fallible_arm(|| {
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
                    related,
                } => {
                    let declined = TerminalRecord::declined_with(
                        index,
                        backend,
                        ProofRefusalCause::InvalidInput,
                        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        CatalogCode::new("invalid_runtime_input", cause),
                    );
                    let mut detail: serde_json::Map<String, serde_json::Value> = position
                        .map(|position| ("position".to_owned(), serde_json::json!(position)))
                        .into_iter()
                        .chain(path.map(|path| ("path".to_owned(), serde_json::json!(path))))
                        .collect();
                    if let Some((node, relationship)) = related {
                        detail.insert("node".into(), node.into());
                        detail.insert("relationship".into(), relationship.into());
                    }
                    if detail.is_empty() {
                        declined
                    } else {
                        declined.with_diagnostic_detail(detail)
                    }
                }
                FiniteReplayReport::Claim(mut claim) => {
                    if claim.refuted.is_none() {
                        claim.evaluation = match claim.evaluation {
                            Ok(outcome) => {
                                match outcome.try_share_family(exec.bounds(), exec.builder()) {
                                    Ok(outcome) => Ok(outcome),
                                    Err((original, failure)) => {
                                        claim.evaluation = Ok(original);
                                        let record = exec.portable_stop(failure.clone(), None).ok();
                                        return Err(AnalyzeRefusal::FiniteReplayRetention {
                                            original: claim,
                                            failure,
                                            record,
                                        });
                                    }
                                }
                            }
                            Err(refusal) => Err(refusal),
                        };
                    }
                    let terminal = match claim.refuted.take() {
                        Some(refuted) => {
                            let (terminal, native) =
                                retain_model_record(refuted.record, index, backend, exec)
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
                        refuted
                            .record
                            .counterexample()
                            .and_then(|found| match &found.kind {
                                CounterexampleKind::UndefinedEvaluation(evaluation) => {
                                    Some(evaluation.cause.clone())
                                }
                                _ => None,
                            });
                    let (terminal, native) =
                        retain_model_record(refuted.record, index, backend, exec)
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
            Ok::<_, AnalyzeRefusal>(AnalyzeRecord {
                replayed_steps: replayed,
                protocol_check,
                protocol_subject,
                finite_replay: finite_replay.map(Box::new),
                ..record(terminal(settled_record), None)
            })
        })?,
        EngineReport::GlobalConformance(report)
            if report.output.is_some() && report.shared_recording_output.is_some() =>
        {
            let broken = CatalogCode::new("runtime_invariant", "established-invariant-broken");
            let failed = terminal(TerminalRecord::failed_with(index, backend, broken));
            return Ok(record(failed, None));
        }
        EngineReport::GlobalConformance(report) => boxed_arm(|| AnalyzeRecord {
            recording_owner: report.recording_owner.map(Box::new),
            shared_recording_output: report.shared_recording_output,
            protocol_conformance: report.output.map(Box::new),
            protocol_conformance_counterexample: report.counterexample,
            ..record(terminal(report.terminal), None)
        }),
        EngineReport::FiniteHyper(report) => boxed_arm(|| AnalyzeRecord {
            finite_hyper_counterexample: report.counterexample,
            finite_hyper_checked: report.checked,
            ..record(terminal(report.terminal), None)
        }),
        EngineReport::Exact(exact) => fallible_arm(|| {
            let region_cause = match exact.as_ref() {
                exact::ExactReport::Settled(stop) => stop.region_cause(),
                _ => None,
            };
            let (settled_record, evidence, counterexample) = exact.settle(index, backend, exec)?;
            let mut settled = record(terminal(settled_record), None);
            settled.region_cause = region_cause;
            settled.exact_probabilistic = evidence;
            match counterexample {
                Some(exact::SpelledWitness::Replayed {
                    found,
                    wire,
                    output,
                }) => {
                    settled.backend_counterexample = output;
                    settled.probabilistic_counterexample = Some(Spelled { found, wire });
                }
                Some(exact::SpelledWitness::Unchecked {
                    found,
                    wire,
                    output,
                }) => {
                    settled.backend_counterexample = output;
                    settled.unchecked_probabilistic_counterexample =
                        Some(Spelled { found, wire });
                }
                None => {}
            }
            Ok::<_, AnalyzeRefusal>(settled)
        })?,
        EngineReport::ClosedForm(report) => boxed_arm(|| {
            let schedule_item::ClosedFormReport {
                terminal: settled_terminal,
                outcome,
                miss,
            } = *report;
            let settlement = terminal(settled_terminal);
            AnalyzeRecord {
                closed_form: Some(Box::new(outcome)),
                schedule_miss: miss.map(Box::new),
                ..AnalyzeRecord::of(index, settlement)
            }
        }),
        EngineReport::HybridObservation(value) => boxed_arm(|| {
            let native = if matches!(
                value.native_value(),
                TerminalValue::Proved { .. } | TerminalValue::Refuted
            ) {
                TerminalRecord::failed(index, backend)
            } else {
                TerminalRecord::from_nonrefuting_value(index, backend.clone(), value)
                    .unwrap_or_else(|_| TerminalRecord::failed(index, backend))
            };
            AnalyzeRecord::of(index, terminal(native))
        }),
        EngineReport::Hybrid(report) => boxed_arm(|| {
            let hybrid_item::HybridReport {
                terminal: native_terminal,
                counterexample,
                wire,
                certificate,
                disagreement,
            } = *report;
            let settlement = terminal(native_terminal);
            AnalyzeRecord {
                hybrid_counterexample: counterexample.map(|found| Spelled { found, wire }),
                hybrid_certificate: certificate,
                hybrid_disagreement: disagreement,
                ..AnalyzeRecord::of(index, settlement)
            }
        }),
        EngineReport::TaskProduct(report, proof_value) => {
            boxed_arm(|| settle_frames::task_product(index, backend, report, proof_value))
        }
        EngineReport::StateGraph(mut graph) => fallible_arm(|| {
            let terminal_record = match TerminalRecord::of_state_graph(
                index,
                backend,
                graph.record,
                exec.bounds(),
                exec.builder(),
            ) {
                Ok((terminal_record, original)) => {
                    graph.record = original;
                    terminal_record
                }
                Err(original) => {
                    let (original, failure) = *original;
                    graph.record = original;
                    return Err(AnalyzeRefusal::GraphValueRetention {
                        original: graph,
                        failure,
                    });
                }
            };
            Ok::<_, AnalyzeRefusal>(AnalyzeRecord {
                state_graph: Some(graph),
                ..AnalyzeRecord::of(index, terminal(terminal_record))
            })
        })?,
        EngineReport::Zone(zone, zone_over, output) => fallible_arm(|| {
            let (zone, terminal_record) = zone
                .retain_terminal(index, backend, exec.bounds(), exec.builder())
                .map_err(|(original, failure)| AnalyzeRefusal::ZoneValueRetention {
                    original,
                    failure,
                })?;
            let settlement = terminal(terminal_record);
            Ok::<_, AnalyzeRefusal>(AnalyzeRecord {
                zone_check: Some(zone),
                over_reference: zone_over,
                backend_counterexample: output,
                ..AnalyzeRecord::of(index, settlement)
            })
        })?,
        // Keep the operation-contract disposition off the refusal frame:
        // that frame also holds temporaries for unrelated refusal variants.
        EngineReport::Refused(Refusal::OperationContractRequiresBound {
            finite_bound_available,
            name,
        }) => boxed_arm(|| {
            if finite_bound_available {
                disposed(
                    DispositionKind::RequiresBound,
                    DispositionDiagnostic {
                        code: CatalogCode::new("requires_bound", "requires-bound"),
                        payload: name.map_or(Payload::None, |name| {
                            Payload::OperationContractBound {
                                name,
                                suggested_type: "Int[lo, hi]",
                            }
                        }),
                    },
                    backend,
                )
            } else {
                disposed(
                    DispositionKind::Unsupported,
                    DispositionDiagnostic {
                        code: CatalogCode::new("unsupported_projection", "unbounded-extent"),
                        payload: Payload::Unbounded {
                            kind,
                            candidate: backend.clone(),
                            modes: engine.modes(kind),
                            bound: None,
                            operation_contract_bound: name.map(|name| (name, "Int[lo, hi]")),
                        },
                    },
                    backend,
                )
            }
        }),
        EngineReport::Refused(refusal) => fallible_arm(|| {
            Ok::<_, AnalyzeRefusal>(match refusal {
                Refusal::Declined(cause, code, diagnostic) => record(
                    terminal_by(|| {
                        TerminalRecord::declined_with(index, backend, cause, code, diagnostic)
                    }),
                    None,
                ),
                Refusal::DeclinedWithDetail(cause, code, diagnostic, detail) => record(
                    terminal_by(|| {
                        TerminalRecord::declined_with(index, backend, cause, code, diagnostic)
                            .with_diagnostic_detail(*detail)
                    }),
                    None,
                ),
                #[cfg(test)]
                Refusal::DeclinedWithAdmissionDiagnostic(
                    cause,
                    code,
                    diagnostic,
                    detail,
                    item_admission_diagnostic,
                ) => AnalyzeRecord {
                    item_admission_diagnostic: Some(item_admission_diagnostic),
                    ..AnalyzeRecord::of(
                        index,
                        terminal_by(|| {
                            TerminalRecord::declined_with(index, backend, cause, code, diagnostic)
                                .with_diagnostic_detail(*detail)
                        }),
                    )
                },
                Refusal::Identity(error) => settle_frames::identity_refusal(index, backend, error),
                Refusal::DeclinedWithOutcomeDiagnostic(cause, code, catalog, diagnostic) => {
                    // FR-272's input path is the pointer within the document.
                    // Only the native Document locus carries the caller's file.
                    let mut detail = serde_json::Map::new();
                    if let Some(fsl_replay::OutcomeLocus::Document { pointer, .. }) =
                        diagnostic.locus()
                    {
                        detail.insert(
                            "path".to_owned(),
                            serde_json::Value::String(pointer.clone()),
                        );
                    }
                    let mut record = record(
                        terminal_by(|| {
                            TerminalRecord::declined_with(index, backend, cause, code, catalog)
                                .with_diagnostic_detail(detail)
                        }),
                        None,
                    );
                    record.item_diagnostics.push(*diagnostic);
                    record
                }
                Refusal::Recording(error) => *fallible_arm(|| {
                    use filament_semantic_value::catalog::CatalogCoded;
                    let prefix_stop = match error.native_prefix() {
                        Some(fsl_replay::NativeProtocolPrefixRefusal::Stopped { stop, .. }) => {
                            Some(
                                exec.portable_stop(stop.clone(), None)
                                    .map_err(|failure| AnalyzeRefusal::RecordingStop(failure.0))?,
                            )
                        }
                        Some(fsl_replay::NativeProtocolPrefixRefusal::RecordedStop(stop)) => {
                            Some(stop.clone())
                        }
                        _ => None,
                    };
                    let terminal_record = match (
                        prefix_stop,
                        error.native_join().and_then(|failure| failure.limit()),
                    ) {
                        (Some(stop), _) => TerminalRecord::incomplete(
                            index,
                            backend,
                            IncompleteCause::Stopped { stop },
                        ),
                        (None, Some(limit)) => {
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
                        (None, None) => TerminalRecord::failed_with(
                            index,
                            backend,
                            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                        ),
                    };
                    let mut settled = record(terminal(terminal_record), None);
                    settled.recording_refusal = Some(error);
                    Ok(settled)
                })?,
                Refusal::ReferenceOutput(error) => {
                    settle_reference_output_error(index, backend, error)
                }
                Refusal::TaskReplay(error) => return Err(AnalyzeRefusal::TaskReplay(error)),
                Refusal::TaskCounterexampleWire(error) => {
                    return Err(AnalyzeRefusal::TaskCounterexampleWire(error))
                }
                Refusal::ReplayMaterialization(original) => {
                    return Err(AnalyzeRefusal::ReplayMaterialization(original))
                }
                Refusal::Incomplete(cause) => record(
                    terminal_by(|| TerminalRecord::incomplete(index, backend, cause)),
                    None,
                ),
                Refusal::KernelStop(stop) => return Err(AnalyzeRefusal::ValueKernelStop(stop)),
                Refusal::Allocation {
                    requested,
                    location,
                } => record(
                    terminal_by(|| {
                        TerminalRecord::allocation_failed_with_location(
                            index,
                            backend,
                            requested,
                            location.as_ref(),
                        )
                    }),
                    None,
                ),
                Refusal::NativeExactBuild(issue) => match issue.allocation() {
                    Some((requested, location)) => record(
                        terminal_by(|| {
                            TerminalRecord::allocation_failed_with_location(
                                index, backend, requested, location,
                            )
                        }),
                        None,
                    ),
                    None => record(
                        terminal_by(|| TerminalRecord::failed_with(index, backend, items::BROKEN)),
                        None,
                    ),
                },
                Refusal::GraphStopRetention { original, failure } => {
                    return Err(AnalyzeRefusal::GraphStopRetention { original, failure });
                }
                Refusal::NativeGraphConstruction {
                    original: _original,
                    stop,
                } => settle(
                    index,
                    kind,
                    engine,
                    EngineReport::Refused(items::native_construction(stop)),
                    output_admission,
                    exec,
                )?,
                Refusal::NativeGraphAllocation {
                    _original: _,
                    record: allocation,
                }
                | Refusal::NativeReplayAllocation(allocation) => {
                    let refusal = document::effect_decision::allocation_refusal(&allocation);
                    settle(
                        index,
                        kind,
                        engine,
                        EngineReport::Refused(refusal),
                        output_admission,
                        exec,
                    )?
                }
                Refusal::NativeProduct(original) => {
                    let refusal = match original {
                        fsl_replay::ProductClosureRefusal::NativeConstruction(stop) => {
                            items::native_construction(stop)
                        }
                        fsl_replay::ProductClosureRefusal::Admission(failure) => match failure
                            .as_ref()
                        {
                            AdmissionFailure::Refused(record)
                            | AdmissionFailure::Incomplete(record) => {
                                document::effect_decision::allocation_refusal(record)
                            }
                            AdmissionFailure::Fault(fault) => Refusal::Failed(fault.catalog_code()),
                            AdmissionFailure::Stopped(stop) => {
                                items::kernel_stop_refusal(stop.clone())
                            }
                            AdmissionFailure::Recorded(record) => {
                                items::kernel_stop_refusal(record)
                            }
                        },
                        _ => Refusal::Failed(items::BROKEN),
                    };
                    settle(
                        index,
                        kind,
                        engine,
                        EngineReport::Refused(refusal),
                        output_admission,
                        exec,
                    )?
                }
                Refusal::NativeStatistical(issue) => match issue.allocation() {
                    Some((requested, location)) => record(
                        terminal_by(|| {
                            TerminalRecord::allocation_failed_with_location(
                                index, backend, requested, location,
                            )
                        }),
                        None,
                    ),
                    None => record(
                        terminal_by(|| TerminalRecord::failed_with(index, backend, items::BROKEN)),
                        None,
                    ),
                },
                Refusal::Failed(code) => record(
                    terminal_by(|| TerminalRecord::failed_with(index, backend, code)),
                    None,
                ),
                Refusal::SpillStorage(cause) => record(
                    terminal_by(|| TerminalRecord::spill_storage_failed(index, backend, cause)),
                    None,
                ),
                Refusal::FailedWithDetail(code, detail) => record(
                    terminal_by(|| {
                        TerminalRecord::failed_with(index, backend, code)
                            .with_diagnostic_detail(*detail)
                    }),
                    None,
                ),
                Refusal::UnsupportedConstruct(mut detail) => {
                    // FSpec FR-272: the provider whose class excludes the construct
                    // stands where the profile would.
                    detail.insert("backend".to_owned(), backend.as_str().into());
                    record(
                        terminal_by(|| {
                            TerminalRecord::hybrid_unsupported_construct(index, backend, *detail)
                        }),
                        None,
                    )
                }
                Refusal::Unsupported(code) => disposed(
                    DispositionKind::Unsupported,
                    DispositionDiagnostic::new(code),
                    backend,
                ),
                Refusal::InvalidRequest(code) => disposed(
                    DispositionKind::InvalidRequest,
                    DispositionDiagnostic::new(code),
                    backend,
                ),
                Refusal::UnsupportedWithDetail(code, mut detail) => {
                    // FSL FR-281 "Engine refusals": the record names the engine that
                    // decided the refusal, as the detail-less `Unsupported` does.
                    // An engine-set `backend` member (FSpec FR-272 names the provider that
                    // excludes the construct) is kept; the record field names the engine.
                    detail
                        .entry("backend".to_owned())
                        .or_insert_with(|| backend.as_str().into());
                    record(
                        terminal_by(|| {
                            TerminalRecord::disposition_unsupported_by(
                                index,
                                Some(backend),
                                code,
                                *detail,
                            )
                        }),
                        None,
                    )
                }
                Refusal::UnavailableEmission(refusal) => record(
                    terminal_by(|| {
                        document::unavailable_graph_terminal(
                            index,
                            &GraphUnavailable::EmitRefused(refusal),
                        )
                    }),
                    None,
                ),
                Refusal::ReplayInputBytes(exceeded) => record(
                    terminal_by(|| {
                        TerminalRecord::disposition_unavailable_graph(
                            index,
                            fsl_foundation::Code::StageLimitExceeded,
                            filament_semantic_value::catalog::CatalogCoded::catalog_code(&exceeded),
                            document::limit_detail(
                                exceeded.to_string(),
                                filament_semantic_value::catalog::CatalogCoded::catalog_fields(
                                    &exceeded,
                                ),
                            ),
                        )
                    }),
                    None,
                ),
                Refusal::NotEmitted => {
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
                Refusal::InvalidOptionValue { option, value } => disposed(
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
                Refusal::NotStatistical => disposed(
                    DispositionKind::InvalidRequest,
                    DispositionDiagnostic::new(CatalogCode::new(
                        "invalid_capability",
                        "not-statistical",
                    )),
                    backend,
                ),
                Refusal::UnboundProtocolCapacities(capacities) => disposed(
                    DispositionKind::RequiresBound,
                    DispositionDiagnostic {
                        code: CatalogCode::new("requires_bound", "requires-bound"),
                        payload: Payload::UnboundProtocolCapacities(capacities),
                    },
                    backend,
                ),
                Refusal::ProtocolRequiresBound(bound) => {
                    let diagnostic = DispositionDiagnostic {
                        code: CatalogCode::new("unsupported_projection", "unbounded-extent"),
                        payload: Payload::Unbounded {
                            kind,
                            candidate: backend.clone(),
                            modes: engine.modes(kind),
                            bound: Some(bound),
                            operation_contract_bound: None,
                        },
                    };
                    disposed(DispositionKind::Unsupported, diagnostic, backend)
                }
                Refusal::OperationContractRequiresBound { .. } => {
                    unreachable!("operation-contract bound dispositions have their own frame")
                }
                Refusal::RequiresBound => {
                    let diagnostic = DispositionDiagnostic {
                        code: CatalogCode::new("unsupported_projection", "unbounded-extent"),
                        payload: Payload::Unbounded {
                            kind,
                            candidate: backend.clone(),
                            modes: engine.modes(kind),
                            bound: None,
                            operation_contract_bound: None,
                        },
                    };
                    disposed(DispositionKind::Unsupported, diagnostic, backend)
                }
                Refusal::RequiresFiniteHyperBound { bound, found } => disposed(
                    DispositionKind::RequiresBound,
                    DispositionDiagnostic {
                        code: CatalogCode::new("requires_bound", "requires-bound"),
                        payload: Payload::FiniteHyperBound { bound, found },
                    },
                    backend,
                ),
            })
        })?,
    };
    settled.contract_refusal = match settled.contract_refusal.take() {
        Some(crate::contract_check::ContractRefusal::Expansion(stop))
            if is_nonportable_contract_stop(&stop) =>
        {
            return Err(AnalyzeRefusal::ContractNativeStop(stop));
        }
        other => other,
    };
    for overlay in overlays.into_iter().rev() {
        match overlay {
            Overlay::Accounting(accounting, explored) => {
                settled.accounting = accounting;
                settled.stopped_exploration = settled.stopped_exploration.or(explored);
            }
            Overlay::RecordingIdentity(identity) => {
                if !matches!(&settled.settlement, AnalysisSettlement::Disposed(_)) {
                    settled.recording_identity = Some(identity);
                }
            }
            Overlay::ConsumingUse(failure, claim) => {
                let error = Box::new(fsl_replay::ReferenceOutputError::UseSource(failure));
                let backend = overlay_backend.clone();
                let refusal = boxed_arm(|| settle_reference_output_error(index, backend, error));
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
            Overlay::SmtCrossCheck(run) => {
                let mut disagreement = false;
                *settled = (*settled).map_terminal(|record| {
                    let record = crate::provider::apply_cross_check(*record, run);
                    disagreement = matches!(
                        record.value(),
                        fsl_replay::TerminalValue::Inconclusive(
                            fsl_replay::InconclusiveCause::CrossCheckDisagreement { .. }
                        )
                    );
                    Box::new(record)
                });
                if disagreement {
                    settled.model_check = None;
                    settled.hyper_check = None;
                    settled.over_reference = None;
                    settled.backend_counterexample = None;
                }
            }
        }
    }
    Ok(*settled)
}

include!("analyze_tests.rs");

#[cfg(test)]
mod operation_contract_bound_detail_tests {
    use super::{Capability, Mode, Payload};
    use fsl_foundation::BackendId;
    use serde_json::json;

    #[test]
    fn integer_field_remedy_remains_separate_on_unbounded_extent() {
        let payload = Payload::Unbounded {
            kind: Capability::OperationContract,
            candidate: BackendId::new("contract-checker"),
            modes: vec![Mode::Bounded],
            bound: None,
            operation_contract_bound: Some(("M::Counter.value".to_owned(), "Int[lo, hi]")),
        };

        let detail = payload.detail();
        assert_eq!(detail.get("kind"), Some(&json!("operation-contract")));
        assert_eq!(
            detail.get("integer_bound"),
            Some(&json!({"name": "M::Counter.value", "suggested_type": "Int[lo, hi]"}))
        );
    }
}

/// FR-418 and FR-235: the terminal value a task-product proof attempt
/// settles. `proved` only when the checker accepted the emitted certificate.
#[cfg(test)]
mod proof_value_tests {
    use super::task_product_item::{ProofVerdict, TaskProof};
    use super::TerminalValue;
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
        ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> Option<TerminalValue> {
        proof
            .into_settlement(outcome, ctx)
            .expect("the declared owner admits this proof fixture")
            .1
    }

    fn proof(verdict: ProofVerdict) -> TaskProof {
        TaskProof::without_certificate(verdict)
    }

    /// The concrete search's outcome: closed (`RegionClosureRequired`), or
    /// stopped before closure.
    fn outcome(closed: bool) -> TaskProductSearchOutcome {
        TaskProductSearchOutcome::Stopped {
            cause: if closed {
                TaskProductSearchStop::RegionClosureRequired
            } else {
                TaskProductSearchStop::UnresolvedChoice
            },
            frontier: Vec::new(),
            expanded: 0,
            transitions: 0,
        }
    }

    fn limit() -> IncompleteCause {
        IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::ZoneMaxCheckWork.stop_record(7, None)),
        }
    }

    #[trace("FR-235-AC-1", "FR-226-AC-16", "FSpec-FR-331-AC-87")]
    #[test]
    fn retained_proof_stops_preserve_one_source_and_the_original_admission_refusal() {
        use super::task_product_item::ProofVerdict;
        use std::sync::Arc;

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
            let route = crate::test_context::TestRoot::new();
            let admitted = route.exec();
            let (retained, value) = original
                .into_settlement(&outcome(!checked), &admitted)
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
                proof_source.as_ref().as_ref(),
                IncompleteCause::Stopped { stop }
                    if stop.setting == Some(ModelCheckLimit::ZoneMaxCheckWork.setting())
                        && stop.bound == Some(7)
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
            let (retained, value) = retained
                .into_settlement(&outcome(!checked), &admitted)
                .expect("the retained source reuses its bounded storage");
            let Some(TerminalValue::IncompleteShared(additional_source)) = value else {
                panic!("reusing a retained proof must preserve its incomplete value");
            };
            assert!(Arc::ptr_eq(&terminal_source, &additional_source));
            assert!(matches!(
                &retained.verdict,
                ProofVerdict::CheckedStoppedShared(source) | ProofVerdict::StoppedShared(source)
                    if Arc::ptr_eq(source, &terminal_source)
            ));
            let original = make();
            let certificate_pointer = original
                .certificate
                .as_ref()
                .unwrap()
                .as_str()
                .unwrap()
                .as_ptr();
            let refused_bounds = fsl_replay_spine::route::test_bounds();
            let refused = fsl_replay_spine::route::route_ctx(
                &refused_bounds,
                filament_eval::StorageLimits {
                    pending_bytes: 0,
                    builder_bytes: 0,
                },
            );
            let (original, stop) = original
                .into_settlement(&outcome(!checked), &refused)
                .expect_err("zero builder storage refuses shared custody");
            assert!(matches!(stop, filament_exact::Stop::Physical(_)));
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
                    IncompleteCause::Stopped { stop },
                )) if checked
                    && stop.setting == Some(ModelCheckLimit::ZoneMaxCheckWork.setting())
                    && stop.bound == Some(7) => {}
                ProofVerdict::Stopped(IncompleteCause::Stopped { stop })
                    if !checked
                        && stop.setting == Some(ModelCheckLimit::ZoneMaxCheckWork.setting())
                        && stop.bound == Some(7) => {}
                other => panic!("admission changed the original native stop: {other:?}"),
            }
        }
        let unused_bounds = fsl_replay_spine::route::test_bounds();
        let unused = fsl_replay_spine::route::route_ctx(
            &unused_bounds,
            filament_eval::StorageLimits {
                pending_bytes: 0,
                builder_bytes: 0,
            },
        );
        let (original, value) = proof(ProofVerdict::Stopped(limit()))
            .into_settlement(&outcome(false), &unused)
            .expect("an unused pass stop needs no duplicate storage");
        assert!(value.is_none());
        assert!(matches!(
            original.verdict,
            ProofVerdict::Stopped(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ZoneMaxCheckWork.setting())
                    && stop.bound == Some(7)
        ));
    }

    /// FR-418: `proved` only for an accepted certificate, whatever the
    /// concrete search did.
    #[trace("FR-235-AC-1")]
    #[test]
    fn an_accepted_certificate_settles_proved() {
        let route = crate::test_context::TestRoot::new();
        let ctx = route.exec();
        for closed in [true, false] {
            assert!(matches!(
                proof_value(
                    proof(ProofVerdict::Checked(ZoneCertificateVerdict::Accepted)),
                    &outcome(closed),
                    &ctx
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
        let route = crate::test_context::TestRoot::new();
        let ctx = route.exec();
        for closed in [true, false] {
            let rejected = ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule: CertificateRule::SuccessorMissing,
                at: CertificateLocus::ZoneNode { node: 3 },
            });
            let value = proof_value(
                proof(ProofVerdict::Checked(rejected)),
                &outcome(closed),
                &ctx,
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
                &ctx,
            )
            .expect("a checker stop settles at either search extent");
            assert!(matches!(
                value.incomplete_cause(),
                Some(IncompleteCause::Stopped { stop })
                    if stop.setting == Some(ModelCheckLimit::ZoneMaxCheckWork.setting())
                        && stop.bound == Some(7)
            ));
        }
    }

    /// The symbolic pass's own stop (a work limit or a cancel) and its fault
    /// settle only once the concrete search has closed; before that the
    /// concrete search's own result stands.
    #[trace("FR-235-AC-1")]
    #[test]
    fn a_pass_stop_or_fault_settles_only_when_the_search_closed() {
        let route = crate::test_context::TestRoot::new();
        let ctx = route.exec();
        let causes: [fn() -> IncompleteCause; 2] =
            [limit, || super::interrupted_cause(CancelCause::Requested)];
        for make in causes {
            let settled = proof_value(proof(ProofVerdict::Stopped(make())), &outcome(true), &ctx)
                .expect("a pass stop settles only after closure");
            match make() {
                IncompleteCause::Stopped { stop }
                    if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled =>
                {
                    assert!(matches!(
                        settled.incomplete_cause(),
                        Some(IncompleteCause::Stopped { stop }) if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
                    ))
                }
                IncompleteCause::Stopped { .. } => assert!(matches!(
                    settled.incomplete_cause(),
                    Some(IncompleteCause::Stopped { stop })
                        if stop.setting == Some(ModelCheckLimit::ZoneMaxCheckWork.setting())
                            && stop.bound == Some(7)
                )),
                other => panic!("unexpected fixture stop: {other:?}"),
            }
            assert!(
                proof_value(proof(ProofVerdict::Stopped(make())), &outcome(false), &ctx).is_none()
            );
        }
        assert!(matches!(
            proof_value(proof(ProofVerdict::Fault), &outcome(true), &ctx),
            Some(TerminalValue::Failed)
        ));
        assert!(proof_value(proof(ProofVerdict::Fault), &outcome(false), &ctx).is_none());
    }

    /// A set no certificate covers leaves the concrete search's result (the
    /// closed gate settles `certificate-unchecked` elsewhere).
    #[trace("FR-235-AC-1")]
    #[test]
    fn an_uncertified_set_leaves_the_concrete_result() {
        let route = crate::test_context::TestRoot::new();
        let ctx = route.exec();
        for closed in [true, false] {
            assert!(
                proof_value(proof(ProofVerdict::Uncertified), &outcome(closed), &ctx).is_none()
            );
        }
    }
}

#[cfg(test)]
mod caller_count_tests {
    use super::{AnalyzeRefusal, EngineBounds, Setting};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-255-AC-49")]
    fn explicit_spill_ceiling_overrides_the_typed_search_option() {
        let mut limits = super::AnalyzeLimits::published(super::DeadlineSupply::Unbounded);
        limits.model_check_search.spill_memory_ceiling_bytes = Some(512);
        assert_eq!(
            limits.effective_model_check_search(),
            limits.model_check_search
        );
        assert!(limits
            .engines
            .set(Setting::ModelCheckSpillMemoryCeilingBytes, 37));
        assert_eq!(
            limits
                .effective_model_check_search()
                .spill_memory_ceiling_bytes,
            Some(37)
        );
    }

    #[test]
    #[trace("FR-255-AC-49")]
    fn model_check_count_admission_keeps_the_exact_setting_and_boundary() {
        let maximum = (1_u64 << 53) - 1;
        for setting in super::MODEL_CHECK_COUNTS {
            let mut bounds = EngineBounds::default();
            for value in [0, 1, maximum, maximum + 1] {
                assert!(bounds.set(setting, value));
                let result = bounds.admit_bounds();
                if value > maximum || (value == 0 && setting != Setting::ModelCheckWitnessSamples) {
                    assert!(
                        matches!(result,
                            Err(AnalyzeRefusal::CallerBound {
                                setting: name,
                                refusal: fsl_replay::BudgetRefusal::OutOfDomain(key),
                            }) if name == setting && key == setting.name()),
                        "{setting}={value}: {result:?}"
                    );
                } else {
                    result.unwrap();
                }
                assert_eq!(bounds.get(setting), Some(value));
            }
        }
        let mut bounds = EngineBounds::default();
        assert!(bounds.set(Setting::ModelCheckWitnessSamples, 0));
        assert!(bounds.set(Setting::IdentityInputBytes, u64::MAX));
        bounds.admit_bounds().unwrap();
        assert_eq!(bounds.get(Setting::IdentityInputBytes), Some(u64::MAX));
    }
}

#[cfg(test)]
mod package_read_stop_tests {
    use super::{AnalyzeRefusal, EngineBounds, Setting};
    use filament_semantic_value::catalog::Category;
    use ix_trace_rs::trace;

    /// A bounded package-read stop stays a stop and is not a package refusal.
    #[trace("FR-096-AC-24")]
    #[test]
    fn package_read_stop_is_reported_as_incomplete() {
        let refusal = AnalyzeRefusal::Document(
            fsl_semantics::model::observation::AdmissionFailure::Stopped(
                filament_exact::Stop::ValueLimit {
                    limit: filament_exact::LimitKind::TextInputBytes,
                    bound: 2,
                    needed: filament_exact::Needed::AtLeast(3),
                },
            ),
        );
        let document = refusal.document();
        assert_eq!(document.category(), Category::Incomplete);
        let diagnostic = &document.diagnostics()[0];
        assert_eq!(diagnostic.code(), "resource_exhausted");
        assert_eq!(diagnostic.cause(), Some("insufficient-next-charge"));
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
mod probabilistic_engine_bounds_tests {
    use super::{EngineBounds, Setting};
    use crate::analyze::document::{
        ExactLimitsSelection, ItemSelection, ProbabilisticLimitField, ProbabilisticLimitsSelection,
        ProbabilisticSelection, ProbabilisticSelectionInput,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FR-255-AC-25")]
    #[test]
    fn typed_probabilistic_limit_presence_still_conflicts_with_caller_bound() {
        let item = ItemSelection {
            probabilistic: Some(json!({"limits": {"max_states": "malformed"}})),
            probabilistic_input: Some(ProbabilisticSelectionInput {
                selection: Err(()),
                stated_limits: vec![ProbabilisticLimitField::MaxStates],
            }),
            ..ItemSelection::default()
        };

        let mut bounds = EngineBounds::default();
        assert!(bounds.set(Setting::ExactProbMaxStates, 100));
        assert_eq!(
            bounds.conflict(&[item]),
            Some((0, Setting::ExactProbMaxStates))
        );
    }

    #[trace("FR-255-AC-25")]
    #[test]
    fn typed_exact_limit_conflicts_even_without_raw_stated_limit_presence() {
        let item = ItemSelection {
            probabilistic_input: Some(ProbabilisticSelectionInput {
                selection: Ok(ProbabilisticSelection {
                    limits: Some(ProbabilisticLimitsSelection {
                        exact: Ok(ExactLimitsSelection {
                            max_states: std::num::NonZeroU64::new(12),
                            max_transitions: None,
                            max_automaton_states: None,
                            max_iterations: None,
                            precision_bits: None,
                            max_precision_bits: None,
                            max_rational_bits: None,
                            max_policy_iterations: None,
                            max_witness_paths: None,
                            max_clocks: None,
                            max_clock_scale: None,
                            max_clock_cap: None,
                        }),
                        statistical: Err(()),
                    }),
                    ..ProbabilisticSelection::default()
                }),
                stated_limits: Vec::new(),
            }),
            ..ItemSelection::default()
        };

        let mut bounds = EngineBounds::default();
        assert!(bounds.set(Setting::ExactProbMaxStates, 100));
        assert_eq!(
            bounds.conflict(&[item]),
            Some((0, Setting::ExactProbMaxStates))
        );
    }
}

#[cfg(test)]
mod terminal_storage_tests;
