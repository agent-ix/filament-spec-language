// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-244's zone certificate and FR-245's check of it in the qualified core
//! (ADR-026 CF-1, CF-3, CF-4, CF-6).
//!
//! EN-6, the zone search in `fsl-engine-zone`, returns a [`ZoneCertificate`]
//! with every proof. [`check_zone_certificate`] verifies it with the core's
//! own zones ([`super::zone`]), reading nothing from the search but the
//! certificate. It re-admits the subject, rebuilds its timed reading and
//! recomputes every successor of every node it reaches from the initial
//! states:
//!
//! 1. the `Malformed` members: the scale (every constant of the model and
//!    the claim exact at it), the LU bounds (each at least the
//!    bound the checker computes from the model), the nodes, the edges, and
//!    the component part (present for a liveness clause only) and
//!    divergence part (for the time-lock-freedom item only), each shaped to
//!    the nodes;
//! 2. the initial coverage: each initial symbolic state is covered by a
//!    named initial node of its discrete state (`InitialMissing`, at the
//!    initial discrete state);
//! 3. the nodes in node order: every symbolic successor has an edge of its
//!    transition identity and guard part to a node of its discrete state
//!    whose zone covers it under the aLU simulation with the certificate's
//!    bounds (`SuccessorMissing`); no node is bad unless it is `locked`, and
//!    from a `locked` node no quiescent node and no cycle that lets time
//!    diverge is reachable (`BadState`);
//! 4. for a liveness clause, the component part (`product`): every edge
//!    goes to an equal or greater component (`BackwardEdge`, at the edge),
//!    and each component's reason holds (`WitnessFails`, at the component);
//! 5. for the time-lock-freedom item, the divergence part (`divergence`):
//!    each node's path leads from it to a divergent target, and its every
//!    valuation diverges (`WitnessFails`, at the node);
//! 6. `admitted`: a path of such edges from an initial node to a quiescent
//!    node, a terminal node under a tick source, or a cycle that lets time
//!    advance (`WitnessFails`, at its last node).
//!    A liveness certificate whose claim leaves no divergent run in its own
//!    product carries the subject's product, read by no claim, past its
//!    instances (the admission instance), and `admitted` walks that; no
//!    component, fairness or non-Zeno reading counts its nodes.
//!
//! The first failure is the rejection. An unreached node has no coverage
//! obligation. Its edges still cannot assert unreproduced clock bindings.
//!
//! Coverage is read under the aLU simulation with the certificate's
//! bounds; for the deadlock-freedom item under the aM bisimulation
//! (`L = U = max(L, U)`), since the simulation does not preserve deadlocks.
//! A successor matches an edge by its transition identity, guard part,
//! horizon piece, post-state and automaton state, never by its transition
//! alone, and every successor is recomputed from the node's zone held to
//! its state's own invariants.
//!
//! Time divergence is checked by sufficient conditions the checker proves
//! itself, never by the search's evidence. The `admitted` path is
//! recomputed in exact zones from the initial state. Its cycle target lets
//! diverge when, under a tick source, it repeatedly takes a tick, and under
//! a dense source, nonempty whole laps recurrently accumulate at least one
//! scaled time unit. The observer resets at these recurrent boundaries;
//! model clocks retain their valuations, including unbounded drift. A
//! strongly connected set of nodes lets no time
//! diverge when every member is urgent, or some clock that no edge inside
//! it resets is bounded above by every member state's own time invariants.
//! A certificate whose divergence needs more than these is rejected, never
//! accepted on trust.
//!
//! Supported items are a TT-1 invariant (`always holds(p)`), a TT-2 window
//! claim, whose automaton the checker rebuilds with fsl-eval's own
//! translation (FR-242), any other infinite-trace or timed clause on
//! FR-240's liveness product, whose negation automaton it rebuilds the same
//! way, and the deadlock-freedom and time-lock-freedom items. A
//! certificate numbers its automaton states in its own order; the checker
//! binds each number to the state it recomputes, one to one.
//!
//! A timed refinement's safety half (FSpec FR-430) is checked in FR-244's
//! refinement form: the part's refinement is compared
//! with the recompiled one first; each node's second component is a
//! position, not an automaton state; `check_initial` and `check_step`,
//! run on the listed positions, replace the claim automaton and its
//! badness (`InitialMismatch`, `StepFails`, `PostDiffers`); the locked
//! region, entered only by a failing step into a `locked` entry node, is
//! read on concrete steps alone; and `admitted` starts at a positioned
//! initial node of the certificate's `initials` (FSpec FR-418).

mod bindings;
mod divergence;
mod identity;
pub mod retention;
pub(crate) use fsl_replay_base::certificate::zone_certificate::vocabulary;
mod wire;
pub(crate) use crate::limits::CertificateCheckLimits;
pub use wire::ZoneCertificateWire;
mod product;
mod state_graph;
pub use task_check::{
    EdgeEffect, QuotientEdge, QuotientIdentity, QuotientInitial, QuotientStop, QuotientVertex,
    TaskProductQuotient, TaskReplayResourceRefusal, TaskReplayResources,
};
mod task_check;

pub use vocabulary::{
    AcceptanceSet, CertEdge, ComponentReason, Components, DivergenceWitness, DivergentTarget,
    FairnessMember, NonZeno, ProductMark, RefinementPart, SilentMove, StateGraphCertificateForm,
    StateGraphPart, StoredCertNode, StoredZone, StoredZoneCertificate, UNDEFINED_POSITION_STATE,
};

use filament_exact::NodeKey;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_checked::model::state_graph::{CheckedStatePredicateView, StateGraphFormView};
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::TimedPropertyForm;
use filament_contract_model::CheckedPackage as IrCheckedPackage;
use filament_exact::{Cancel, Integer, Meter, Rational, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::automaton::{
    position_automaton, AutomatonError, ClockedEdge, Read, Stamp, WindowAtomStop, WindowClaim,
    WindowRefusal,
};
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{
    claim_start, GuardedStep, ModelSimState, ModelSystem, PlaceConstraint, TerminalClass,
    TimedStop, TimedSubjectRefusal, TimedSystem, TimedVacuity,
};
use fsl_eval::temporal::AtomReading;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_package_base::{
    AnalysisEmission, CheckedPackage, EmitRefusal, EmittedPackage, PackageProvision,
};
use fsl_package_read::{
    equality_file::ReadEqualityRows, BarePackage, BareSupply, ReadIdentityRows,
};
use fsl_package_read::{read_import_view, resolve_state_graph_root, AdmittedPackages};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentRef};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;

use super::closure::CertificateRejection;
use super::simulation::{
    evaluation_meter_counter, evaluation_of_undetermined, failed_step_of, position_matches,
};
use super::subject::{own_clause, CheckedSubject};
use super::zone::{LuBounds, Zone, ZoneError};
use super::{CertificateLocus, CertificateMember, CertificateRule};
use crate::refinement::{
    check_initial, check_step, open_systems, CandidateStep, ConcreteStep, RefinementPosition,
    StepVerdict, SubjectRefusal, Taken,
};
use crate::timed::{clock_constraints, follow_carries};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

#[cfg(test)]
mod byte_pin_tests;
#[cfg(test)]
mod divergence_work_tests;
#[cfg(test)]
mod join_supply_tests;
#[cfg(test)]
mod obligation_tests;
#[cfg(test)]
mod owned_operation_tests;
#[cfg(test)]
mod provision_identity_tests;

type CandidateRow = (
    usize,
    Option<GuardedStep>,
    Option<Vec<u8>>,
    Option<CandidateStep>,
);
type GuardCovers = Option<Vec<Vec<PlaceConstraint>>>;

/// What FR-245 compares a refinement part's identity by.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefinementIdentity {
    /// The refinement node's id.
    pub refinement_node: NodeKey,
    /// The emitted package the abstract side is opened over, compared
    /// structurally: the certified refinement's own package on the listed
    /// side, the request's `abstract_package` on the recompiled side.
    pub abstract_package: EmittedPackage,
}

/// The abstract side's byte evidence and source identity for a zone
/// refinement. The identity is accepted only when the admitted package's
/// lock and source map both contain it. It is used only for reader diagnostic
/// loci; certificate identity and verdict logic use the admitted package.
#[derive(Clone)]
pub struct AbstractPackageProvision {
    /// The canonical package bytes supplied by the producer.
    pub package: EmittedPackage,
    /// The source identity used only for reader diagnostic loci.
    pub artifact_identity: RawSourceRef,
    /// The plain identity and equality rows used to join the admitted package
    /// into the checker's model intake.
    pub join_supply: AbstractModelJoinSupply,
}

/// The identity and equality rows admitted beside an abstract package.
///
/// These rows are data for the reader's joins. The zone checker validates
/// them against the admitted package before opening the two models. The
/// bytes cannot authenticate every key-to-record association. Both roles
/// use the checker-owned declarations after the package identities match.
#[derive(Clone)]
pub struct AbstractModelJoinSupply {
    /// The exact identity rows supplied for the abstract package.
    pub identities: ReadIdentityRows,
    /// The exact equality rows supplied for the abstract package.
    pub equality: ReadEqualityRows,
}

/// One certificate node as the checker reads it.
pub type CertNode<Z = Zone> = vocabulary::CertNode<Z>;

/// A zone certificate as the checker reads it, over its own zones.
pub type ZoneCertificate<O, Z = Zone> = vocabulary::ZoneCertificate<O, Z>;

/// The checker's reading of a stored certificate: each node's matrix held as
/// the checker's zone, as given. Nothing is derived; the check refuses a zone
/// that is not its own closure.
///
/// # Errors
///
/// [`ZoneError::MatrixShape`] when a node's matrix is not its dimension
/// squared, which [`StoredZone::new`] never builds.
pub fn read_stored_certificate<O: Clone + ZoneObligation>(
    certificate: &StoredZoneCertificate<O>,
) -> Result<ZoneCertificate<O>, ZoneError> {
    let nodes = certificate
        .nodes
        .iter()
        .map(|node| {
            Ok(CertNode {
                state_key: node.state_key.clone(),
                automaton_state: node.automaton_state,
                zone: Zone::from_stored_bounds(
                    node.zone.dim(),
                    node.zone.bounds().iter().cloned(),
                )?,
                locked: node.locked,
                product: node.product,
            })
        })
        .collect::<Result<Vec<_>, ZoneError>>()?;
    Ok(ZoneCertificate {
        obligation: certificate.obligation.clone(),
        scale: certificate.scale.clone(),
        lu_bounds: certificate.lu_bounds.clone(),
        nodes,
        edges: certificate.edges.clone(),
        initials: certificate.initials.clone(),
        components: certificate.components.clone(),
        non_zeno: certificate.non_zeno,
        divergence: certificate.divergence.clone(),
        admitted: certificate.admitted.clone(),
        state_graph: certificate.state_graph.clone(),
        refinement: certificate.refinement.clone(),
        task_product: certificate.task_product.clone(),
    })
}

/// What the check needs beside the certificate: the subject, re-admitted
/// by the checker itself, the model whose timed reading the proof is over,
/// and the item.
pub struct ZoneCertificateRequest<'a> {
    /// The original native run's state identity ceiling.
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    /// The package, binding and limits from which the checker reads its subject.
    pub subject: CheckedSubject<'a>,
    /// Producer-supplied bytes and dependency closure for the source route.
    /// Package-route subjects return `Ok(None)`. A typed producer refusal is
    /// retained and consulted only by the refinement path that reads this
    /// provision; other certificate items preserve their existing result.
    pub package_provision: Result<Option<PackageProvision>, fsl_package_read::ImportViewRefusal>,
    /// The alias of the model whose time source and timed model the
    /// subject is read under (FR-230).
    pub model: &'a str,
    /// The bound on a state's live clocks the search ran under (FSpec
    /// FR-415, `model_check.max_clocks`).
    pub max_clocks: std::num::NonZeroU64,
    /// The item.
    pub item: CertifiedItem<'a>,
}

/// The item a zone certificate proves, as the checker recompiles it.
#[derive(Clone)]
pub enum CertifiedItem<'a> {
    /// An authored clause whose form and letters the checker reads itself.
    Clause {
        /// The clause's claim occurrence in the checked package.
        claim: OccurrenceKey,
    },
    /// FR-124's derived deadlock-freedom item, read over time (FR-232).
    DeadlockFreedom,
    /// FR-232's derived time-lock-freedom item.
    TimeLockFreedom,
    /// The safety half of a timed refinement (FSpec FR-430), whose concrete
    /// subject is `simulation` and whose concrete model is `model`.
    Refinement {
        /// The checked refinement.
        refinement: fsl_semantics::source::SourceRefinement<'a>,
        /// The emitted abstract package and its source identity, or the
        /// producer's typed emission refusal.
        abstract_package: Result<Box<AbstractPackageProvision>, EmitRefusal>,
        /// The abstract model's initial states.
        abstract_initial: &'a [DocumentRef],
    },
    /// FSpec FR-712's state-graph claim.
    StateGraph {
        /// The checked claim.
        claim: &'a CheckedStateGraphClaim,
        /// The instance's `over` binding.
        over: Option<&'a filament_exact::ObjectReference>,
    },
    /// FSpec FR-418's schedulability claim, decided on the task product.
    Schedulability {
        /// The checked claim.
        claim: &'a filament_checked::model::task::CheckedScheduleClaim,
    },
}

/// An item's identity, as FR-245's identity refusal names it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ItemIdentity {
    /// An authored clause, by its `claim` occurrence.
    Clause(OccurrenceKey),
    /// A clause its package does not list, which has no occurrence.
    UnlistedClause,
    /// The derived deadlock-freedom item.
    DeadlockFreedom,
    /// The derived time-lock-freedom item.
    TimeLockFreedom,
    /// A refinement's record, against the abstract initial states.
    Refinement {
        /// The refinement's requirement occurrence (FR-144).
        occurrence: OccurrenceKey,
        /// The abstract initial states.
        abstract_initial: BTreeSet<DocumentRef>,
    },
    /// A state-graph claim by its checked occurrence.
    StateGraph(OccurrenceKey),
    /// A schedulability claim by its checked occurrence.
    Schedulability(OccurrenceKey),
    /// Any other item.
    Other,
}

mod obligation_identity {
    use super::{ItemIdentity, ItemObligation, ObligationKind, OccurrenceKey};
    use ix_trace_rs::implements;

    /// The supported native obligation encodings, sealed to this module.
    pub trait Read {
        /// The item named by this obligation's stored members.
        fn identity(&self) -> ItemIdentity;
    }

    fn item_identity<S>(obligation: &ItemObligation<S>) -> ItemIdentity {
        match &obligation.kind {
            ObligationKind::Authored(claim) => ItemIdentity::Clause(claim.clone()),
            ObligationKind::StateGraphAuthored(claim) => ItemIdentity::StateGraph(claim.clone()),
            ObligationKind::DeadlockFreedom => ItemIdentity::DeadlockFreedom,
            ObligationKind::TimeLockFreedom => ItemIdentity::TimeLockFreedom,
            ObligationKind::Refinement {
                occurrence,
                abstract_initial,
            } => ItemIdentity::Refinement {
                occurrence: occurrence.clone(),
                abstract_initial: abstract_initial.clone(),
            },
            ObligationKind::ProtocolAuthored { .. }
            | ObligationKind::ProtocolDeadlockFreedom { .. }
            | ObligationKind::RaceFreedom { .. }
            | ObligationKind::ProtocolLoopInvariant { .. }
            | ObligationKind::ProtocolLoopTermination { .. } => ItemIdentity::Other,
        }
    }

    macro_rules! data_obligation {
        ($scope:ty) => {
            impl Read for ItemObligation<$scope> {
                fn identity(&self) -> ItemIdentity {
                    item_identity(self)
                }
            }
        };
    }
    data_obligation!(serde_json::Value);
    data_obligation!(());
    data_obligation!(&str);
    data_obligation!(fsl_replay_base::model_check::subject_identity::SubjectIdentity);

    impl Read for OccurrenceKey {
        #[implements("FR-245-AC-1", "FR-1051-AC-4")]
        fn identity(&self) -> ItemIdentity {
            ItemIdentity::Schedulability(self.clone())
        }
    }
}

/// A supported zone-certificate obligation: the shared request obligation,
/// or a schedulability claim occurrence. Its identity is read by the checker;
/// callers cannot supply an interpretation of the obligation.
///
/// Direct stored reads also require one of the closed data obligations.
///
/// ```compile_fail,E0277
/// use fsl_route::deadlock::ItemObligation;
/// use fsl_replay_certificate_check::certificate::zone_certificate::{read_stored_certificate, StoredZoneCertificate};
/// use ix_trace_rs::trace;
/// struct Scope { callback: fn() }
/// impl Clone for Scope {
///     fn clone(&self) -> Self { (self.callback)(); Self { callback: self.callback } }
/// }
/// impl PartialEq for Scope {
///     fn eq(&self, _: &Self) -> bool { (self.callback)(); true }
/// }
/// impl Eq for Scope {}
/// #[trace("FR-1051-AC-42")]
/// fn read(stored: &StoredZoneCertificate<ItemObligation<Scope>>) {
///     let _ = read_stored_certificate(stored);
/// }
/// ```
///
/// ```compile_fail,E0277
/// use filament_exact::Cancel;
/// use fsl_route::deadlock::ItemObligation;
/// use fsl_replay_certificate_check::certificate::zone_certificate::{check_zone_certificate, ZoneCertificate, ZoneCertificateRequest};
/// use fsl_replay_base::limits::CertificateCheckLimits;
/// use ix_trace_rs::trace;
/// struct Scope { callback: fn() }
/// impl Clone for Scope {
///     fn clone(&self) -> Self { (self.callback)(); Self { callback: self.callback } }
/// }
/// impl PartialEq for Scope {
///     fn eq(&self, _: &Self) -> bool { (self.callback)(); true }
/// }
/// impl Eq for Scope {}
/// #[trace("FR-1051-AC-42")]
/// fn check(request: ZoneCertificateRequest<'_>, item: &ItemObligation<Scope>, certificate: &ZoneCertificate<ItemObligation<Scope>>, cancel: &Cancel) {
///     let _ = check_zone_certificate(request, item, certificate, CertificateCheckLimits::default(), cancel);
/// }
/// ```
///
/// External implementations cannot extend the sealed data vocabulary.
///
/// ```compile_fail,E0277
/// use fsl_replay_certificate_check::certificate::zone_certificate::ZoneObligation;
/// use ix_trace_rs::trace;
/// struct Foreign;
/// impl ZoneObligation for Foreign {}
/// #[trace("FR-1051-AC-42")]
/// fn external_implementation() {}
/// ```
pub trait ZoneObligation: obligation_identity::Read {}

impl ZoneObligation for ItemObligation<serde_json::Value> {}
impl ZoneObligation for ItemObligation<()> {}
impl ZoneObligation for ItemObligation<&str> {}
impl ZoneObligation
    for ItemObligation<fsl_replay_base::model_check::subject_identity::SubjectIdentity>
{
}
impl ZoneObligation for OccurrenceKey {}

/// What [`check_zone_certificate`] returns.
#[derive(Debug)]
pub enum ZoneCertificateVerdict {
    /// Every check passed: the item settles `Proved{ZoneCertified,
    /// Certified}` (FR-235).
    Accepted,
    /// A rule failed: the item settles `inconclusive`,
    /// `CertificateRejected`.
    Rejected(CertificateRejection),
    /// A budget or a cancellation stopped the check (V-7).
    Stopped(IncompleteCause),
}

/// An invariant of the checker's own that a check broke.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckerFault {
    /// A zone operation met a zone of the wrong shape.
    ZoneShape,
    /// The fairness kernels refused the graph the checker built.
    Graph,
    /// A node read as reached has no model state.
    UnreachedNode,
    /// A valid edge has no successor it covers.
    EdgeWithoutSuccessor,
    /// A polled cancellation has no cause.
    CancellationWithoutCause,
    /// The claim automaton broke an invariant of its own.
    Automaton,
    /// `check_initial` or `check_step` returned an internal fault.
    RefinementStep,
    /// The request's subject carries no source checked forms, which the
    /// check reads.
    SourceForms,
}

/// Why [`check_zone_certificate`] checked nothing: the request, not the
/// certificate, is at fault. A refusal is never an acceptance.
#[derive(Debug)]
pub enum ZoneCertificateRefusal<O> {
    /// An original native constructor physically failed before a value or
    /// certificate verdict existed; its allocation metadata is unchanged.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// The certificate proves another item than `item`, or than the
    /// recompiled item: `stale_dependency`/`content-mismatch`, naming both.
    ObligationMismatch {
        /// The certificate's obligation.
        certificate: Box<O>,
        /// The item's.
        item: Box<O>,
    },
    /// The item the certificate names is not the recompiled item:
    /// `stale_dependency`/`content-mismatch`, naming both identities.
    IdentityMismatch {
        /// The identity the certificate's obligation names.
        certificate: Box<ItemIdentity>,
        /// The recompiled item's.
        recompiled: Box<ItemIdentity>,
    },
    /// The refinement part names another refinement than the
    /// recompiled one (FR-245 "Refinement form"):
    /// `stale_dependency`/`content-mismatch`, naming both.
    RefinementMismatch {
        /// The part's.
        certificate: Box<RefinementIdentity>,
        /// The recompiled.
        recompiled: Box<RefinementIdentity>,
    },
    /// A package of the refinement form does not emit.
    Package(Box<EmitRefusal>),
    /// The source package provision could not be built or admitted for this
    /// certificate check.
    Provision(Box<fsl_package_read::ImportViewRefusal>),
    /// The producer's source bytes did not identify the checker's package.
    ProvisionBinding(fsl_replay_base::model_check::identity::PackageProvisionBindingRefusal),
    /// FR-106's admission of the subject failed.
    Admission(Box<AdmissionFailure>),
    /// The model's timed reading does not build (FR-231).
    TimedSubject(Box<TimedSubjectRefusal>),
    /// The claim's task product does not lower: FR-418's plan refusal.
    TaskProductPlan(Box<fsl_eval::simulation::model::TaskProductPlanRefusal>),
    /// Original source-model identity construction refusal, retained by move.
    SourceKey(fsl_eval::simulation::model::ModelKeyError),
    /// The item is not one this checker reads yet (see the module).
    UnsupportedItem,
    /// The clause item has no initial state or no instance (FR-125
    /// "Instancing"), so no certificate proves it.
    Vacuous(TimedVacuity),
    /// The clause's instances are not finite.
    Unbounded,
    /// A reading the check needs has no value: a guard, invariant, urgency,
    /// expansion or atom.
    Undecided,
    /// The checker broke an invariant of its own.
    Fault(CheckerFault),
}

#[implements("FR-1051-AC-4")]
fn bind_refinement_artifact_identity(
    package: &IrCheckedPackage,
    offered: &RawSourceRef,
) -> Result<(), fsl_replay_base::model_check::identity::PackageProvisionBindingRefusal> {
    // The source reference chooses the read's diagnostic locus. The lock and
    // source map only establish that it belongs to this admitted package.
    bind_source_identities(
        offered,
        package.lock().sources.iter().map(|source| {
            RawSourceRef::new(source.authority.as_ref(), source.identity.as_ref()).map_err(|_| ())
        }),
        package.source_map().iter().flat_map(|entry| {
            entry.regions.iter().map(|region| {
                RawSourceRef::new(&*region.source.authority, &*region.source.identity)
                    .map_err(|_| ())
            })
        }),
    )
}

#[implements("FR-1051-AC-4")]
fn bind_source_identities(
    offered: &RawSourceRef,
    package_sources: impl IntoIterator<Item = Result<RawSourceRef, ()>>,
    source_map_identities: impl IntoIterator<Item = Result<RawSourceRef, ()>>,
) -> Result<(), fsl_replay_base::model_check::identity::PackageProvisionBindingRefusal> {
    let contains_identity = |identities: &mut dyn Iterator<Item = Result<RawSourceRef, ()>>| {
        let mut found = false;
        for identity in identities {
            let identity = identity.map_err(|_| {
                fsl_replay_base::model_check::identity::PackageProvisionBindingRefusal::ArtifactIdentity
            })?;
            found |= &identity == offered;
        }
        Ok::<_, fsl_replay_base::model_check::identity::PackageProvisionBindingRefusal>(found)
    };
    let in_lock = contains_identity(&mut package_sources.into_iter())?;
    let in_source_map = contains_identity(&mut source_map_identities.into_iter())?;
    if in_lock && in_source_map {
        Ok(())
    } else {
        Err(fsl_replay_base::model_check::identity::PackageProvisionBindingRefusal::ArtifactIdentity)
    }
}

#[implements("FR-237-AC-16")]
pub(super) fn source_key_code(error: &fsl_eval::simulation::model::ModelKeyError) -> Code {
    use filament_semantic_value::model_transition::TransitionCause;
    use filament_semantic_value::semantic_node::IdentityRefusal;
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_semantics::model::object_environment::ReferenceOriginProjectionError as OriginError;

    match error {
        ModelKeyError::Denied | ModelKeyError::SizeOverflow => Code::ResourceExhausted,
        ModelKeyError::Cancelled(_) => Code::Cancelled,
        ModelKeyError::Unsupported(_) => Code::UnknownRequiredFeature,
        ModelKeyError::Fault(_) => Code::RuntimeInvariant,
        ModelKeyError::Encoding(error) => match error {
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => {
                Code::ResourceExhausted
            }
            fsl_foundation::diagnostic::EncodingRefusal::Limit(_) => Code::StageLimitExceeded,
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => {
                Code::UnknownRequiredFeature
            }
        },
        ModelKeyError::Origins(error) => match error {
            OriginError::Denied | OriginError::Allocation { .. } | OriginError::SizeOverflow => {
                Code::ResourceExhausted
            }
            OriginError::Unavailable { .. } => Code::WrongSnapshot,
            OriginError::InvalidPrefix { .. } => Code::RuntimeInvariant,
        },
        ModelKeyError::Transition(error) => match error.cause() {
            TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver => {
                Code::InvalidRuntimeInput
            }
            TransitionCause::InputBytes { .. } => Code::StageLimitExceeded,
            TransitionCause::Allocation { .. } => Code::ResourceExhausted,
        },
        ModelKeyError::TransitionIdentity(error) => match error {
            IdentityRefusal::NonCanonical => Code::InvalidRuntimeInput,
            IdentityRefusal::InputBytes { .. } => Code::StageLimitExceeded,
            IdentityRefusal::Allocation { .. } => Code::ResourceExhausted,
        },
    }
}

impl<O> ZoneCertificateRefusal<O> {
    /// The refusal's catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::NativeConstruction(stop) => {
                if stop.allocation_requested.is_some() {
                    Code::ResourceExhausted
                } else {
                    Code::RuntimeInvariant
                }
            }
            Self::ObligationMismatch { .. }
            | Self::IdentityMismatch { .. }
            | Self::RefinementMismatch { .. }
            | Self::ProvisionBinding(_) => Code::StaleDependency,
            Self::Package(refusal) => refusal.code(),
            Self::Provision(refusal) => refusal.code(),
            Self::SourceKey(error) => source_key_code(error),
            Self::UnsupportedItem => Code::UnsupportedConstruct,
            Self::Fault(_) => Code::RuntimeInvariant,
            Self::TaskProductPlan(_)
            | Self::Admission(_)
            | Self::TimedSubject(_)
            | Self::Vacuous(_)
            | Self::Unbounded
            | Self::Undecided => Code::InvalidRuntimeInput,
        }
    }
}

impl<O> From<fsl_eval::simulation::ExpansionStop> for ZoneCertificateRefusal<O> {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::NativeConstruction(stop)
    }
}

/// How a check ends early.
enum Halt<O> {
    Verdict(ZoneCertificateVerdict),
    Refusal(ZoneCertificateRefusal<O>),
}

impl<O> From<fsl_eval::simulation::ExpansionStop> for Halt<O> {
    fn from(stop: fsl_eval::simulation::ExpansionStop) -> Self {
        Self::Refusal(stop.into())
    }
}

impl<O> From<ZoneError> for Halt<O> {
    fn from(_: ZoneError) -> Self {
        fault(CheckerFault::ZoneShape)
    }
}

type Step<T, O> = Result<T, Halt<O>>;

/// The verdict of a check whose rebuilt claim automaton reached
/// `max_automaton_states`, `limit`.
fn automaton_stop(limit: u64) -> ZoneCertificateVerdict {
    ZoneCertificateVerdict::Stopped(IncompleteCause::LimitReached {
        limit: ModelCheckLimit::MaxAutomatonStates,
        value: limit,
        required: None,
    })
}

fn fault<O>(fault: CheckerFault) -> Halt<O> {
    Halt::Refusal(ZoneCertificateRefusal::Fault(fault))
}

fn reject<T, O>(rule: CertificateRule, at: CertificateLocus) -> Step<T, O> {
    Err(Halt::Verdict(ZoneCertificateVerdict::Rejected(
        CertificateRejection { rule, at },
    )))
}

fn malformed<T, O>(member: CertificateMember) -> Step<T, O> {
    reject(
        CertificateRule::Malformed,
        CertificateLocus::CertificateMember(member),
    )
}

fn at_node(node: usize) -> CertificateLocus {
    CertificateLocus::ZoneNode {
        node: u64::try_from(node).unwrap_or(u64::MAX),
    }
}

fn undecided<T, O, E>(_: E) -> Step<T, O> {
    Err(Halt::Refusal(ZoneCertificateRefusal::Undecided))
}

#[implements("FR-230-AC-78")]
fn timed_halt<O>(stop: TimedStop, cancel: &Cancel, timed: &TimedSystem<'_, '_>) -> Halt<O> {
    match stop {
        TimedStop::MaxClocks { max_clocks } => Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::LimitReached {
                limit: ModelCheckLimit::MaxClocks,
                value: max_clocks,
                required: None,
            },
        )),
        TimedStop::Expansion(stop) => match cancel.cause() {
            Some(source) => Halt::Verdict(ZoneCertificateVerdict::Stopped(
                IncompleteCause::Cancelled { source },
            )),
            None => match stop.limit {
                Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(counter)) => {
                    Halt::Verdict(ZoneCertificateVerdict::Stopped(
                        IncompleteCause::LimitReached {
                            limit: ModelCheckLimit::EvaluationMeter { counter },
                            value: crate::meter_bound(&timed.system().meter_limits(), counter),
                            required: None,
                        },
                    ))
                }
                _ => stop.into(),
            },
        },
        _ => Halt::Refusal(ZoneCertificateRefusal::Undecided),
    }
}

fn malformed_verdict(member: CertificateMember) -> ZoneCertificateVerdict {
    ZoneCertificateVerdict::Rejected(CertificateRejection {
        rule: CertificateRule::Malformed,
        at: CertificateLocus::CertificateMember(member),
    })
}

fn at_edge(edge: usize) -> CertificateLocus {
    CertificateLocus::ZoneEdge {
        edge: u64::try_from(edge).unwrap_or(u64::MAX),
        verdict: None,
    }
}

/// Why a refinement's subjects do not open, as the check's refusal.
fn subject_refusal<O>(refusal: SubjectRefusal) -> ZoneCertificateRefusal<O> {
    match refusal {
        SubjectRefusal::Admission(failure) => ZoneCertificateRefusal::Admission(failure),
        SubjectRefusal::NoUniverse
        | SubjectRefusal::Stopped(_)
        | SubjectRefusal::InitialStateLimit(_) => ZoneCertificateRefusal::Unbounded,
        SubjectRefusal::NoModels
        | SubjectRefusal::ProtocolSubject
        | SubjectRefusal::ProtocolAbstractSide
        | SubjectRefusal::InitialEncoding
        | SubjectRefusal::InitialConstruction(_) => ZoneCertificateRefusal::UnsupportedItem,
    }
}

/// A refinement form's check (FR-245 "Refinement form"): `check_step` in
/// place of the claim automaton, over the positions the part lists.
struct Refined<'c, 'a> {
    refinement: fsl_semantics::source::SourceRefinement<'c>,
    abstract_system: &'c ModelSystem<'a>,
    part: &'c RefinementPart,
}

/// FR-245: check `certificate` for `request`'s item, whose obligation is
/// `item`; the checker reads the item's identity from its obligation under `limits`,
/// polling `cancel` throughout.
///
/// # Errors
///
/// [`ZoneCertificateRefusal`] when the certificate names another item than
/// `item` or the recompiled one, the subject does not admit, its timed
/// reading does not build, the item is not supported, or a reading has no
/// value.
#[implements("FR-245-AC-1")]
#[implements("FR-1051-AC-4")]
pub fn check_zone_certificate<O: Clone + Eq + ZoneObligation>(
    request: ZoneCertificateRequest<'_>,
    item: &O,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    cancel: &Cancel,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<O>> {
    check_zone_certificate_accounted(request, item, certificate, limits, cancel)
        .map(|(verdict, _)| verdict)
}

/// Check the same certificate and retain the actual task quotient after acceptance.
/// Other profiles and unfinished or rejected checks return no task snapshot.
/// The graph is moved from the funded check, without recomputation or copying.
///
/// # Errors
/// Preserves the ordinary check entry's original-input and reconstruction refusals.
#[implements("FR-245-AC-1", "FR-249-AC-1")]
pub fn check_zone_certificate_accounted<O: Clone + Eq + ZoneObligation>(
    mut request: ZoneCertificateRequest<'_>,
    item: &O,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    cancel: &Cancel,
) -> Result<(ZoneCertificateVerdict, Option<TaskProductQuotient>), ZoneCertificateRefusal<O>> {
    let mut quotient = None;
    let verdict = check_zone_certificate_with_time_source(
        &mut request,
        item,
        certificate,
        limits,
        cancel,
        (false, &mut None, &mut quotient),
    )?;
    if !matches!(verdict, ZoneCertificateVerdict::Accepted) {
        quotient = None;
    }
    Ok((verdict, quotient))
}

/// The identity of state-graph claim `claim` over a package subject.
///
/// No declaration span is compared: only the package route reaches this, the
/// provider claim record holds no span and there is no checked source graph
/// to ask, and the admitted package's span is the one `own` is rebuilt from.
fn package_state_graph_identity(
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    claim: &CheckedStateGraphClaim,
) -> ItemIdentity {
    let Some(occurrence) = claim.occurrence() else {
        return ItemIdentity::Other;
    };
    let Some(admitted) = input.admitted_package() else {
        return ItemIdentity::Other;
    };
    let Ok(Ok(root)) = resolve_state_graph_root(admitted, occurrence) else {
        return ItemIdentity::Other;
    };
    let Some(form) = input.evaluator.package_state_graph_form(root.occurrence()) else {
        return ItemIdentity::Other;
    };
    let Ok((own, _)) = fsl_semantics::source::package_state_graph_claim(
        form,
        input.types,
        filament_semantic_value::checking::CheckingLimits::default().nodes(),
    ) else {
        return ItemIdentity::Other;
    };
    let same_predicate =
        |left: &filament_checked::model::state_graph::CheckedStatePredicate,
         right: &filament_checked::model::state_graph::CheckedStatePredicate| {
            match (left.view(), right.view()) {
                (
                    CheckedStatePredicateView::ConstantTrue,
                    CheckedStatePredicateView::ConstantTrue,
                ) => true,
                (
                    CheckedStatePredicateView::Package(left),
                    CheckedStatePredicateView::Package(right),
                ) => left == right,
                _ => false,
            }
        };
    let (own_from, own_target) = fsl_semantics::source::node_predicates(own.form());
    let (from, target) = fsl_semantics::source::node_predicates(claim.form());
    let same_from = match (own_from, from) {
        (None, None) => true,
        (Some(left), Some(right)) => same_predicate(left, right),
        _ => false,
    };
    if own.name() != claim.name()
        || own.over() != claim.over()
        || std::mem::discriminant(&own.form().view())
            != std::mem::discriminant(&claim.form().view())
        || !same_from
        || !same_predicate(own_target, target)
    {
        return ItemIdentity::Other;
    }
    ItemIdentity::StateGraph(root.occurrence().clone())
}

/// FR-245: check a refinement certificate whose concrete subject admits
/// arbitrary free delays and has no concrete clock placements (FR-900-AC-5).
#[implements("FR-900-AC-5")]
#[implements("FR-1051-AC-4")]
pub fn check_free_delay_zone_certificate<O: Clone + Eq + ZoneObligation>(
    mut request: ZoneCertificateRequest<'_>,
    item: &O,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    cancel: &Cancel,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<O>> {
    check_zone_certificate_with_time_source(
        &mut request,
        item,
        certificate,
        limits,
        cancel,
        (true, &mut None, &mut None),
    )
}

/// A state-graph decision reached after all structural, initial and
/// successor-coverage checks have completed successfully.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateGraphCertificateDecision {
    /// The claim's form holds of the timed states.
    Holds,
    /// The claim's form is false of the timed states.
    Violated,
}

/// [`check_zone_certificate`] for a state-graph item, returning the form's
/// decision beside the verdict. A rejection's rule does not give the decision,
/// since the graph-coverage checks share those rules: an invalid or unfinished
/// certificate has no decision.
#[implements("FSpec-FR-712-AC-1", "FSpec-FR-712-AC-2", "FSpec-FR-712-AC-3")]
#[implements("FR-1051-AC-4")]
#[implements("FR-289-AC-3")]
pub fn check_state_graph_certificate<'a, O: Clone + Eq + ZoneObligation>(
    mut request: ZoneCertificateRequest<'a>,
    item: &O,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    cancel: &Cancel,
) -> Result<CheckedStateGraphCertificate<'a>, ZoneCertificateRefusal<O>> {
    let mut decision = None;
    let verdict = check_zone_certificate_with_time_source(
        &mut request,
        item,
        certificate,
        limits,
        cancel,
        (false, &mut decision, &mut None),
    )?;
    Ok(CheckedStateGraphCertificate {
        request,
        verdict,
        decision,
    })
}

/// The original state-graph request and the independent check it completed.
/// Its observations do not permit constructing or relabelling a completion.
///
/// ```compile_fail,E0451
/// use fsl_replay_certificate_check::certificate::zone_certificate::{
///     CheckedStateGraphCertificate, ZoneCertificateRequest, ZoneCertificateVerdict,
///     StateGraphCertificateDecision,
/// };
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied(request: ZoneCertificateRequest<'_>) -> CheckedStateGraphCertificate<'_> {
///     CheckedStateGraphCertificate {
///         request,
///         verdict: ZoneCertificateVerdict::Accepted,
///         decision: Some(StateGraphCertificateDecision::Holds),
///     }
/// }
/// ```
#[implements("FR-289-AC-3")]
pub struct CheckedStateGraphCertificate<'a> {
    request: ZoneCertificateRequest<'a>,
    verdict: ZoneCertificateVerdict,
    decision: Option<StateGraphCertificateDecision>,
}

impl std::fmt::Debug for CheckedStateGraphCertificate<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckedStateGraphCertificate")
            .field("verdict", &self.verdict)
            .field("decision", &self.decision)
            .finish_non_exhaustive()
    }
}

impl<'a> CheckedStateGraphCertificate<'a> {
    /// The original checked subject, claim and instance retained by the check.
    #[implements("FR-289-AC-3")]
    pub fn request(&self) -> &ZoneCertificateRequest<'a> {
        &self.request
    }

    /// The unchanged native check verdict.
    #[implements("FR-289-AC-3")]
    pub fn verdict(&self) -> &ZoneCertificateVerdict {
        &self.verdict
    }

    /// The form decision, only when the native checker established one.
    #[implements("FR-289-AC-3")]
    pub fn decision(&self) -> Option<StateGraphCertificateDecision> {
        self.decision
    }

    /// Consume the completion as observations, giving up its native custody.
    #[implements("FR-289-AC-3")]
    pub fn into_observations(
        self,
    ) -> (
        ZoneCertificateVerdict,
        Option<StateGraphCertificateDecision>,
    ) {
        (self.verdict, self.decision)
    }
}

/// `item` with each record it borrows replaced by `package`'s own record of
/// the same occurrence, or `None` when the package holds no such record.
fn own_item<'a>(package: &'a CheckedPackage, item: CertifiedItem<'a>) -> Option<CertifiedItem<'a>> {
    Some(match item {
        CertifiedItem::Refinement {
            refinement,
            abstract_package,
            abstract_initial,
        } => {
            let graph = package.checker_record();
            let occurrence = refinement.facts().requirement_occurrence()?;
            let refinement = graph
                .checked()
                .refinements()
                .iter()
                .zip(graph.refinement_facts())
                .find(|(_, own)| own.requirement_occurrence() == Some(occurrence))
                .map(|(own, facts)| fsl_semantics::source::SourceRefinement::new(own, facts))?;
            CertifiedItem::Refinement {
                refinement,
                abstract_package,
                abstract_initial,
            }
        }
        CertifiedItem::StateGraph { claim, over } => {
            let claim = package
                .checked()
                .state_graph_claims()
                .iter()
                .find(|own| own.name() == claim.name())
                .filter(|own| own.occurrence() == claim.occurrence())?;
            CertifiedItem::StateGraph { claim, over }
        }
        CertifiedItem::Schedulability { claim } => {
            let claim = package.checked().task_sets().claims().iter().find(|own| {
                own.name() == claim.name()
                    && fsl_semantics::source::schedule_claim_occurrence(own)
                        == fsl_semantics::source::schedule_claim_occurrence(claim)
            })?;
            CertifiedItem::Schedulability { claim }
        }
        item => item,
    })
}

/// A refinement's abstract candidate blocks have static clock coordinates.
#[implements("FR-230-AC-78")]
fn auxiliary_source<'c, 'a, O>(
    refined: Option<&Refined<'c, 'a>>,
    timed: &TimedSystem<'_, '_>,
) -> Result<Option<TimedSystem<'c, 'a>>, ZoneCertificateRefusal<O>> {
    let Some(refined) = refined else {
        return Ok(None);
    };
    let auxiliary = crate::refinement::read::abstract_timed_model(
        &refined.refinement,
        refined.abstract_system.input(),
    )
    .map(|model| {
        TimedSystem::in_package(
            refined.abstract_system,
            model.model(),
            model.model_node().package(),
        )
        .map_err(|refusal| ZoneCertificateRefusal::TimedSubject(Box::new(refusal)))
    })
    .transpose()?;
    if timed.has_nested_banks()
        || auxiliary
            .as_ref()
            .is_some_and(TimedSystem::has_nested_banks)
    {
        return Err(ZoneCertificateRefusal::UnsupportedItem);
    }
    Ok(auxiliary)
}

#[implements("FR-1051-AC-43")]
fn certificate_timed_subject<'s, 'a>(
    system: &'s ModelSystem<'a>,
    request: &ZoneCertificateRequest<'a>,
    free_delay: bool,
) -> Result<TimedSystem<'s, 'a>, TimedSubjectRefusal> {
    if free_delay {
        return TimedSystem::free_delay(system, request.max_clocks);
    }
    if matches!(request.item, CertifiedItem::TimeLockFreedom) {
        let read = fsl_eval::simulation::model::selected_model_identities(
            system.input().model_selections,
            &request.subject.binding.universes,
        );
        if let [model] = read.as_slice() {
            return TimedSystem::in_package_with_max_clocks(
                system,
                request.model,
                &model.identity,
                request.max_clocks,
            );
        }
    }
    TimedSystem::with_max_clocks(system, request.model, request.max_clocks)
}

#[implements("FR-125-AC-7")]
#[implements("FR-245-AC-1", "FR-1051-AC-4")]
#[implements("FR-245-AC-16")]
#[implements("FR-245-AC-18", "FR-125-AC-13", "FR-125-AC-23")]
#[implements("FR-245-AC-19")]
#[implements("FR-230-AC-78")]
fn check_zone_certificate_with_time_source<O: Clone + Eq + ZoneObligation>(
    request: &mut ZoneCertificateRequest<'_>,
    item: &O,
    certificate: &ZoneCertificate<O>,
    limits: CertificateCheckLimits,
    cancel: &Cancel,
    (free_delay, decision, task_quotient): (
        bool,
        &mut Option<StateGraphCertificateDecision>,
        &mut Option<TaskProductQuotient>,
    ),
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<O>> {
    let simulation = crate::certificate::subject::subject_simulation(&request.subject);
    if certificate.task_product.is_some()
        && !matches!(request.item, CertifiedItem::Schedulability { .. })
    {
        // Only a schedulability item carries FR-418's task-product member.
        return Ok(malformed_verdict(CertificateMember::TaskProduct));
    }
    let mismatch = || ZoneCertificateRefusal::ObligationMismatch {
        certificate: Box::new(certificate.obligation.clone()),
        item: Box::new(item.clone()),
    };
    if certificate.obligation != *item {
        return Err(mismatch());
    }
    let absent = || ZoneCertificateRefusal::IdentityMismatch {
        certificate: Box::new(obligation_identity::Read::identity(&certificate.obligation)),
        recompiled: Box::new(ItemIdentity::Other),
    };
    let item = match request.subject.package {
        super::subject::SubjectPackage::Source { package, .. } => {
            own_item(package, request.item.clone()).ok_or_else(absent)?
        }
        super::subject::SubjectPackage::Package(_) => request.item.clone(),
    };
    request.item = item;
    let own_clause = match &request.item {
        CertifiedItem::Clause { claim } => own_clause(&request.subject.package, claim).ok(),
        _ => None,
    };
    let source = simulation.source_package();
    // The recompiled item's identity (FR-245): a clause's `claim`
    // occurrence in the package, or the derived item's kind.
    let named = obligation_identity::Read::identity(&certificate.obligation);
    let recompiled = identity::recompiled_item_identity(
        &request.item,
        own_clause.is_some(),
        source,
        &simulation.input,
    )
    .map_err(ZoneCertificateRefusal::Fault)?;
    if named != recompiled || recompiled == ItemIdentity::Other {
        return Err(ZoneCertificateRefusal::IdentityMismatch {
            certificate: Box::new(named),
            recompiled: Box::new(recompiled),
        });
    }
    // FR-245 "Refinement form": both packages recompiled, the part's
    // identity compared before any system is opened.
    let opened;
    let system;
    let (concrete, refined) = match request.item.clone() {
        CertifiedItem::Refinement {
            refinement,
            abstract_package,
            abstract_initial,
        } => {
            let source = source.ok_or(ZoneCertificateRefusal::Fault(CheckerFault::SourceForms))?;
            let Some(part) = &certificate.refinement else {
                return Ok(malformed_verdict(CertificateMember::Refinement));
            };
            // The refinement node is the recompiled record's occurrence's,
            // which the identity check above found.
            let ItemIdentity::Refinement { occurrence, .. } = &recompiled else {
                return Err(ZoneCertificateRefusal::IdentityMismatch {
                    certificate: Box::new(named),
                    recompiled: Box::new(recompiled),
                });
            };
            let source_provision = match request.package_provision.as_ref() {
                Ok(Some(provision)) => provision,
                Ok(None) => return Err(ZoneCertificateRefusal::UnsupportedItem),
                Err(_) => return Err(ZoneCertificateRefusal::UnsupportedItem),
            };
            let source_emission = match &source_provision.emission {
                AnalysisEmission::Complete(emission) => emission,
                AnalysisEmission::GraphOnly { refusal, .. }
                | AnalysisEmission::Refused(refusal) => {
                    return Err(ZoneCertificateRefusal::Package(Box::new(refusal.clone())))
                }
            };
            let source_bytes = source_emission.package();
            let source_artifact =
                crate::certificate::package_binding::bind_package_provision(source, source_bytes)
                    .map_err(ZoneCertificateRefusal::ProvisionBinding)?;
            let source_name = LibraryName::new(source_bytes.name())
                .map_err(|_| ZoneCertificateRefusal::UnsupportedItem)?;
            let mut source_admitted = AdmittedPackages::default();
            read_import_view(
                source_bytes,
                source_artifact,
                source_name,
                simulation.packages,
                &mut source_admitted,
                simulation.limits.emit.read_limits(),
                &source_provision.closure,
            )
            .map_err(|refusal| ZoneCertificateRefusal::Provision(Box::new(refusal)))?;
            let abstract_provision = match abstract_package {
                Ok(provision) => provision,
                Err(refusal) => return Err(ZoneCertificateRefusal::Package(Box::new(refusal))),
            };
            let listed = RefinementIdentity {
                refinement_node: part.refinement_node.clone(),
                abstract_package: source_bytes.clone(),
            };
            let recompiled = RefinementIdentity {
                refinement_node: occurrence.node().clone(),
                abstract_package: abstract_provision.package.clone(),
            };
            if listed != recompiled {
                return Err(ZoneCertificateRefusal::RefinementMismatch {
                    certificate: Box::new(listed),
                    recompiled: Box::new(recompiled),
                });
            }
            let abstract_name = LibraryName::new(abstract_provision.package.name())
                .map_err(|_| ZoneCertificateRefusal::UnsupportedItem)?;
            let mut abstract_admitted = AdmittedPackages::default();
            read_import_view(
                &abstract_provision.package,
                abstract_provision.artifact_identity.clone(),
                abstract_name.clone(),
                simulation.packages,
                &mut abstract_admitted,
                simulation.limits.emit.read_limits(),
                &source_provision.closure,
            )
            .map_err(|refusal| ZoneCertificateRefusal::Provision(Box::new(refusal)))?;
            let abstract_checked = abstract_admitted
                .package(&abstract_name)
                .ok_or(ZoneCertificateRefusal::UnsupportedItem)?;
            bind_refinement_artifact_identity(
                abstract_checked,
                &abstract_provision.artifact_identity,
            )
            .map_err(ZoneCertificateRefusal::ProvisionBinding)?;
            let mut join_budget = simulation.limits.emit.read_limits().native_join_budget();
            bare_from_abstract_model_join_supply(
                abstract_checked,
                &abstract_provision.join_supply,
                &mut join_budget,
            )?;
            // The identities above establish that both roles name this same
            // package. Reuse the checker-owned source declarations for both.
            // A byte projection can omit the untimed side of a mixed model.
            let mut systems =
                open_systems(&refinement, &simulation, source, abstract_initial.to_vec())
                    .map_err(subject_refusal)?;
            systems.concrete = systems.concrete.with_identity_limits(request.identity);
            systems.abstract_system = systems
                .abstract_system
                .with_identity_limits(request.identity);
            systems.concrete.cancel_plan_with(cancel);
            systems.abstract_system.cancel_plan_with(cancel);
            opened = systems;
            (
                &opened.concrete,
                Some(Refined {
                    refinement,
                    abstract_system: &opened.abstract_system,
                    part,
                }),
            )
        }
        _ => {
            system = ModelSystem::new_with_cancel(simulation, cancel)
                .map_err(|failure| ZoneCertificateRefusal::Admission(Box::new(failure)))?
                .with_identity_limits(request.identity);
            system.cancel_plan_with(cancel);
            (&system, None)
        }
    };
    if free_delay && refined.is_none() {
        return Err(ZoneCertificateRefusal::UnsupportedItem);
    }
    let timed = certificate_timed_subject(concrete, &request, free_delay)
        .map_err(|refusal| ZoneCertificateRefusal::TimedSubject(Box::new(refusal)))?;
    // The independently admitted checker owns one work allowance for
    // every shape cursor and mask, including the vacuity probe.
    let shapes = filament_exact::WorkScope::new(concrete.meter_limits());
    let probe = || {
        timed
            .visit_initials(
                &mut shapes.meter().with_cancel(cancel.clone()),
                cancel,
                |_| Err(()),
            )
            .map(|result| usize::from(result.is_err()))
            .map_err(|stop| timed_halt(stop, cancel, &timed))
    };
    if let CertifiedItem::StateGraph { claim, .. } = &request.item {
        let initial_count = match probe() {
            Ok(count) => count,
            Err(Halt::Verdict(verdict)) => return Ok(verdict),
            Err(Halt::Refusal(refusal)) => return Err(refusal),
        };
        if let Some(parameter) = claim.over() {
            let instances =
                concrete.claim_instances(&ValueType::Reference(parameter.object().clone()));
            claim_start(initial_count, instances)
                .map_err(|refusal| {
                    ZoneCertificateRefusal::TimedSubject(Box::new(
                        TimedSubjectRefusal::NotSimulated(refusal),
                    ))
                })?
                .map_err(ZoneCertificateRefusal::Vacuous)?;
        } else if initial_count == 0 {
            return Err(ZoneCertificateRefusal::Vacuous(
                TimedVacuity::NoInitialState,
            ));
        }
    }
    let mut release_ops = None;
    if let CertifiedItem::Schedulability { claim } = request.item.clone() {
        match task_check::route(&timed, claim, certificate, limits, cancel)? {
            task_check::Route::FiniteProduct => {
                return task_check::schedulability(
                    timed,
                    claim,
                    certificate,
                    limits,
                    cancel,
                    task_quotient,
                );
            }
            task_check::Route::Verdict(verdict) => return Ok(verdict),
            task_check::Route::NoRelease(operations) => release_ops = Some(operations),
        }
    }
    let auxiliary_timed = auxiliary_source(refined.as_ref(), &timed)?;
    let letters = own_clause
        .as_ref()
        .map(|clause| clause.letters(concrete, concrete.identity_limits()))
        .transpose()
        .map_err(|_| ZoneCertificateRefusal::Undecided)?;
    let mut live = None;
    let (claim, window) = match request.item.clone() {
        CertifiedItem::Clause { .. } => {
            let clause = own_clause
                .as_ref()
                .ok_or(ZoneCertificateRefusal::UnsupportedItem)?
                .clause();
            let letters = letters
                .as_ref()
                .ok_or(ZoneCertificateRefusal::UnsupportedItem)?
                as &dyn ModelLetters;
            let evaluator_clause = clause;
            if !matches!(
                clause.profile(),
                TemporalProfile::InfiniteTrace | TemporalProfile::Timed
            ) {
                return Err(ZoneCertificateRefusal::UnsupportedItem);
            }
            let over = concrete.claim_instances(&clause.over().1);
            let initial_count = match probe() {
                Ok(count) => count,
                Err(Halt::Verdict(verdict)) => return Ok(verdict),
                Err(Halt::Refusal(refusal)) => return Err(refusal),
            };
            let instances = claim_start(initial_count, over)
                .map_err(|_| ZoneCertificateRefusal::Unbounded)?
                .map_err(ZoneCertificateRefusal::Vacuous)?
                .as_slice()
                .to_vec();
            // A clause declaring a fairness is read on the liveness
            // product, which alone reads one (FR-240).
            let fair = !clause.fairness().is_empty();
            let atom = super::automaton::shape::invariant_atom(evaluator_clause).filter(|_| !fair);
            // A TT-2 window nesting no interval operator under another has
            // FR-242's horizon automaton; any other clause is read on the
            // liveness product.
            let flat = if atom.is_none()
                && !fair
                && matches!(
                    clause.timed_form(),
                    Some(TimedPropertyForm::BoundedWindow { .. })
                ) {
                match WindowClaim::new(
                    evaluator_clause.formula(),
                    instances.len(),
                    timed.tick_period().cloned(),
                    limits.max_automaton_states,
                ) {
                    Ok(claim) => Some(claim),
                    Err(WindowRefusal::NestedWindow) => None,
                    Err(_) => return Err(ZoneCertificateRefusal::UnsupportedItem),
                }
            } else {
                None
            };
            let window = if atom.is_some() {
                None
            } else if let Some(claim) = flat {
                let pieces = match timed.tick_period() {
                    None => claim.pieces(timed.places().len()),
                    Some(_) => vec![(Vec::new(), Rational::from_integer(Integer::zero()))],
                };
                Some(Window {
                    claim: RefCell::new(claim),
                    pieces,
                })
            } else {
                // FR-240: any other clause, on the liveness product.
                let mut automaton = match position_automaton(
                    evaluator_clause,
                    limits.max_automaton_states,
                    Meter::new(crate::spine::default_accounting(u64::MAX))
                        .with_cancel(cancel.clone()),
                ) {
                    Ok(automaton) => automaton,
                    Err(AutomatonError::StateLimit { limit }) => return Ok(automaton_stop(limit)),
                    Err(AutomatonError::Cancelled(source)) => {
                        return Ok(ZoneCertificateVerdict::Stopped(
                            IncompleteCause::Cancelled { source },
                        ))
                    }
                    Err(
                        AutomatonError::ProfileNotTranslated { .. }
                        | AutomatonError::RepeatedPunctualInterval
                        | AutomatonError::ClockLimit { .. },
                    ) => return Err(ZoneCertificateRefusal::UnsupportedItem),
                    Err(_) => return Err(ZoneCertificateRefusal::Fault(CheckerFault::Automaton)),
                };
                let start = match automaton.initial() {
                    Ok(start) => start,
                    Err(AutomatonError::StateLimit { limit }) => return Ok(automaton_stop(limit)),
                    Err(AutomatonError::Cancelled(source)) => {
                        return Ok(ZoneCertificateVerdict::Stopped(
                            IncompleteCause::Cancelled { source },
                        ))
                    }
                    Err(_) => return Err(ZoneCertificateRefusal::Fault(CheckerFault::Automaton)),
                };
                let mut operations = Vec::new();
                for constraint in clause.fairness() {
                    let operation = constraint.operation();
                    let text = concrete
                        .operation_text(operation.declaring_type(), operation.name())
                        .ok_or(ZoneCertificateRefusal::Undecided)?;
                    operations.push(text.to_owned());
                }
                live = Some(product::LiveClaim::new(
                    automaton,
                    start,
                    letters,
                    instances.clone(),
                    clause,
                    operations,
                ));
                None
            };
            (
                Some(Claim {
                    atom: atom.map(|atom| FormulaNodeId::from_arena_index(atom.index())),
                    letters,
                    instances,
                }),
                window,
            )
        }
        CertifiedItem::DeadlockFreedom
        | CertifiedItem::TimeLockFreedom
        | CertifiedItem::Refinement { .. }
        | CertifiedItem::StateGraph { .. }
        | CertifiedItem::Schedulability { .. } => (None, None),
    };
    let time_lock = matches!(request.item, CertifiedItem::TimeLockFreedom);
    let count = certificate.nodes.len();
    let mut checker = Checker {
        shapes,
        timed: &timed,
        auxiliary_timed: auxiliary_timed.as_ref(),
        claim,
        window,
        live,
        time_lock,
        release_ops,
        state_graph: match request.item {
            CertifiedItem::StateGraph { claim, over } => Some(StateGraphClaim { claim, over }),
            _ => None,
        },
        refined,
        certificate,
        cancel,
        cover: certificate.lu_bounds.clone(),
        leaving: vec![Vec::new(); count],
        states: vec![None; count],
        successors: (0..count).map(|_| None).collect(),
        covers: vec![None; certificate.edges.len()],
        bound: BTreeMap::new(),
        binds: BTreeMap::new(),
        known: Vec::new(),
        refinement_failures: BTreeMap::new(),
        read: Cell::new(0),
        max_edges: limits.max_certificate_edges,
        work: LivenessWork {
            used: Cell::new(0),
            limit: limits.max_check_work,
        },
        max_automaton_states: limits.max_automaton_states,
    };
    match checker.verify(limits, decision) {
        Ok(()) => Ok(ZoneCertificateVerdict::Accepted),
        Err(Halt::Verdict(verdict)) => Ok(verdict),
        Err(Halt::Refusal(refusal)) => Err(refusal),
    }
}

#[implements("FR-245-AC-16")]
fn bare_from_abstract_model_join_supply<'p, O>(
    package: &'p filament_contract_model::CheckedPackage,
    supply: &'p AbstractModelJoinSupply,
    join_budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<BarePackage<'p>, ZoneCertificateRefusal<O>> {
    let bare = BarePackage::new(package)
        .with_supply(
            BareSupply {
                identities: &supply.identities,
                equality: Some(&supply.equality),
            },
            join_budget,
        )
        .map_err(|_| ZoneCertificateRefusal::UnsupportedItem)?;
    if !bare.has_refinement_supply(join_budget) {
        return Err(ZoneCertificateRefusal::UnsupportedItem);
    }
    Ok(bare)
}

/// A clause: its TT-1 atom, or `None` for a TT-2 clause its automaton
/// reads; each atom read through `letters` for each instance.
struct Claim<'a> {
    atom: Option<FormulaNodeId>,
    letters: &'a dyn ModelLetters,
    instances: Vec<ModelInstance>,
}

/// A TT-2 clause's automaton, fsl-eval's own (FR-242), and the pieces of
/// the horizon axis its positions are read on.
struct Window {
    claim: RefCell<WindowClaim>,
    pieces: Vec<(Vec<PlaceConstraint>, Rational)>,
}

/// One recomputed symbolic successor of a node.
struct Successor {
    /// The step; `None` for an idle-tail stutter position.
    step: Option<GuardedStep>,
    part: Option<usize>,
    /// The horizon piece a dense TT-2 position lies in.
    horizon: Option<Vec<PlaceConstraint>>,
    /// Whether the successor frees the horizon clock: past the point where
    /// the claim is decided.
    frees: bool,
    state_key: fsl_eval::simulation::StateKey,
    /// The checker's automaton state.
    q: usize,
    zone: Zone,
    /// A liveness product's silent move.
    silent: Option<SilentMove>,
    /// A liveness product successor's instance and entry.
    mark: Option<ProductMark>,
    /// A liveness product successor's cell, over every clock of a node.
    cell: Option<Zone>,
    /// A liveness product position's claim-automaton transition.
    read: Option<ClockedEdge>,
    /// A refinement form's expected position after the edge.
    expect: Option<Expected>,
    /// A death edge's cut: the survivors' invariants and the convex branch
    /// of the dying candidate's negated invariant, over the product clocks.
    cut: Option<Vec<PlaceConstraint>>,
    /// Whether the successor must be a `locked` entry node with no `taken`:
    /// a region where the abstract side cannot go on (no alive row holds, no
    /// post candidate's invariant holds, or no alive candidate's invariant
    /// holds after a delay), which the producer refutes unless time-locked.
    locks: bool,
}

/// The position a refinement form's successor must lead to, and the state
/// keys of its alive candidates.
#[derive(Clone)]
struct Expected {
    position: RefinementPosition,
    alive: Vec<Vec<u8>>,
    taken: Option<Taken>,
}

fn project_blocks(
    zone: &Zone,
    concrete_clocks: usize,
    abstract_clocks: usize,
    blocks: &[usize],
    horizon: bool,
) -> Result<Zone, ZoneError> {
    let mut coordinates: Vec<usize> = (0..=concrete_clocks).collect();
    for &block in blocks {
        let start = concrete_clocks + block * abstract_clocks + 1;
        coordinates.extend(start..start + abstract_clocks);
    }
    if horizon {
        coordinates.push(zone.dim() - 1);
    }
    zone.reindex(&coordinates)
}

/// Independently alias candidates only when their state keys and every
/// physical clock are exactly equal throughout the post-step zone.
fn alias_equal_candidate_clocks(
    zone: &Zone,
    concrete_clocks: usize,
    abstract_clocks: usize,
    keys: &[Vec<u8>],
) -> Result<(Vec<usize>, Vec<usize>), ZoneError> {
    let mut layout = Vec::with_capacity(keys.len());
    let mut representatives = Vec::new();
    for (ordinal, key) in keys.iter().enumerate() {
        let mut alias = None;
        for &representative in &representatives {
            if keys[representative] != *key {
                continue;
            }
            let equal = (0..abstract_clocks).all(|clock| {
                let left = concrete_clocks + representative * abstract_clocks + clock + 1;
                let right = concrete_clocks + ordinal * abstract_clocks + clock + 1;
                zone.bound(left, right).ok() == Some(Some((Integer::zero(), false)))
                    && zone.bound(right, left).ok() == Some(Some((Integer::zero(), false)))
            });
            if equal {
                alias = Some(representative);
                break;
            }
        }
        if let Some(representative) = alias {
            layout.push(representative);
        } else {
            layout.push(ordinal);
            representatives.push(ordinal);
        }
    }
    let mut remap = BTreeMap::new();
    for &representative in &representatives {
        let next = remap.len();
        remap.insert(representative, next);
    }
    for block in &mut layout {
        *block = remap[block];
    }
    Ok((layout, representatives))
}

fn aliased_clock_blocks_are_equal(
    zone: &Zone,
    concrete_clocks: usize,
    abstract_clocks: usize,
    layout: &[usize],
) -> bool {
    for left in 0..layout.len() {
        for right in left + 1..layout.len() {
            if layout[left] != layout[right] {
                continue;
            }
            for clock in 0..abstract_clocks {
                let left_clock = concrete_clocks + left * abstract_clocks + clock + 1;
                let right_clock = concrete_clocks + right * abstract_clocks + clock + 1;
                if zone.bound(left_clock, right_clock).ok() != Some(Some((Integer::zero(), false)))
                    || zone.bound(right_clock, left_clock).ok()
                        != Some(Some((Integer::zero(), false)))
                {
                    return false;
                }
            }
        }
    }
    true
}

/// One piece of a zone split by the truth pattern of candidate invariants:
/// the indices of the candidates whose invariant holds, and the constraints
/// that cut it.
struct PatternPiece {
    zone: Zone,
    alive: Vec<usize>,
    cut: Vec<PlaceConstraint>,
}

/// One piece of a discrete step's zone: the valuations at which the same
/// alive rows hold, and the position they lead to.
struct Piece {
    zone: Zone,
    position: Option<Expected>,
    /// See [`Successor::locks`].
    locks: bool,
}

/// The atomic comparisons whose disjunction negates `op`.
fn negated(op: ClockOp) -> Vec<ClockOp> {
    match op {
        ClockOp::Less => vec![ClockOp::GreaterOrEqual],
        ClockOp::LessOrEqual => vec![ClockOp::Greater],
        ClockOp::Equal => vec![ClockOp::Less, ClockOp::Greater],
        ClockOp::GreaterOrEqual => vec![ClockOp::Less],
        ClockOp::Greater => vec![ClockOp::LessOrEqual],
    }
}

fn evaluator_clock_op_holds(op: ClockOp, value: &Rational, bound: &Rational) -> bool {
    match op {
        ClockOp::Less => value < bound,
        ClockOp::LessOrEqual => value <= bound,
        ClockOp::Equal => value == bound,
        ClockOp::GreaterOrEqual => value >= bound,
        ClockOp::Greater => value > bound,
    }
}

/// The convex branches whose union is the negation of the conjunction
/// `constraints`: the first `k` constraints hold and the `k`-th fails.
fn negation_branches(constraints: &[PlaceConstraint]) -> Vec<Vec<PlaceConstraint>> {
    let mut branches = Vec::new();
    for (index, constraint) in constraints.iter().enumerate() {
        for op in negated(constraint.op()) {
            let mut branch = constraints[..index].to_vec();
            branch.push(PlaceConstraint::new(
                constraint.place(),
                op,
                constraint.bound().clone(),
            ));
            branches.push(branch);
        }
    }
    branches
}

fn equivalent_successor(left: &Successor, right: &Successor) -> bool {
    left.expect.as_ref().map(|expected| &expected.alive)
        == right.expect.as_ref().map(|expected| &expected.alive)
        && left.cut == right.cut
        && left.step.as_ref().map(GuardedStep::transition)
            == right.step.as_ref().map(GuardedStep::transition)
        && left.part == right.part
        && left.horizon == right.horizon
        && left.state_key == right.state_key
        && left.q == right.q
        && left.zone == right.zone
        && left.silent == right.silent
        && left.mark == right.mark
        && left.cell == right.cell
        && left.read == right.read
}

struct Checker<'c, 'a, O> {
    shapes: filament_exact::WorkScope,
    timed: &'c TimedSystem<'c, 'a>,
    auxiliary_timed: Option<&'c TimedSystem<'c, 'a>>,
    claim: Option<Claim<'c>>,
    window: Option<Window>,
    /// A clause decided on FR-240's liveness product.
    live: Option<product::LiveClaim<'c>>,
    /// Whether the item is time-lock freedom, with its divergence part.
    time_lock: bool,
    /// FR-418's no-release closure of a schedulability claim: the source
    /// operations that bind a checked task release, none of which may be
    /// enabled at a reached node.
    release_ops: Option<Vec<String>>,
    /// FR-712's discrete state-graph proof, checked over these reachable
    /// timed zones without FR-244's divergence-admission premise.
    state_graph: Option<StateGraphClaim<'c>>,
    /// A refinement form's check.
    refined: Option<Refined<'c, 'a>>,
    certificate: &'c ZoneCertificate<O>,
    cancel: &'c Cancel,
    /// The bounds coverage is read under: the certificate's, or for the
    /// deadlock-freedom item `L = U = max(L, U)` per clock, the aM
    /// bisimulation, since the aLU simulation does not preserve deadlocks.
    cover: LuBounds,
    /// The edges leaving each node, by index, in edge order.
    leaving: Vec<Vec<usize>>,
    /// The model state of each node an edge reaches from an initial node.
    states: Vec<Option<ModelSimState>>,
    /// Each reached node's recomputed successors.
    successors: Vec<Option<Vec<Successor>>>,
    /// For each valid edge, the successor of its source it covers.
    covers: Vec<Option<usize>>,
    /// The checker's automaton state each certificate automaton state
    /// names, and back: a certificate numbers states in its own order.
    bound: BTreeMap<usize, usize>,
    binds: BTreeMap<usize, usize>,
    /// A refinement form's position at each index of `positions`, once a
    /// passing initial state or step yields it.
    known: Vec<Option<RefinementPosition>>,
    /// A refinement form's first rejection out of each node, by node,
    /// reported in node order before the node's own checks.
    refinement_failures: BTreeMap<usize, CertificateRejection>,
    /// The certificate edges the check has read, against
    /// `max_certificate_edges`: each listed edge once, and each edge of a
    /// divergence cycle again at each round of its repetition check.
    read: Cell<u64>,
    max_edges: u64,
    work: LivenessWork,
    max_automaton_states: u64,
}

struct StateGraphClaim<'a> {
    claim: &'a CheckedStateGraphClaim,
    over: Option<&'a filament_exact::ObjectReference>,
}

struct LivenessWork {
    used: Cell<u64>,
    limit: u64,
}

impl LivenessWork {
    fn charge<O>(&self, count: u64, cancel: &Cancel) -> Step<(), O> {
        poll_checker_cancel(cancel)?;
        let Some(work) = self
            .used
            .get()
            .checked_add(count)
            .filter(|&work| work <= self.limit)
        else {
            return Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
                IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::ZoneMaxCheckWork,
                    value: self.limit,
                    required: None,
                },
            )));
        };
        self.used.set(work);
        Ok(())
    }
}

fn poll_checker_cancel<O>(cancel: &Cancel) -> Step<(), O> {
    if cancel.poll() {
        let Some(source) = cancel.cause() else {
            return Err(fault(CheckerFault::CancellationWithoutCause));
        };
        return Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::Cancelled { source },
        )));
    }
    Ok(())
}

impl<O> Checker<'_, '_, O> {
    #[implements("FR-230-AC-78")]
    fn shape_meter(&self) -> Meter {
        self.shapes.meter().with_cancel(self.cancel.clone())
    }

    #[implements("FR-230-AC-78")]
    fn free_inactive_banks(&self, state: &ModelSimState, zone: &mut Zone) -> Step<(), O> {
        if self.timed.has_nested_banks() && !zone.is_empty() {
            let live = self
                .timed
                .live_mask(state, &mut self.shape_meter(), self.cancel)
                .map_err(|stop| timed_halt(stop, self.cancel, self.timed))?;
            for (index, live) in live.into_iter().enumerate() {
                if self.timed.bank_start(index).is_some() && !live {
                    zone.free(index + 1)?;
                }
            }
        }
        Ok(())
    }

    // Not named `check`: CK-1's checked-input gate reads any `.check(..)`
    // call in a stage crate as the S3 stage constructor (TC-745).
    #[implements("FR-245-AC-20")]
    fn verify(
        &mut self,
        limits: CertificateCheckLimits,
        decision: &mut Option<StateGraphCertificateDecision>,
    ) -> Step<(), O> {
        self.poll()?;
        self.budgets(limits)?;
        // A writer supplies each node zone as its own closed matrix; the
        // checker accepts a zone only when it is its own shortest-path
        // closure. Each node's closure is polled for cancellation, after the
        // refusals and budgets above; it is not charged against the edge
        // budget, which counts edges.
        for (node, entry) in self.certificate.nodes.iter().enumerate() {
            self.poll()?;
            self.charge_live_work(1)?;
            if !entry.zone.is_canonical() {
                return reject(CertificateRule::Malformed, at_node(node));
            }
        }
        self.members()?;
        if self.claim.is_none() && self.refined.is_none() {
            // FR-232's deadlocks are not preserved by the aLU simulation:
            // coverage is read under the aM bisimulation.
            for (lower, upper) in self.cover.lower.iter_mut().zip(self.cover.upper.iter_mut()) {
                let most = lower.clone().max(upper.clone());
                lower.clone_from(&most);
                *upper = most;
            }
        }
        for (index, edge) in self.certificate.edges.iter().enumerate() {
            self.charge_live_work(1)?;
            self.leaving[edge.from].push(index);
        }
        self.initial()?;
        self.reach()?;
        let divergent = if self.state_graph.is_some() {
            vec![false; self.certificate.nodes.len()]
        } else {
            self.divergent()?
        };
        for node in 0..self.certificate.nodes.len() {
            self.poll()?;
            self.charge_live_work(1)?;
            self.check_edge_bindings(node)?;
            if self.states[node].is_some() {
                self.node(node, &divergent)?;
            }
        }
        if self.live.is_some() {
            self.components()?;
        } else if self.certificate.non_zeno.is_some() {
            return reject(
                CertificateRule::NonZenoMismatch,
                CertificateLocus::NonZenoMember,
            );
        }
        if self.time_lock {
            self.divergence_part()?;
        }
        if self.state_graph.is_none() {
            return self.admitted();
        }
        match self.state_graph()? {
            None => {
                *decision = Some(StateGraphCertificateDecision::Holds);
                Ok(())
            }
            Some(violation) => {
                *decision = Some(StateGraphCertificateDecision::Violated);
                Err(Halt::Verdict(ZoneCertificateVerdict::Rejected(violation)))
            }
        }
    }

    /// Charge `count` edge reads against `max_certificate_edges`.
    fn charge(&self, count: u64) -> Step<(), O> {
        self.poll()?;
        let read = self.read.get().saturating_add(count);
        if read > self.max_edges {
            return Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
                IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::CertificateMaxEdges,
                    value: self.max_edges,
                    required: None,
                },
            )));
        }
        self.read.set(read);
        self.charge_live_work(count)
    }

    /// Charge actual liveness certificate work separately from edge reads.
    fn charge_live_work(&self, count: u64) -> Step<(), O> {
        if self.live.is_none() {
            return Ok(());
        }
        self.work.charge(count, self.cancel)
    }

    fn poll(&self) -> Step<(), O> {
        poll_checker_cancel(self.cancel)
    }

    /// `max_certificate_edges` and `max_certificate_bytes`, before any
    /// recomputation.
    fn budgets(&self, limits: CertificateCheckLimits) -> Step<(), O> {
        let stop = |limit, value| {
            Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
                IncompleteCause::LimitReached {
                    limit,
                    value,
                    required: None,
                },
            )))
        };
        let edges = u64::try_from(self.certificate.edges.len()).unwrap_or(u64::MAX);
        self.read.set(edges);
        if edges > limits.max_certificate_edges {
            return stop(
                ModelCheckLimit::CertificateMaxEdges,
                limits.max_certificate_edges,
            );
        }
        if certificate_bytes(self.certificate) > limits.max_certificate_bytes {
            return stop(
                ModelCheckLimit::CertificateMaxBytes,
                limits.max_certificate_bytes,
            );
        }
        Ok(())
    }

    /// The zone dimension: the reference clock, the clock places and, for
    /// a TT-2 claim, the horizon clock.
    fn dim(&self) -> usize {
        let z = self.live.is_some() && self.timed.tick_period().is_none();
        self.timed.places().len()
            + self.auxiliary_timed.map_or(0, |timed| timed.places().len())
            + 1
            + usize::from(self.window.is_some())
            + self.automaton_clocks()
            + usize::from(z)
    }

    fn dim_for_candidate_blocks(&self, blocks: usize) -> usize {
        let Some(auxiliary) = self.auxiliary_timed else {
            return self.dim();
        };
        self.dim()
            .saturating_sub(auxiliary.places().len())
            .saturating_add(auxiliary.places().len().saturating_mul(blocks))
    }

    fn cover_for_zone(&self, dim: usize) -> Step<LuBounds, O> {
        let Some(auxiliary) = self.auxiliary_timed else {
            return Ok(self.cover.clone());
        };
        let clocks = dim.saturating_sub(1);
        let concrete = self.timed.places().len();
        let abstract_clocks = auxiliary.places().len();
        let base = self.dim().saturating_sub(abstract_clocks).saturating_sub(1);
        let blocks = clocks
            .saturating_sub(base)
            .checked_div(abstract_clocks)
            .unwrap_or(0);
        let mut lower = self.cover.lower[..concrete].to_vec();
        let mut upper = self.cover.upper[..concrete].to_vec();
        for _ in 0..blocks {
            lower.extend_from_slice(&self.cover.lower[concrete..concrete + abstract_clocks]);
            upper.extend_from_slice(&self.cover.upper[concrete..concrete + abstract_clocks]);
        }
        lower.extend_from_slice(&self.cover.lower[concrete + abstract_clocks..]);
        upper.extend_from_slice(&self.cover.upper[concrete + abstract_clocks..]);
        if lower.len() != clocks {
            return Err(fault(CheckerFault::ZoneShape));
        }
        Ok(LuBounds { lower, upper })
    }

    /// The horizon clock's index in a zone.
    fn horizon_clock(&self) -> usize {
        self.timed.places().len() + 1
    }

    /// The `Malformed` members, in member order.
    #[implements(
        "FR-245-AC-2",
        "FR-245-AC-7",
        "FR-245-AC-8",
        "FR-245-AC-9",
        "FR-245-AC-12",
        "FSpec-FR-418-AC-10"
    )]
    #[implements("FR-230-AC-78")]
    fn members(&self) -> Step<(), O> {
        let certificate = self.certificate;
        if certificate.scale <= Integer::zero() {
            return malformed(CertificateMember::Scale);
        }
        let constants = self
            .window
            .as_ref()
            .map(|window| window.claim.borrow().constants().to_vec());
        let Some((mut lower, mut upper)) =
            computed_bounds(self.timed, constants.as_deref(), &certificate.scale)
        else {
            return malformed(CertificateMember::Scale);
        };
        if let Some(auxiliary) = self.auxiliary_timed {
            let Some((mut auxiliary_lower, mut auxiliary_upper)) =
                computed_bounds(auxiliary, None, &certificate.scale)
            else {
                return malformed(CertificateMember::Scale);
            };
            // An abstract invariant's negation is a lower-bound comparison, so
            // each abstract clock keeps `L = U = max(L, U)`, as the producer's.
            for (low, high) in auxiliary_lower.iter_mut().zip(auxiliary_upper.iter_mut()) {
                let most = low.clone().max(high.clone());
                low.clone_from(&most);
                *high = most;
            }
            lower.append(&mut auxiliary_lower);
            upper.append(&mut auxiliary_upper);
        }
        if self.live.is_some() {
            // The liveness product's cells compare clocks with guard
            // constants from both sides, which the aLU simulation keeps
            // only under `L = U = max(L, U)`.
            for (low, high) in lower.iter_mut().zip(upper.iter_mut()) {
                let most = low.clone().max(high.clone());
                low.clone_from(&most);
                *high = most;
            }
            // Each claim-automaton clock is compared with its interval's
            // ends, which are exact at the scale (FR-242).
            let (constants, every) = self.live.as_ref().map_or_else(Default::default, |live| {
                let automaton = live.automaton.borrow();
                (automaton.constants(), automaton.all_constants())
            });
            for value in &every {
                if self.scaled(value).is_err() {
                    return malformed(CertificateMember::Scale);
                }
            }
            for constant in &constants {
                let Ok(bound) = self.scaled(constant) else {
                    return malformed(CertificateMember::Scale);
                };
                lower.push(Some(bound.clone()));
                upper.push(Some(bound));
            }
            if self.timed.tick_period().is_none() {
                // The auxiliary clock's lower bound specifies its reset
                // guard. Any fixed positive threshold detects divergence.
                // Require at least one model-time unit, also used by
                // certificates whose observer resets at one unit.
                let Ok(bound) = self.divergence_bound() else {
                    return malformed(CertificateMember::Bounds);
                };
                if bound < &certificate.scale {
                    return malformed(CertificateMember::Bounds);
                }
                lower.push(Some(bound.clone()));
                upper.push(Some(bound.clone()));
            }
        }
        let at_least = |listed: &[Option<Integer>], computed: &[Option<Integer>]| {
            listed.len() == computed.len()
                && listed
                    .iter()
                    .zip(computed)
                    .all(|(listed, computed)| match (listed, computed) {
                        (Some(listed), Some(computed)) => listed >= computed,
                        (_, computed) => computed.is_none(),
                    })
        };
        if !at_least(&certificate.lu_bounds.lower, &lower)
            || !at_least(&certificate.lu_bounds.upper, &upper)
            || !uniform_banks(self.timed, &certificate.lu_bounds)
        {
            return malformed(CertificateMember::Bounds);
        }
        // A refinement form's part: present exactly for a refinement item,
        // with its positions and one `taken` per edge.
        let positions = match (&self.refined, &certificate.refinement) {
            (Some(refined), _) => {
                if refined.part.positions.is_empty() {
                    return malformed(CertificateMember::Positions);
                }
                for position in &refined.part.positions {
                    match (self.auxiliary_timed, &position.candidate_blocks) {
                        (Some(_), Some(blocks)) => {
                            let Some(layout) = &position.candidate_clock_blocks else {
                                return malformed(CertificateMember::Positions);
                            };
                            let mut seen = BTreeSet::new();
                            let canonical = layout.iter().all(|&block| {
                                if seen.contains(&block) {
                                    true
                                } else {
                                    let next = seen.len();
                                    seen.insert(block);
                                    block == next
                                }
                            });
                            let expected: Vec<_> = layout
                                .iter()
                                .map(|&block| {
                                    fsl_eval::simulation::StateKey::from_canonical_bytes(
                                        format!("[\"candidate-block\",{block}]").into_bytes(),
                                    )
                                })
                                .collect();
                            if blocks.len() != position.abstract_states.len()
                                || layout.len() != position.abstract_states.len()
                                || !canonical
                                || blocks != &expected
                                || position
                                    .abstract_states
                                    .iter()
                                    .zip(blocks)
                                    .zip(
                                        position
                                            .abstract_states
                                            .iter()
                                            .skip(1)
                                            .zip(blocks.iter().skip(1)),
                                    )
                                    .any(
                                        |((left_state, left_block), (right_state, right_block))| {
                                            (left_state, left_block) > (right_state, right_block)
                                        },
                                    )
                            {
                                return malformed(CertificateMember::Positions);
                            }
                        }
                        (Some(_), _) | (None, Some(_)) => {
                            return malformed(CertificateMember::Positions);
                        }
                        (None, None) => {
                            if position.candidate_clock_blocks.is_some() {
                                return malformed(CertificateMember::Positions);
                            }
                        }
                    }
                }
                if refined.part.taken.len() != certificate.edges.len() {
                    return malformed(CertificateMember::Edges);
                }
                Some(refined.part.positions.len())
            }
            (None, Some(_)) => return malformed(CertificateMember::Refinement),
            (None, None) => None,
        };
        let nodes = certificate.nodes.len();
        let graph_part_ok = match (&self.state_graph, &certificate.state_graph) {
            (Some(state_graph), Some(part)) => {
                let expected_form = match state_graph.claim.form().view() {
                    StateGraphFormView::Possible { .. } => StateGraphCertificateForm::Possible,
                    StateGraphFormView::AlwaysPossible { .. } => {
                        StateGraphCertificateForm::AlwaysPossible
                    }
                    StateGraphFormView::UniquePath { .. } => StateGraphCertificateForm::UniquePath,
                };
                part.form == expected_form
                    && (part.form == StateGraphCertificateForm::AlwaysPossible
                        || part.ef_nodes.is_empty())
                    && part.ef_nodes.iter().all(|&node| node < nodes)
                    && part.ef_nodes.windows(2).all(|pair| pair[0] < pair[1])
            }
            (Some(state_graph), None) => matches!(
                state_graph.claim.form().view(),
                StateGraphFormView::Possible { .. } | StateGraphFormView::UniquePath { .. }
            ),
            (None, None) => true,
            (None, Some(_)) => false,
        };
        let admitted_shape_ok = matches!(
            (&self.state_graph, &certificate.admitted),
            (Some(_), None) | (None, Some(_))
        );
        let windowed = self.window.is_some();
        let live = self.live.as_ref();
        let node_ok = |node: &CertNode| {
            let dimension_ok = match (positions, self.refined.as_ref()) {
                (Some(reserved), Some(refined)) if node.automaton_state < reserved => refined
                    .part
                    .positions
                    .get(node.automaton_state)
                    .is_some_and(|position| {
                        node.zone.dim()
                            == self.dim_for_candidate_blocks(position.candidate_clock_block_count())
                            && position
                                .candidate_clock_blocks
                                .as_ref()
                                .is_none_or(|layout| {
                                    aliased_clock_blocks_are_equal(
                                        &node.zone,
                                        self.timed.places().len(),
                                        self.auxiliary_timed
                                            .map_or(0, |timed| timed.places().len()),
                                        layout,
                                    ) && layout.iter().enumerate().all(|(left, block)| {
                                        layout.iter().enumerate().all(|(right, other)| {
                                            block != other
                                                || position.abstract_states[left]
                                                    == position.abstract_states[right]
                                        })
                                    })
                                })
                    }),
                (Some(reserved), Some(_)) if node.automaton_state == reserved => {
                    let base = self.auxiliary_timed.map_or(self.dim(), |timed| {
                        self.dim().saturating_sub(timed.places().len())
                    });
                    let extra = node.zone.dim().saturating_sub(base);
                    self.auxiliary_timed.is_none_or(|timed| {
                        timed.places().is_empty() || extra.is_multiple_of(timed.places().len())
                    })
                }
                _ => node.zone.dim() == self.dim(),
            };
            dimension_ok
                && match positions {
                    // Each node's position, or the locked region's index.
                    Some(reserved) => node.automaton_state <= reserved,
                    None => windowed || live.is_some() || node.automaton_state == 0,
                }
                && match (live, node.product) {
                    (Some(live), Some(mark)) => mark.instance <= live.instances.len(),
                    (None, None) => true,
                    _ => false,
                }
        };
        // FSpec FR-418: `initials` is nonempty.
        if certificate.initials.is_empty() {
            return malformed(CertificateMember::Initials);
        }
        if !certificate.nodes.iter().all(node_ok)
            || certificate.initials.iter().any(|&node| node >= nodes)
            || !graph_part_ok
            || !admitted_shape_ok
            || certificate
                .admitted
                .as_ref()
                .is_some_and(|witness| witness.start >= nodes)
        {
            return malformed(CertificateMember::Nodes);
        }
        // The Büchi part for a liveness product, the divergence part for
        // the time-lock-freedom item, each shaped to the nodes. The
        // time-lock item carries no component part, which FR-244's Büchi
        // part text names (spec gap STD-493, comment 8eafddf9, item 1;
        // SR-1647002 FND-003): its exact fixpoint is the stronger check.
        match (&certificate.components, live) {
            (Some(components), Some(_)) if numbering_ok(components, nodes) => {}
            (None, None) => {}
            _ => return malformed(CertificateMember::Components),
        }
        let edges = certificate.edges.len();
        let dense = self.timed.tick_period().is_none();
        let edge_ok = |edge: &CertEdge| {
            let shaped = match (
                &edge.transition,
                &edge.task_transition,
                edge.part,
                edge.silent.as_ref(),
            ) {
                (Some(_), None, Some(_), None) => true,
                (None, None, None, None) => windowed || live.is_some(),
                (None, None, None, Some(_)) => live.is_some(),
                (None, None, Some(_), Some(SilentMove::Dies { .. })) => self.refined.is_some(),
                _ => false,
            };
            edge.from < nodes
                && edge.to < nodes
                && shaped
                && (edge.horizon.is_none() || (windowed && dense))
        };
        let admitted_ok = certificate.admitted.as_ref().is_none_or(|admitted| {
            let target_ok = match &admitted.target {
                DivergentTarget::Quiescent(node) | DivergentTarget::Terminal(node) => *node < nodes,
                DivergentTarget::Cycle(cycle) => cycle.iter().all(|&edge| edge < edges),
            };
            admitted.path.iter().all(|&edge| edge < edges) && target_ok
        });
        if !certificate.edges.iter().all(edge_ok) || !admitted_ok {
            return malformed(CertificateMember::Edges);
        }
        let witness_ok = |witness: &DivergenceWitness| {
            witness.start < nodes
                && witness.path.iter().all(|&edge| edge < edges)
                && match &witness.target {
                    DivergentTarget::Quiescent(node) | DivergentTarget::Terminal(node) => {
                        *node < nodes
                    }
                    DivergentTarget::Cycle(cycle) => cycle.iter().all(|&edge| edge < edges),
                }
        };
        match (&certificate.divergence, self.time_lock) {
            (Some(witnesses), true)
                if witnesses.len() == nodes && witnesses.iter().all(witness_ok) => {}
            (None, false) => {}
            _ => return malformed(CertificateMember::Divergence),
        }
        Ok(())
    }

    /// The scaled integer of `value`; every constant of the model and the
    /// claim was checked integral under the scale in [`Self::members`].
    fn scaled(&self, value: &Rational) -> Step<Integer, O> {
        match scaled(value, &self.certificate.scale) {
            Some(value) => Ok(value),
            None => malformed(CertificateMember::Scale),
        }
    }

    fn apply_clock_updates(&self, zone: &mut Zone, step: &GuardedStep) -> Step<(), O> {
        let carries: Vec<_> = step
            .carries()
            .iter()
            .map(|(target, source)| (target + 1, source + 1))
            .collect();
        let resets: Vec<_> = step
            .resets()
            .iter()
            .map(|(place, value)| Ok((place + 1, self.scaled(value)?)))
            .collect::<Step<_, O>>()?;
        zone.assign_clocks(&carries, &resets)?;
        Ok(())
    }

    fn preimage_clock_updates(&self, zone: &Zone, step: &GuardedStep) -> Step<Zone, O> {
        let carries: Vec<_> = step
            .carries()
            .iter()
            .map(|(target, source)| (target + 1, source + 1))
            .collect();
        let resets: Vec<_> = step
            .resets()
            .iter()
            .map(|(place, value)| Ok((place + 1, self.scaled(value)?)))
            .collect::<Step<_, O>>()?;
        Ok(zone.preimage_clocks(&carries, &resets)?)
    }

    fn constrain(&self, zone: &mut Zone, constraints: &[PlaceConstraint]) -> Step<(), O> {
        for constraint in constraints {
            let clock = constraint.place() + 1;
            let bound = self.scaled(constraint.bound())?;
            let below = bound.neg();
            match constraint.op() {
                ClockOp::Less => zone.constrain(clock, 0, &bound, true)?,
                ClockOp::LessOrEqual => zone.constrain(clock, 0, &bound, false)?,
                ClockOp::Equal => {
                    zone.constrain(clock, 0, &bound, false)?;
                    zone.constrain(0, clock, &below, false)?;
                }
                ClockOp::GreaterOrEqual => zone.constrain(0, clock, &below, false)?,
                ClockOp::Greater => zone.constrain(0, clock, &below, true)?,
            }
        }
        Ok(())
    }

    #[implements("FR-230-AC-78")]
    fn invariants(&self, state: &ModelSimState) -> Step<Vec<PlaceConstraint>, O> {
        self.timed
            .invariants(state)
            .map_err(|stop| timed_halt(stop, self.cancel, self.timed))
    }

    /// Whether time may elapse at `state`.
    fn elapses(&self, state: &ModelSimState) -> Step<bool, O> {
        Ok(
            self.timed.tick_period().is_none()
                && !self.timed.is_urgent(state).or_else(undecided)?,
        )
    }

    /// Advance dense concrete and run clocks while an abstract tick source
    /// keeps its own clock block stationary between mapped tick steps.
    fn up_zone(&self, zone: &mut Zone) -> Step<(), O> {
        let Some(auxiliary) = self
            .auxiliary_timed
            .filter(|auxiliary| auxiliary.tick_period().is_some())
        else {
            zone.up();
            return Ok(());
        };
        let abstract_start = self.timed.places().len() + 1;
        let base = self.dim().saturating_sub(auxiliary.places().len());
        let observer = usize::from(zone.dim() == self.dim() + 1);
        let blocks = zone
            .dim()
            .saturating_sub(observer)
            .saturating_sub(base)
            .checked_div(auxiliary.places().len())
            .unwrap_or(0);
        let abstract_end = abstract_start + blocks * auxiliary.places().len();
        let clocks: Vec<_> = (1..zone.dim())
            .filter(|clock| *clock < abstract_start || *clock >= abstract_end)
            .collect();
        zone.up_clocks(&clocks)?;
        Ok(())
    }

    /// `zone` within `state`'s invariants, time let elapse unless it is
    /// urgent, and within them again.
    #[implements("FR-230-AC-78")]
    fn settle(&self, state: &ModelSimState, zone: &mut Zone) -> Step<(), O> {
        let invariants = self.invariants(state)?;
        self.constrain(zone, &invariants)?;
        if !zone.is_empty() && self.elapses(state)? {
            self.up_zone(zone)?;
            self.constrain(zone, &invariants)?;
        }
        self.free_inactive_banks(state, zone)
    }

    fn state_key(&self, state: &ModelSimState) -> Step<fsl_eval::simulation::StateKey, O> {
        self.timed
            .system()
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map(|(_, state_key)| state_key)
            .or_else(undecided)
    }

    /// The automaton state a position at `state` reads: position 0 when
    /// `from` is `None`.
    fn read(
        &self,
        from: Option<usize>,
        state: &ModelSimState,
        stamp: Stamp<'_>,
        stutter: bool,
    ) -> Step<usize, O> {
        let (Some(window), Some(claim)) = (&self.window, &self.claim) else {
            return Ok(0);
        };
        let limits = self.timed.system().meter_limits();
        let mut atoms = |instance: usize, atom| {
            let instance = claim.instances.get(instance);
            let instance = instance.ok_or(WindowAtomStop::Instance)?;
            claim
                .letters
                .atom(atom, instance, state, &mut Meter::new(limits))
                .map_err(|stop| WindowAtomStop::Letter(Box::new(stop)))
        };
        let mut automaton = window.claim.borrow_mut();
        let read = match from {
            None => automaton.initial(&mut atoms),
            Some(q) => automaton.step(q, stamp, stutter, &mut atoms),
        };
        match read {
            Read::State(q) => Ok(q),
            Read::Atom(_) => Err(Halt::Refusal(ZoneCertificateRefusal::Undecided)),
            Read::AutomatonStates => Err(Halt::Verdict(automaton_stop(self.max_automaton_states))),
            Read::Fault(_) => Err(fault(CheckerFault::Automaton)),
        }
    }

    /// Whether the certificate's automaton state `listed` names the
    /// checker's `q`, binding the two when neither is bound yet.
    fn binds(&mut self, listed: usize, q: usize) -> bool {
        if self.refined.is_some() {
            // A refinement form's second component is a position, which
            // `check_step` judges on the edge, not an automaton state.
            return true;
        }
        if self.window.is_none() && self.live.is_none() {
            return listed == 0 && q == 0;
        }
        // Past an undefined reading both name the one such position.
        if (listed == UNDEFINED_POSITION_STATE) != (q == UNDEFINED_POSITION_STATE) {
            return false;
        }
        match (self.bound.get(&listed), self.binds.get(&q)) {
            (Some(&known), _) => known == q,
            (None, Some(_)) => false,
            (None, None) => {
                self.bound.insert(listed, q);
                self.binds.insert(q, listed);
                true
            }
        }
    }

    /// Each initial symbolic state is covered by a named initial node of
    /// its discrete state and claim-automaton state.
    #[implements("FR-230-AC-78")]
    fn initial(&mut self) -> Step<(), O> {
        if self.live.is_some() {
            return self.live_initial_nodes();
        }
        if self.refined.is_some() {
            return self.refined_initial();
        }
        let certificate = self.certificate;
        let cancel = self.cancel;
        self.timed
            .visit_initials(&mut self.shape_meter(), cancel, |start| {
                self.poll()?;
                let state = start.discrete().clone();
                let state_key = self.state_key(&state)?;
                let zero = Rational::from_integer(Integer::zero());
                let q = self.read(None, &state, Stamp::At(&zero), false)?;
                let mut zone = Zone::zero(self.dim());
                self.settle(&state, &mut zone)?;
                if zone.is_empty() {
                    return Ok(());
                }
                let mut covered = None;
                for &node in &certificate.initials {
                    let listed = &certificate.nodes[node];
                    if listed.state_key == state_key
                        && zone.alu_covered_by(&listed.zone, &self.cover_for_zone(zone.dim())?)?
                        && self.binds(listed.automaton_state, q)
                    {
                        covered = Some(node);
                        break;
                    }
                }
                let Some(node) = covered else {
                    return reject(
                        CertificateRule::InitialMissing,
                        CertificateLocus::ModelState(state_key.clone()),
                    );
                };
                self.states[node].get_or_insert(state);
                Ok(())
            })
            .map_err(|stop| timed_halt(stop, cancel, self.timed))?
    }

    /// A refinement form's initial nodes (FR-245 "Refinement form"): each
    /// concrete initial state's symbolic state is covered by its listed
    /// node (`InitialMissing`), which carries the position `check_initial`
    /// yields, or, when it fails, is a `locked` entry node with the reserved
    /// index (`InitialMismatch`). Whether a `locked` node is time-locked is
    /// the `BadState` rule's, read with the other nodes.
    fn refined_initial(&mut self) -> Step<(), O> {
        let Some(Refined {
            refinement,
            abstract_system,
            part,
        }) = self.refined
        else {
            return Ok(());
        };
        let certificate = self.certificate;
        let reserved = part.positions.len();
        self.known = vec![None; reserved];
        let mut listed = certificate.initials.iter();
        for (index, start) in self.timed.initial()?.iter().enumerate() {
            self.poll()?;
            let state = start.discrete().clone();
            let state_key = self.state_key(&state)?;
            let verdict = check_initial(
                &refinement,
                self.timed.system(),
                abstract_system,
                index,
                state.state(),
            );
            let block_count = match &verdict {
                StepVerdict::Passes { post, .. } => post.candidate_clock_block_count(),
                _ => 0,
            };
            let mut zone = Zone::zero(self.dim_for_candidate_blocks(block_count));
            self.settle(&state, &mut zone)?;
            if zone.is_empty() {
                continue;
            }
            let mut expected: Option<RefinementPosition> = None;
            let settled = zone.clone();
            let mut dead = false;
            if let StepVerdict::Passes { post, .. } = &verdict {
                // A candidate whose invariant fails at the initial valuation is
                // not alive while another is. With none alive at zero the
                // position keeps every candidate: the initial invariant failure
                // is the producer's to refute, as for one candidate.
                let mut pruned = (**post).clone();
                let alive = self.alive_at_zero(&pruned.abstract_states)?;
                if !alive.is_empty() {
                    pruned.abstract_states = alive
                        .iter()
                        .map(|&candidate| pruned.abstract_states[candidate].clone())
                        .collect();
                    pruned.candidate_clock_blocks = pruned.candidate_clock_blocks_for(&alive);
                    if alive.len() != post.abstract_states.len() {
                        zone = project_blocks(
                            &zone,
                            self.timed.places().len(),
                            self.auxiliary_timed.map_or(0, |timed| timed.places().len()),
                            &alive,
                            self.window.is_some(),
                        )?;
                    }
                }
                self.auxiliary_invariants(&pruned, &mut zone)?;
                // No alive candidate holds anywhere on the initial zone: a
                // `locked` entry node covers the zone, as for a failing
                // initial state.
                if zone.is_empty() && !settled.is_empty() {
                    zone = settled;
                    dead = true;
                }
                expected = Some(pruned);
            }
            if zone.is_empty() {
                continue;
            }
            let covering = match listed.next() {
                Some(&node) => {
                    let entry = &certificate.nodes[node];
                    (entry.state_key == state_key
                        && zone.alu_covered_by(&entry.zone, &self.cover_for_zone(zone.dim())?)?)
                    .then_some(node)
                }
                None => None,
            };
            let Some(node) = covering else {
                return reject(
                    CertificateRule::InitialMissing,
                    CertificateLocus::ModelState(state_key.clone()),
                );
            };
            let entry = &certificate.nodes[node];
            let holds = match verdict {
                StepVerdict::Passes { .. } if dead => {
                    entry.locked && entry.automaton_state == reserved
                }
                StepVerdict::Passes { post, .. } => {
                    let holds = !entry.locked
                        && entry.automaton_state < reserved
                        && self.position_is(
                            entry.automaton_state,
                            expected.as_ref().unwrap_or(&*post),
                        )?;
                    if holds {
                        self.know(entry.automaton_state, expected.unwrap_or(*post));
                    }
                    holds
                }
                failed => {
                    self.unsound(&failed)?;
                    entry.locked && entry.automaton_state == reserved
                }
            };
            if !holds {
                return reject(CertificateRule::InitialMismatch, at_node(node));
            }
            self.states[node].get_or_insert(state);
        }
        Ok(())
    }

    /// Intersect a product zone with the invariants of the mapped abstract
    /// states, whose clock places follow the concrete places.
    fn auxiliary_invariants(&self, position: &RefinementPosition, zone: &mut Zone) -> Step<(), O> {
        // Every alive candidate's invariant holds (FR-899 "Timed subjects");
        // a candidate whose own invariant stops holding leaves the alive set
        // by a death edge, so the cut is exact only together with those.
        for (ordinal, candidate) in position.abstract_states.iter().enumerate() {
            let block = position
                .candidate_clock_block(ordinal)
                .unwrap_or(usize::MAX);
            let invariants = self.candidate_invariants_at(candidate, block)?;
            self.constrain(zone, &invariants)?;
        }
        Ok(())
    }

    /// The time invariants of one abstract candidate, sorted, over the
    /// product's clocks (the abstract places follow the concrete ones).
    fn candidate_invariants_at(
        &self,
        candidate: &ModelState,
        block: usize,
    ) -> Step<Vec<PlaceConstraint>, O> {
        let Some(timed) = self.auxiliary_timed else {
            return Ok(Vec::new());
        };
        let offset = self.timed.places().len() + block * timed.places().len();
        let state = timed
            .system()
            .pre_state(candidate.clone(), timed.system().declared_anchor());
        let mut invariants = timed.invariants(&state).or_else(undecided)?;
        invariants.sort();
        Ok(invariants
            .iter()
            .map(|constraint| {
                PlaceConstraint::new(
                    offset + constraint.place(),
                    constraint.op(),
                    constraint.bound().clone(),
                )
            })
            .collect())
    }

    /// The candidates whose own time invariant holds at the zero valuation.
    fn alive_at_zero(&self, candidates: &[ModelState]) -> Step<Vec<usize>, O> {
        let mut alive = Vec::with_capacity(candidates.len());
        for (block, candidate) in candidates.iter().enumerate() {
            let invariants = self.candidate_invariants_at(candidate, block)?;
            let extra = self.auxiliary_timed.map_or(0, |timed| {
                timed
                    .places()
                    .len()
                    .saturating_mul(candidates.len().saturating_sub(1))
            });
            let mut point = Zone::zero(self.dim() + extra);
            self.constrain(&mut point, &invariants)?;
            if !point.is_empty() {
                alive.push(block);
            }
        }
        Ok(alive)
    }

    /// The state keys of a position's abstract candidates.
    fn candidate_keys(&self, states: &[ModelState]) -> Step<Vec<Vec<u8>>, O> {
        let Some(Refined {
            abstract_system, ..
        }) = self.refined
        else {
            return Ok(Vec::new());
        };
        states
            .iter()
            .map(|state| {
                abstract_system
                    .state_key_of(state)
                    .map(|(bytes, _)| bytes)
                    .or_else(undecided)
            })
            .collect()
    }

    /// `zone` split by the conjunction `constraints`: the part where they
    /// hold and the disjoint convex branches where they fail, in the order
    /// of [`negation_branches`]. The producer splits the same way.
    fn split(&self, zone: &Zone, constraints: &[PlaceConstraint]) -> Step<(Zone, Vec<Zone>), O> {
        let mut inside = zone.clone();
        self.constrain(&mut inside, constraints)?;
        let mut outside = Vec::new();
        for branch in negation_branches(constraints) {
            let mut piece = zone.clone();
            self.constrain(&mut piece, &branch)?;
            if !piece.is_empty() {
                outside.push(piece);
            }
        }
        Ok((inside, outside))
    }

    /// Split `zone` by the truth pattern of the candidates' own time
    /// invariants `invariants` (one list per candidate): each piece with the
    /// indices of the candidates whose invariant holds on it and the
    /// constraints that cut it. A piece where none holds is kept, with an
    /// empty alive list. The producer splits the same way.
    fn pattern_pieces(
        &self,
        zone: Zone,
        invariants: &[Vec<PlaceConstraint>],
    ) -> Step<Vec<PatternPiece>, O> {
        let mut pieces = vec![PatternPiece {
            zone,
            alive: Vec::new(),
            cut: Vec::new(),
        }];
        for (index, own) in invariants.iter().enumerate() {
            if own.is_empty() {
                for piece in &mut pieces {
                    piece.alive.push(index);
                }
                continue;
            }
            let mut next = Vec::new();
            for piece in pieces {
                let mut inside = piece.zone.clone();
                self.constrain(&mut inside, own)?;
                if !inside.is_empty() {
                    let mut alive = piece.alive.clone();
                    alive.push(index);
                    let mut cut = piece.cut.clone();
                    cut.extend(own.iter().cloned());
                    next.push(PatternPiece {
                        zone: inside,
                        alive,
                        cut,
                    });
                }
                for branch in negation_branches(own) {
                    let mut zone = piece.zone.clone();
                    self.constrain(&mut zone, &branch)?;
                    if !zone.is_empty() {
                        let mut cut = piece.cut.clone();
                        cut.extend(branch);
                        next.push(PatternPiece {
                            zone,
                            alive: piece.alive.clone(),
                            cut,
                        });
                    }
                }
            }
            self.charge(u64::try_from(next.len()).unwrap_or(u64::MAX))?;
            pieces = next;
        }
        Ok(pieces)
    }

    /// [`Self::pattern_pieces`] of `zone` over `candidates`.
    fn entry_pieces(&self, zone: Zone, candidates: &[ModelState]) -> Step<Vec<PatternPiece>, O> {
        let mut invariants = Vec::with_capacity(candidates.len());
        for (block, candidate) in candidates.iter().enumerate() {
            invariants.push(self.candidate_invariants_at(candidate, block)?);
        }
        self.pattern_pieces(zone, &invariants)
    }

    /// The pieces of a node's zone along a discrete step's edge, with the
    /// position each leads to: the zone splits by which alive candidate rows'
    /// guards hold (FR-899 "Timed subjects"), each piece keeps the post
    /// candidates of the holding rows whose own invariant holds there, and
    /// the clock updates of the holding rows apply. Holding rows that apply
    /// different carries or resets are not a piece the product can follow, so
    /// the certificate is rejected.
    fn auxiliary_pieces(
        &self,
        node: usize,
        q: usize,
        concrete_step: &GuardedStep,
        zone: Zone,
    ) -> Step<Vec<Piece>, O> {
        let unchanged = |zone: Zone| -> Step<Vec<Piece>, O> {
            Ok(vec![Piece {
                zone,
                position: None,
                locks: false,
            }])
        };
        let locks = |zone: Zone| -> Step<Vec<Piece>, O> {
            Ok(vec![Piece {
                zone,
                position: None,
                locks: true,
            }])
        };
        let Some(timed) = self.auxiliary_timed else {
            return unchanged(zone);
        };
        let Some(Refined {
            refinement,
            abstract_system,
            ..
        }) = self.refined
        else {
            return unchanged(zone);
        };
        let Some(pre) = self.known.get(q).cloned().flatten() else {
            return unchanged(zone);
        };
        let verdict = check_step(
            &refinement,
            self.timed.system(),
            abstract_system,
            &pre,
            &ConcreteStep {
                position: 1,
                transition: Some(
                    &crate::certificate::simulation::vocabulary::ConcreteTransition::Model(
                        concrete_step.transition().clone(),
                    ),
                ),
                post: concrete_step.post(),
            },
        )
        .verdict;
        let StepVerdict::Passes { post, taken } = verdict else {
            return unchanged(zone);
        };
        let yielded_taken = (*taken).clone();
        // The rows: a guarded step or a stutter, and the key of the post
        // candidate each leads to (`None` when the verdict names none).
        let mut rows: Vec<CandidateRow> = Vec::new();
        match *taken {
            Taken::Abstract(transitions) => {
                for (block, candidate) in pre.abstract_states.iter().enumerate() {
                    let state = timed
                        .system()
                        .pre_state(candidate.clone(), timed.system().declared_anchor());
                    if let Some(step) = timed
                        .guarded_steps(&state)
                        .or_else(undecided)?
                        .into_iter()
                        .find(|step| transitions.contains(step.transition()))
                    {
                        rows.push((block, Some(step), None, None));
                    }
                }
                if rows.is_empty() {
                    return locks(zone);
                }
            }
            Taken::CandidateSteps(steps) => {
                if steps.is_empty() {
                    return locks(zone);
                }
                for row in &steps {
                    let Some(candidate) = pre.abstract_states.get(row.pre_candidate) else {
                        return reject(CertificateRule::PostDiffers, at_node(node));
                    };
                    let block = row.pre_candidate;
                    let key = abstract_system
                        .state_key_of(candidate)
                        .map(|(bytes, _)| bytes)
                        .or_else(undecided)?;
                    if key != row.pre_state {
                        return reject(CertificateRule::PostDiffers, at_node(node));
                    }
                    let state = timed
                        .system()
                        .pre_state(candidate.clone(), timed.system().declared_anchor());
                    let possible = timed.guarded_steps(&state).or_else(undecided)?;
                    let step = match &row.transition {
                        Some(transition) => possible
                            .into_iter()
                            .find(|step| step.transition() == transition),
                        None => None,
                    };
                    if row.transition.is_some() && step.is_none() {
                        return reject(CertificateRule::PostDiffers, at_node(node));
                    }
                    rows.push((block, step, Some(row.post_state.clone()), Some(row.clone())));
                }
            }
            Taken::Stutter => {
                for (block, candidate) in pre.abstract_states.iter().enumerate() {
                    let key = abstract_system
                        .state_key_of(candidate)
                        .map(|(bytes, _)| bytes)
                        .or_else(undecided)?;
                    rows.push((block, None, Some(key), None));
                }
            }
            Taken::Protocol(_)
            | Taken::ProtocolTraces(_)
            | Taken::ProtocolPathRefs(_)
            | Taken::Failing => {}
        }
        // Rows over one physical clock block with the same guard share its
        // truth value. Keep every row ordinal while splitting once.
        let mut groups: Vec<(Vec<usize>, GuardCovers)> = Vec::new();
        for (ordinal, (block, step, _, _)) in rows.iter().enumerate() {
            let covers = match step {
                None => None,
                Some(step) => {
                    let physical = pre
                        .candidate_clock_block(*block)
                        .ok_or_else(|| fault(CheckerFault::ZoneShape))?;
                    let offset = self.timed.places().len() + physical * timed.places().len();
                    Some(
                        step.parts()
                            .iter()
                            .map(|part| {
                                part.iter()
                                    .map(|constraint| {
                                        PlaceConstraint::new(
                                            offset + constraint.place(),
                                            constraint.op(),
                                            constraint.bound().clone(),
                                        )
                                    })
                                    .collect()
                            })
                            .collect::<Vec<_>>(),
                    )
                }
            };
            if let Some((members, _)) = groups.iter_mut().find(|(_, existing)| existing == &covers)
            {
                members.push(ordinal);
            } else {
                groups.push((vec![ordinal], covers));
            }
        }
        let mut patterns: Vec<(Zone, Vec<bool>)> = vec![(zone, vec![false; rows.len()])];
        for (members, covers) in groups {
            let mut next = Vec::new();
            match covers {
                None => {
                    for (piece, mut mask) in patterns {
                        for &member in &members {
                            mask[member] = true;
                        }
                        next.push((piece, mask));
                    }
                }
                Some(covers) => {
                    for (piece, mask) in patterns {
                        let mut outside = vec![piece];
                        for cover in &covers {
                            let mut rest = Vec::new();
                            for residual in outside {
                                let (hit, others) = self.split(&residual, cover)?;
                                if !hit.is_empty() {
                                    let mut held = mask.clone();
                                    for &member in &members {
                                        held[member] = true;
                                    }
                                    next.push((hit, held));
                                }
                                rest.extend(others);
                            }
                            outside = rest;
                        }
                        next.extend(outside.into_iter().map(|residual| (residual, mask.clone())));
                    }
                }
            }
            self.charge(u64::try_from(next.len()).unwrap_or(u64::MAX))?;
            patterns = next;
        }
        let mut pieces = Vec::new();
        for (piece, mask) in patterns {
            let holding: Vec<&CandidateRow> = rows
                .iter()
                .zip(&mask)
                .filter_map(|(row, held)| (*held).then_some(row))
                .collect();
            // No row survives: the abstract clock guard fails there, which
            // the producer reports or keeps as a time-locked entry node that
            // the checker requires.
            if !rows.is_empty() && holding.is_empty() {
                pieces.push(Piece {
                    zone: piece,
                    position: None,
                    locks: true,
                });
                continue;
            }
            let mut ordered_holding = holding;
            ordered_holding
                .sort_by(|left, right| left.2.cmp(&right.2).then_with(|| left.0.cmp(&right.0)));
            let physical_blocks = ordered_holding
                .iter()
                .map(|row| {
                    pre.candidate_clock_block(row.0)
                        .ok_or_else(|| fault(CheckerFault::ZoneShape))
                })
                .collect::<Step<Vec<_>, O>>()?;
            let mut piece = project_blocks(
                &piece,
                self.timed.places().len(),
                timed.places().len(),
                &physical_blocks,
                self.window.is_some(),
            )?;
            for (output, (_, step, _, _)) in ordered_holding.iter().enumerate() {
                let Some(step) = step else { continue };
                let offset = self.timed.places().len() + output * timed.places().len();
                let period = timed.tick_of(step.operation());
                if period > Rational::from_integer(Integer::zero()) {
                    let amount = self.scaled(&period)?;
                    let clocks: Vec<_> = (0..timed.places().len())
                        .map(|place| offset + place + 1)
                        .collect();
                    piece.translate_clocks(&clocks, &amount)?;
                }
                let carries: Vec<_> = step
                    .carries()
                    .iter()
                    .map(|(to, from)| (offset + to + 1, offset + from + 1))
                    .collect();
                let resets: Vec<_> = step
                    .resets()
                    .iter()
                    .map(|(place, value)| Ok((offset + place + 1, self.scaled(value)?)))
                    .collect::<Step<Vec<_>, O>>()?;
                piece.assign_clocks(&carries, &resets)?;
            }
            // The post candidates of the holding rows, retaining two rows
            // that reach the same abstract state as separate clock blocks.
            let mut candidates = Vec::with_capacity(ordered_holding.len());
            for (index, (_, _, wanted, row)) in ordered_holding.iter().enumerate() {
                let candidate = row
                    .as_ref()
                    .and_then(|row| post.abstract_states.get(row.post_candidate))
                    .or_else(|| {
                        wanted.as_ref().and_then(|wanted| {
                            post.abstract_states.iter().find(|candidate| {
                                abstract_system
                                    .state_key_of(candidate)
                                    .is_ok_and(|(key, _)| key == *wanted)
                            })
                        })
                    })
                    .or_else(|| {
                        post.abstract_states
                            .get(index.min(post.abstract_states.len().saturating_sub(1)))
                    })
                    .ok_or_else(|| fault(CheckerFault::ZoneShape))?;
                candidates.push(candidate.clone());
            }
            for part in self.entry_pieces(piece, &candidates)? {
                // No post candidate's invariant holds at landing: the target
                // invariant disables the step, a locked entry node too.
                if part.alive.is_empty() {
                    pieces.push(Piece {
                        zone: part.zone,
                        position: None,
                        locks: true,
                    });
                    continue;
                }
                let mut zone = project_blocks(
                    &part.zone,
                    self.timed.places().len(),
                    timed.places().len(),
                    &part.alive,
                    self.window.is_some(),
                )?;
                let survivors: Vec<ModelState> = part
                    .alive
                    .iter()
                    .map(|&at| candidates[at].clone())
                    .collect();
                let alive_keys = self.candidate_keys(&survivors)?;
                let (layout, representatives) = alias_equal_candidate_clocks(
                    &zone,
                    self.timed.places().len(),
                    timed.places().len(),
                    &alive_keys,
                )?;
                if representatives.len() != layout.len() {
                    zone = project_blocks(
                        &zone,
                        self.timed.places().len(),
                        timed.places().len(),
                        &representatives,
                        self.window.is_some(),
                    )?;
                }
                let mut row_targets = vec![None; ordered_holding.len()];
                let mut unique_states: Vec<ModelState> = Vec::new();
                let mut unique_keys: Vec<Vec<u8>> = Vec::new();
                let mut unique_physical: Vec<usize> = Vec::new();
                for (survivor, &row_index) in part.alive.iter().enumerate() {
                    let key = &alive_keys[survivor];
                    let physical = layout[survivor];
                    let target = unique_keys
                        .iter()
                        .zip(&unique_physical)
                        .position(|(known_key, known_block)| {
                            known_key == key && *known_block == physical
                        })
                        .unwrap_or_else(|| {
                            unique_states.push(survivors[survivor].clone());
                            unique_keys.push(key.clone());
                            unique_physical.push(physical);
                            unique_keys.len() - 1
                        });
                    row_targets[row_index] = Some(target);
                }
                if unique_physical.len() != representatives.len() {
                    zone = project_blocks(
                        &zone,
                        self.timed.places().len(),
                        timed.places().len(),
                        &unique_physical,
                        self.window.is_some(),
                    )?;
                }
                let mut position = (*post).clone();
                position.abstract_states = unique_states;
                position.candidate_clock_blocks = (0..position.abstract_states.len()).collect();
                let expected_taken = match &yielded_taken {
                    Taken::CandidateSteps(steps) => {
                        let mut expected = Vec::new();
                        for step in steps {
                            let row_index = ordered_holding.iter().position(|row| {
                                row.3.as_ref().is_some_and(|candidate_step| {
                                    candidate_step.pre_candidate == step.pre_candidate
                                        && candidate_step.post_state == step.post_state
                                        && candidate_step.transition == step.transition
                                        && candidate_step.post_candidate == step.post_candidate
                                })
                            });
                            if let Some(target) = row_index.and_then(|at| row_targets[at]) {
                                let mut step = step.clone();
                                step.post_candidate = target;
                                expected.push(step);
                            }
                        }
                        Some(Taken::CandidateSteps(expected))
                    }
                    other => Some(other.clone()),
                };
                pieces.push(Piece {
                    zone,
                    position: Some(Expected {
                        position,
                        alive: unique_keys,
                        taken: expected_taken,
                    }),
                    locks: false,
                });
            }
        }
        Ok(pieces)
    }

    /// The successors by death of alive candidates (FR-899 "Timed subjects"):
    /// the node's zone after a delay, held to the state's invariants, split by
    /// the truth pattern of all alive candidates' invariants. A piece where
    /// every one holds is the node itself. A piece where some hold is a silent
    /// successor to the position of those candidates, the edge naming the set
    /// that dies; a piece where none holds must be a `locked` entry node.
    fn death_successors(
        &self,
        state: &ModelSimState,
        q: usize,
        zone: &Zone,
        found: &mut Vec<Successor>,
    ) -> Step<(), O> {
        if self.refined.is_none() || self.auxiliary_timed.is_none() || !self.elapses(state)? {
            return Ok(());
        }
        let Some(position) = self.known.get(q).cloned().flatten() else {
            return Ok(());
        };
        let count = position.abstract_states.len();
        if count == 0 {
            return Ok(());
        }
        let mut invariants = Vec::with_capacity(count);
        for (ordinal, candidate) in position.abstract_states.iter().enumerate() {
            let block = position
                .candidate_clock_block(ordinal)
                .unwrap_or(usize::MAX);
            invariants.push(self.candidate_invariants_at(candidate, block)?);
        }
        let concrete = self.invariants(state)?;
        let state_key = self.state_key(state)?;
        let mut base = zone.clone();
        self.up_zone(&mut base)?;
        self.constrain(&mut base, &concrete)?;
        if base.is_empty() {
            return Ok(());
        }
        for piece in self.pattern_pieces(base, &invariants)? {
            if piece.alive.len() == count {
                continue;
            }
            let dying: Vec<usize> = (0..count).filter(|at| !piece.alive.contains(at)).collect();
            let zone = if piece.alive.is_empty() {
                project_blocks(
                    &piece.zone,
                    self.timed.places().len(),
                    self.auxiliary_timed.map_or(0, |timed| timed.places().len()),
                    &[],
                    self.window.is_some(),
                )?
            } else {
                project_blocks(
                    &piece.zone,
                    self.timed.places().len(),
                    self.auxiliary_timed.map_or(0, |timed| timed.places().len()),
                    &position.candidate_clock_source_blocks_for(&piece.alive),
                    self.window.is_some(),
                )?
            };
            let mut successor = Successor {
                step: None,
                part: Some(0),
                horizon: None,
                frees: false,
                state_key: state_key.clone(),
                q,
                zone,
                silent: Some(SilentMove::Dies { candidates: dying }),
                mark: None,
                cell: None,
                read: None,
                expect: None,
                cut: Some(piece.cut),
                locks: piece.alive.is_empty(),
            };
            if !successor.locks {
                let mut survivors = position.clone();
                survivors.abstract_states = piece
                    .alive
                    .iter()
                    .map(|&at| position.abstract_states[at].clone())
                    .collect();
                survivors.candidate_clock_blocks =
                    position.candidate_clock_blocks_for(&piece.alive);
                let alive = self.candidate_keys(&survivors.abstract_states)?;
                successor.expect = Some(Expected {
                    position: survivors,
                    alive,
                    taken: None,
                });
            }
            found.push(successor);
        }
        Ok(())
    }

    /// A refinement form's judgement of edge `index` out of `node`, by
    /// `step`: out of a positioned node, `check_step` passes with the
    /// target's position and the edge's `taken` (`PostDiffers`), or fails
    /// into a `locked` entry node (`StepFails`), the edge listing
    /// `Taken::Failing` (`PostDiffers` otherwise); out of the locked region,
    /// the edge stays in it with no `taken` (`PostDiffers`). The first
    /// rejection out of a node is kept for the node's turn.
    #[implements("FR-245-AC-8", "FR-245-AC-12")]
    fn refine_edge(
        &mut self,
        node: usize,
        index: usize,
        step: &GuardedStep,
        expect: Option<&Expected>,
    ) -> Step<(), O> {
        let Some(Refined {
            refinement,
            abstract_system,
            part,
        }) = self.refined
        else {
            return Ok(());
        };
        let certificate = self.certificate;
        let reserved = part.positions.len();
        let source = &certificate.nodes[node];
        let edge = &certificate.edges[index];
        let target = &certificate.nodes[edge.to];
        let taken = part.taken.get(index).and_then(Option::as_ref);
        let entry = target.locked && target.automaton_state == reserved;
        let failure = if source.automaton_state == reserved {
            // The locked region, on concrete steps only.
            (taken.is_some() || target.automaton_state != reserved)
                .then_some((CertificateRule::PostDiffers, None))
        } else {
            let Some(pre) = self.known.get(source.automaton_state).cloned().flatten() else {
                // A node entered by a rejected edge has no position; that
                // edge's rejection decides the check.
                return Ok(());
            };
            let verdict = check_step(
                &refinement,
                self.timed.system(),
                abstract_system,
                &pre,
                &ConcreteStep {
                    position: u64::try_from(index).unwrap_or(u64::MAX),
                    transition: Some(
                        &crate::certificate::simulation::vocabulary::ConcreteTransition::Model(
                            step.transition().clone(),
                        ),
                    ),
                    post: step.post(),
                },
            )
            .verdict;
            match verdict {
                StepVerdict::Passes {
                    post,
                    taken: yielded,
                } => {
                    let expected_taken = expect
                        .and_then(|expected| expected.taken.as_ref())
                        .unwrap_or(&yielded);
                    let expected_position =
                        expect.map(|expected| &expected.position).unwrap_or(&*post);
                    let position_holds =
                        self.position_is(target.automaton_state, expected_position)?;
                    let taken_holds = match (taken, expected_taken, yielded.as_ref()) {
                        (
                            Some(Taken::CandidateSteps(listed)),
                            Taken::CandidateSteps(required),
                            Taken::CandidateSteps(admitted),
                        ) => {
                            required.iter().all(|step| listed.contains(step))
                                && listed.iter().all(|step| admitted.contains(step))
                        }
                        (listed, expected, _) => listed == Some(expected),
                    };
                    let holds = !target.locked
                        && target.automaton_state < reserved
                        && taken_holds
                        && position_holds;
                    if holds {
                        self.know(target.automaton_state, expected_position.clone());
                    }
                    (!holds).then_some((CertificateRule::PostDiffers, None))
                }
                failed => {
                    self.unsound(&failed)?;
                    if !entry {
                        let verdict =
                            failed_step_of(failed, Some(step.transition())).ok_or_else(|| {
                                Halt::Refusal(ZoneCertificateRefusal::Fault(
                                    CheckerFault::RefinementStep,
                                ))
                            })?;
                        Some((CertificateRule::StepFails, Some(Box::new(verdict))))
                    } else if taken == Some(&Taken::Failing) {
                        None
                    } else {
                        // The failing edge into the entry lists
                        // `Taken::Failing` (FR-245-AC-12): `None` or any
                        // other `taken` differs.
                        Some((CertificateRule::PostDiffers, None))
                    }
                }
            }
        };
        if let Some((rule, verdict)) = failure {
            self.refinement_failures
                .entry(node)
                .or_insert(CertificateRejection {
                    rule,
                    at: CertificateLocus::ZoneEdge {
                        edge: u64::try_from(index).unwrap_or(u64::MAX),
                        verdict,
                    },
                });
        }
        Ok(())
    }

    /// A refinement form's judgement of a death edge `index` out of `node`: it
    /// consumes no `taken`, and its target is a positioned node whose position
    /// is the source position without the dying candidate.
    fn refine_death(
        &mut self,
        node: usize,
        index: usize,
        expect: Option<&RefinementPosition>,
    ) -> Step<(), O> {
        let Some(Refined { part, .. }) = self.refined else {
            return Ok(());
        };
        let certificate = self.certificate;
        let reserved = part.positions.len();
        let target = &certificate.nodes[certificate.edges[index].to];
        let taken = part.taken.get(index).and_then(Option::as_ref);
        let holds = taken.is_none()
            && !target.locked
            && target.automaton_state < reserved
            && match expect {
                Some(position) => self.position_is(target.automaton_state, position)?,
                None => false,
            };
        if holds {
            if let Some(position) = expect {
                self.know(target.automaton_state, position.clone());
            }
        } else {
            self.refinement_failures
                .entry(node)
                .or_insert(CertificateRejection {
                    rule: CertificateRule::PostDiffers,
                    at: at_edge(index),
                });
        }
        Ok(())
    }

    /// Whether the part's position `at` is `position`.
    fn position_is(&self, at: usize, position: &RefinementPosition) -> Step<bool, O> {
        let Some(Refined {
            abstract_system,
            part,
            ..
        }) = self.refined
        else {
            return Ok(false);
        };
        let Some(listed) = part.positions.get(at) else {
            return Ok(false);
        };
        match self.auxiliary_timed {
            Some(_) => {
                let Some(layout) = listed.candidate_clock_blocks.as_ref() else {
                    return Ok(false);
                };
                let mut seen = BTreeMap::new();
                for &block in layout {
                    if !seen.contains_key(&block) {
                        if block != seen.len() {
                            return Ok(false);
                        }
                        seen.insert(block, block);
                    }
                }
                if layout.len() != listed.abstract_states.len()
                    || seen.len() != position.candidate_clock_block_count()
                    || layout != &position.candidate_clock_blocks
                {
                    return Ok(false);
                }
                let expected: Vec<_> = layout
                    .iter()
                    .map(|&block| {
                        fsl_eval::simulation::StateKey::from_canonical_bytes(
                            format!("[\"candidate-block\",{block}]").into_bytes(),
                        )
                    })
                    .collect();
                if listed.candidate_blocks.as_ref() != Some(&expected) {
                    return Ok(false);
                }
                if listed
                    .abstract_states
                    .iter()
                    .zip(&expected)
                    .zip(
                        listed
                            .abstract_states
                            .iter()
                            .skip(1)
                            .zip(expected.iter().skip(1)),
                    )
                    .any(|((left_state, left_block), (right_state, right_block))| {
                        (left_state, left_block) > (right_state, right_block)
                    })
                {
                    return Ok(false);
                }
            }
            None if listed.candidate_blocks.is_some()
                || listed.candidate_clock_blocks.is_some() =>
            {
                return Ok(false);
            }
            None => {}
        }
        position_matches(self.timed.system(), abstract_system, None, listed, position)
            .or_else(undecided)
    }

    /// Record the position `at` holds, once.
    fn know(&mut self, at: usize, position: RefinementPosition) {
        if let Some(slot) = self.known.get_mut(at) {
            slot.get_or_insert(position);
        }
    }

    /// A failing verdict's end of the check when it is no finding: a run
    /// stop, a fault, or an `Undetermined` that only ran out of the
    /// evaluation meter, which stops the check (V-7), never rejects it.
    fn unsound(&self, verdict: &StepVerdict) -> Step<(), O> {
        let stop = |limit, value| {
            Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
                IncompleteCause::LimitReached {
                    limit,
                    value,
                    required: None,
                },
            )))
        };
        match verdict {
            StepVerdict::NativeConstruction(stop) => Err(Halt::Refusal(
                ZoneCertificateRefusal::NativeConstruction(*stop),
            )),
            StepVerdict::Stopped(reached) => stop(reached.limit, reached.value),
            StepVerdict::Fault(_) => Err(fault(CheckerFault::RefinementStep)),
            StepVerdict::Undetermined(undetermined) => {
                match evaluation_meter_counter(evaluation_of_undetermined(undetermined)) {
                    Some(counter) => stop(
                        ModelCheckLimit::EvaluationMeter { counter },
                        crate::meter_bound(&self.timed.system().meter(), counter),
                    ),
                    None => Ok(()),
                }
            }
            _ => Ok(()),
        }
    }

    /// The liveness product's initial nodes: for each initial state and
    /// instance, each position-0 successor is covered by a named initial
    /// node of its discrete state, automaton state, mark and cell.
    #[implements("FR-230-AC-78")]
    fn live_initial_nodes(&mut self) -> Step<(), O> {
        let certificate = self.certificate;
        let cancel = self.cancel;
        self.timed
            .visit_initials(&mut self.shape_meter(), cancel, |start| {
                self.poll()?;
                let state = start.discrete().clone();
                let state_key = self.state_key(&state)?;
                let missing = || {
                    reject(
                        CertificateRule::InitialMissing,
                        CertificateLocus::ModelState(state_key.clone()),
                    )
                };
                for (_, q, mark, zone) in self.live_initial(&state)? {
                    let cell = self.cell_zone_of(&state, &zone)?;
                    let mut covered = None;
                    for &node in &certificate.initials {
                        self.charge_live_work(1)?;
                        let listed = &certificate.nodes[node];
                        if listed.state_key == state_key
                            && listed.product == Some(mark)
                            && zone
                                .alu_covered_by(&listed.zone, &self.cover_for_zone(zone.dim())?)?
                            && cell.includes(&listed.zone)?
                            && self.binds(listed.automaton_state, q)
                        {
                            covered = Some(node);
                            break;
                        }
                    }
                    let Some(node) = covered else {
                        return missing();
                    };
                    self.states[node].get_or_insert(state.clone());
                }
                Ok(())
            })
            .map_err(|stop| timed_halt(stop, cancel, self.timed))?
    }

    /// The model state of every node an edge reaches from an initial node,
    /// each reached node's successors, and for each edge the successor it
    /// covers: of its transition identity, guard part and horizon piece,
    /// whose post-state, automaton state and zone its target holds. A listed
    /// transition identity is compared with the recomputed one by its wire
    /// spelling, as a certificate read without the package holds it.
    #[implements("FR-120-AC-40")]
    #[implements("FR-230-AC-78")]
    fn reach(&mut self) -> Step<(), O> {
        let certificate = self.certificate;
        let mut queue: Vec<usize> = (0..self.states.len())
            .filter(|&node| self.states[node].is_some())
            .collect();
        let mut next = 0;
        while let Some(&node) = queue.get(next) {
            next += 1;
            self.poll()?;
            self.charge_live_work(1)?;
            let Some(state) = self.states[node].clone() else {
                continue;
            };
            let listed = &certificate.nodes[node];
            if self.timed.has_nested_banks() {
                let mut masked = listed.zone.clone();
                self.free_inactive_banks(&state, &mut masked)?;
                if masked != listed.zone {
                    return reject(CertificateRule::Malformed, at_node(node));
                }
            }
            // A refinement form's second component is a position, read at
            // the node's own index (it is no claim-automaton state).
            let q = if self.refined.is_some() {
                listed.automaton_state
            } else {
                self.bound
                    .get(&listed.automaton_state)
                    .copied()
                    .unwrap_or_default()
            };
            let successors = match listed.product {
                Some(mark) if self.live.is_some() => {
                    self.live_successors(node, &state, q, mark, &listed.zone)?
                }
                _ => self.successors_of(node, &state, q, &listed.zone)?,
            };
            // An edge covers the first successor it matches that no earlier
            // edge covers, else the first it matches: several successors of one
            // step and guard part (the pieces of a split zone) may all be
            // covered by one target.
            let mut claimed = vec![false; successors.len()];
            for index in self.leaving[node].clone() {
                self.charge_live_work(1)?;
                let edge = &certificate.edges[index];
                let target = &certificate.nodes[edge.to];
                let mut matched = false;
                for pass in 0..2 {
                    if matched {
                        break;
                    }
                    for (position, successor) in successors.iter().enumerate() {
                        self.charge_live_work(1)?;
                        if pass == 0 && claimed[position] {
                            continue;
                        }
                        let own = successor.step.as_ref().map(GuardedStep::transition);
                        let identity_matches = match (own, edge.transition.as_ref()) {
                            (Some(own), Some(listed)) => {
                                super::task_product::same_source_transition(own, listed)
                            }
                            (None, None) => true,
                            _ => false,
                        };
                        let same = identity_matches
                            && successor.part == edge.part
                            && successor.horizon == edge.horizon
                            && successor.state_key == target.state_key
                            && successor.silent == edge.silent
                            && successor.mark == target.product
                            && successor.zone.alu_covered_by(
                                &target.zone,
                                &self.cover_for_zone(successor.zone.dim())?,
                            )?
                            && match &successor.cell {
                                Some(cell) => cell.includes(&target.zone)?,
                                None => true,
                            };
                        let leads = if successor.locks {
                            // A region the abstract side cannot go on from
                            // leads to a `locked` entry node, with no `taken`.
                            let (reserved, untaken) = match &self.refined {
                                Some(refined) => (
                                    refined.part.positions.len(),
                                    refined.part.taken.get(index).is_none_or(Option::is_none),
                                ),
                                None => (usize::MAX, false),
                            };
                            target.locked && target.automaton_state == reserved && untaken
                        } else {
                            match &successor.expect {
                                Some(expected) if same => {
                                    target.automaton_state < usize::MAX
                                        && self.position_is(
                                            target.automaton_state,
                                            &expected.position,
                                        )?
                                }
                                _ => true,
                            }
                        };
                        if same && leads && self.binds(target.automaton_state, successor.q) {
                            self.covers[index] = Some(position);
                            let expected = successor.expect.as_ref();
                            if successor.locks {
                                // Judged by `leads`.
                            } else if let Some(step) = &successor.step {
                                self.refine_edge(node, index, step, expected)?;
                            } else if matches!(successor.silent, Some(SilentMove::Dies { .. })) {
                                self.refine_death(
                                    node,
                                    index,
                                    expected.map(|expected| &expected.position),
                                )?;
                            }
                            if self.states[edge.to].is_none() {
                                let post = successor
                                    .step
                                    .as_ref()
                                    .map_or_else(|| state.clone(), |step| step.post().clone());
                                self.states[edge.to] = Some(post);
                                queue.push(edge.to);
                            }
                            claimed[position] = true;
                            matched = true;
                            break;
                        }
                    }
                }
            }
            self.successors[node] = Some(successors);
        }
        Ok(())
    }

    /// The symbolic successors of `(state, q, zone)`, the zone first held
    /// to the state's own invariants: one per enabled step, guard part and,
    /// for a TT-2 claim, horizon piece, and the claim's idle-tail stutter
    /// positions, as FR-239's search reads them.
    fn successors_of(
        &self,
        node: usize,
        state: &ModelSimState,
        q: usize,
        zone: &Zone,
    ) -> Step<Vec<Successor>, O> {
        let mut zone = zone.clone();
        let invariants = self.invariants(state)?;
        self.constrain(&mut zone, &invariants)?;
        let mut found = Vec::new();
        if zone.is_empty() {
            return Ok(found);
        }
        let decided = self
            .window
            .as_ref()
            .is_none_or(|window| window.claim.borrow().decided(q));
        let tail = self.window.as_ref().is_some_and(|window| {
            window
                .claim
                .borrow()
                .state(q)
                .is_some_and(|state| state.tail)
        });
        let period = self.timed.tick_period().cloned();
        let mut positions = 0_usize;
        if !tail || decided {
            let checker_steps = self.steps_at(state)?;
            for step in checker_steps {
                let target = self.invariants(step.post())?;
                let state_key = self.state_key(step.post())?;
                let tick =
                    self.timed.tick_of(step.operation()) > Rational::from_integer(Integer::zero());
                for (part, constraints) in step.parts().iter().enumerate() {
                    let mut next = zone.clone();
                    self.constrain(&mut next, constraints)?;
                    if next.is_empty() {
                        continue;
                    }
                    self.apply_clock_updates(&mut next, &step)?;
                    self.constrain(&mut next, &target)?;
                    if next.is_empty() {
                        continue;
                    }
                    let auxiliary_pieces = self.auxiliary_pieces(node, q, &step, next)?;
                    for piece in auxiliary_pieces {
                        let mut next = piece.zone;
                        if next.is_empty() {
                            continue;
                        }
                        positions += 1;
                        if piece.locks {
                            if decided {
                                // Time passes after the landing: the lock is
                                // judged on the delayed zone.
                                self.settle(step.post(), &mut next)?;
                                if next.is_empty() {
                                    continue;
                                }
                                found.push(Successor {
                                    step: Some(step.clone()),
                                    part: Some(part),
                                    horizon: None,
                                    frees: false,
                                    state_key: state_key.clone(),
                                    q,
                                    zone: next,
                                    silent: None,
                                    mark: None,
                                    cell: None,
                                    read: None,
                                    expect: None,
                                    cut: None,
                                    locks: true,
                                });
                            }
                            continue;
                        }
                        if decided {
                            if self.window.is_some() {
                                next.free(self.horizon_clock())?;
                            }
                            self.settle(step.post(), &mut next)?;
                            if let Some(expected) = &piece.position {
                                self.auxiliary_invariants(&expected.position, &mut next)?;
                            }
                            if !next.is_empty() {
                                found.push(Successor {
                                    step: Some(step.clone()),
                                    part: Some(part),
                                    horizon: None,
                                    frees: self.window.is_some(),
                                    state_key: state_key.clone(),
                                    q,
                                    zone: next,
                                    silent: None,
                                    mark: None,
                                    cell: None,
                                    read: None,
                                    expect: piece.position,
                                    cut: None,
                                    locks: false,
                                });
                            }
                            continue;
                        }
                        let advance = match (&period, tick) {
                            (Some(period), true) => period.clone(),
                            _ => Rational::from_integer(Integer::zero()),
                        };
                        for (constraints, stamp) in self.pieces() {
                            let mut at = next.clone();
                            self.constrain(&mut at, &constraints)?;
                            if at.is_empty() {
                                continue;
                            }
                            let stamp_of = match period {
                                Some(_) => Stamp::After(&advance),
                                None => Stamp::At(&stamp),
                            };
                            let read = self.read(Some(q), step.post(), stamp_of, false)?;
                            self.settle(step.post(), &mut at)?;
                            if at.is_empty() {
                                continue;
                            }
                            found.push(Successor {
                                step: Some(step.clone()),
                                part: Some(part),
                                horizon: period.is_none().then_some(constraints),
                                frees: false,
                                state_key: state_key.clone(),
                                q: read,
                                zone: at,
                                silent: None,
                                mark: None,
                                cell: None,
                                read: None,
                                expect: None,
                                cut: None,
                                locks: false,
                            });
                        }
                    }
                }
            }
        }
        self.death_successors(state, q, &zone, &mut found)?;
        if decided {
            return Ok(found);
        }
        // An idle-tail stutter position: under a dense source at a
        // quiescent state, under a tick source at a terminal one (FR-231).
        let idles = match &period {
            Some(_) => tail || positions == 0,
            None => self.timed.is_quiescent(state).or_else(undecided)? && self.elapses(state)?,
        };
        if idles {
            let state_key = self.state_key(state)?;
            for (constraints, stamp) in self.pieces() {
                let mut at = zone.clone();
                self.constrain(&mut at, &constraints)?;
                if at.is_empty() {
                    continue;
                }
                let stamp_of = match &period {
                    Some(period) => Stamp::After(period),
                    None => Stamp::At(&stamp),
                };
                let read = self.read(Some(q), state, stamp_of, true)?;
                self.settle(state, &mut at)?;
                if at.is_empty() {
                    continue;
                }
                found.push(Successor {
                    step: None,
                    part: None,
                    horizon: period.is_none().then_some(constraints),
                    frees: false,
                    state_key: state_key.clone(),
                    q: read,
                    zone: at,
                    silent: None,
                    mark: None,
                    cell: None,
                    read: None,
                    expect: None,
                    cut: None,
                    locks: false,
                });
            }
        }
        Ok(found)
    }

    /// The pieces of a TT-2 claim's horizon axis.
    fn pieces(&self) -> Vec<(Vec<PlaceConstraint>, Rational)> {
        self.window
            .as_ref()
            .map(|window| window.pieces.clone())
            .unwrap_or_default()
    }

    /// Node `node`'s successors are each covered by an edge, and it is bad
    /// only when it is `locked` and no time diverges after it.
    fn node(&self, node: usize, divergent: &[bool]) -> Step<(), O> {
        let count = self.successors[node].as_ref().map_or(0, Vec::len);
        let mut covered = vec![false; count];
        for &index in &self.leaving[node] {
            self.charge_live_work(1)?;
            if let Some(position) = self.covers[index] {
                covered[position] = true;
            }
        }
        let successors = self.successors[node]
            .as_ref()
            .expect("a reached node has recomputed successors");
        if let Some(releases) = &self.release_ops {
            let released = successors.iter().any(|successor| {
                successor
                    .step
                    .as_ref()
                    .is_some_and(|step| releases.iter().any(|release| release == step.operation()))
            });
            if released {
                return reject(CertificateRule::SuccessorMissing, at_node(node));
            }
        }
        // A set or bag assignment can produce several semantically equal
        // guarded steps (for example, equal element matches). The certificate
        // edge schema names their transition, guard part and resulting
        // symbolic state, so one matching edge covers all duplicate
        // recomputations with that same observable successor.
        let witnesses: Vec<usize> = covered
            .iter()
            .enumerate()
            .filter_map(|(position, &covered)| covered.then_some(position))
            .collect();
        for position in 0..successors.len() {
            if covered[position] {
                continue;
            }
            let successor = &successors[position];
            for &other in &witnesses {
                self.charge_live_work(1)?;
                if equivalent_successor(successor, &successors[other]) {
                    covered[position] = true;
                    break;
                }
            }
        }
        if covered.iter().any(|&covered| !covered) {
            return reject(CertificateRule::SuccessorMissing, at_node(node));
        }
        if self.state_graph.is_some() {
            return Ok(());
        }
        let listed = &self.certificate.nodes[node];
        if listed.locked {
            if divergent[node] {
                return reject(CertificateRule::BadState, at_node(node));
            }
        } else if self.bad(node)? {
            return reject(CertificateRule::BadState, at_node(node));
        }
        Ok(())
    }

    fn state(&self, node: usize) -> Step<&ModelSimState, O> {
        self.states[node]
            .as_ref()
            .ok_or(fault(CheckerFault::UnreachedNode))
    }

    /// Whether the item refutes a state with an undefined step guard as a
    /// bad node (ADR-018 UE-6): a claim or deadlock-freedom item. Every
    /// other item refuses `Undecided` at such a state.
    pub(super) fn refutes_undefined_guards(&self) -> bool {
        !(self.time_lock
            || self.release_ops.is_some()
            || self.live.is_some()
            || self.refined.is_some()
            || self.state_graph.is_some())
    }

    /// The guarded steps of `state`. An undefined step guard is read as a
    /// disabled step where the item judges the state bad
    /// ([`Self::refutes_undefined_guards`]), and refuses `Undecided`
    /// otherwise.
    #[implements("FR-245-AC-13")]
    #[implements("FR-230-AC-78")]
    pub(super) fn steps_at(&self, state: &ModelSimState) -> Step<Vec<GuardedStep>, O> {
        let expanded = self
            .timed
            .guarded_expansion(state)
            .map_err(|stop| timed_halt(stop, self.cancel, self.timed))?;
        if expanded.undefined.is_some() && !self.refutes_undefined_guards() {
            return undecided(());
        }
        if expanded.undefined.is_none() && expanded.refused.is_some() {
            return undecided(());
        }
        Ok(expanded.steps)
    }

    /// Whether `node` violates the item at some valuation of its zone.
    #[implements("FR-245-AC-13")]
    #[implements("FR-230-AC-78")]
    fn bad(&self, node: usize) -> Step<bool, O> {
        let state = self.state(node)?;
        if self.time_lock
            || self.release_ops.is_some()
            || self.live.is_some()
            || self.refined.is_some()
        {
            // A refinement form's badness is `check_step`'s, judged on
            // each edge in `reach`.
            // Time-lock freedom is read from the divergence part, and a
            // liveness product's bad cycles from its components.
            return Ok(false);
        }
        // ADR-018 UE-6: a step guard with no value at the node's state is
        // a violation, whatever the claim reads there.
        let expanded = self
            .timed
            .guarded_expansion(state)
            .map_err(|stop| timed_halt(stop, self.cancel, self.timed))?;
        if expanded.undefined.is_some() {
            return Ok(true);
        }
        if expanded.refused.is_some() {
            return undecided(());
        }
        let Some(claim) = &self.claim else {
            return self.deadlocked(node);
        };
        if let Some(window) = &self.window {
            let listed = self.certificate.nodes[node].automaton_state;
            let q = self
                .bound
                .get(&listed)
                .copied()
                .ok_or(fault(CheckerFault::UnreachedNode))?;
            let automaton = window.claim.borrow();
            return Ok(automaton.undefined(q).is_some()
                || automaton.violated(q).is_some()
                || automaton.insufficient(q).is_some());
        }
        let atom = claim.atom.ok_or(fault(CheckerFault::Automaton))?;
        for instance in &claim.instances {
            let mut meter = Meter::new(self.timed.system().meter_limits());
            match claim
                .letters
                .atom(
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                        atom.index(),
                    ),
                    instance,
                    state,
                    &mut meter,
                )
                .or_else(undecided)?
            {
                AtomReading::True => {}
                AtomReading::False | AtomReading::Undefined(_) => return Ok(true),
            }
        }
        Ok(false)
    }

    /// FR-232 over the zone held to its state's invariants: a quiescent
    /// node some of whose valuations enable no step after any delay. Read
    /// under the aM coverage, a deadlocked real valuation has a bisimilar
    /// deadlocked one in some node.
    #[implements("FR-245-AC-17")]
    fn deadlocked(&self, node: usize) -> Step<bool, O> {
        let state = self.state(node)?;
        if !self.timed.is_quiescent(state).or_else(undecided)? {
            return Ok(false);
        }
        let mut enabling = Vec::new();
        for step in self.steps_at(state)? {
            let target = self.invariants(step.post())?;
            // Pull post-state invariants through the simultaneous carries
            // and resets to the pre-state valuations that enable this step.
            let mut pulled_back = Vec::with_capacity(target.len());
            let mut impossible = false;
            for bound in target {
                if let Some((_, value)) = step
                    .resets()
                    .iter()
                    .find(|(place, _)| *place == bound.place())
                {
                    if !evaluator_clock_op_holds(bound.op(), value, bound.bound()) {
                        impossible = true;
                        break;
                    }
                    continue;
                }
                let place = step
                    .carries()
                    .iter()
                    .find(|(target, _)| *target == bound.place())
                    .map_or(bound.place(), |(_, source)| *source);
                pulled_back.push(PlaceConstraint::new(
                    place,
                    bound.op(),
                    bound.bound().clone(),
                ));
            }
            if impossible {
                continue;
            }
            for part in step.parts() {
                let mut zone = Zone::universe(self.dim());
                self.constrain(&mut zone, part)?;
                self.constrain(&mut zone, &pulled_back)?;
                if !zone.is_empty() {
                    zone.down();
                    enabling.push(zone);
                }
            }
        }
        let mut zone = self.certificate.nodes[node].zone.clone();
        self.constrain(&mut zone, &self.invariants(state)?)?;
        let mut uncovered = vec![zone];
        for cover in &enabling {
            let mut rest = Vec::new();
            for piece in &uncovered {
                rest.extend(piece.minus(cover)?);
            }
            uncovered = rest;
            if uncovered.is_empty() {
                return Ok(false);
            }
        }
        match self.timed.system().terminal_class(state, false)? {
            TerminalClass::Deadlocked | TerminalClass::Undefined { .. } => Ok(true),
            TerminalClass::Intended | TerminalClass::NotTerminal => Ok(false),
            TerminalClass::Undecided { .. } => undecided(()),
        }
    }

    /// The step a valid edge takes, `None` for a stutter, and the
    /// successor it covers.
    fn covered(&self, index: usize) -> Step<&Successor, O> {
        let edge = &self.certificate.edges[index];
        self.covers[index]
            .and_then(|position| {
                self.successors[edge.from]
                    .as_ref()
                    .and_then(|successors| successors.get(position))
            })
            .ok_or(fault(CheckerFault::EdgeWithoutSuccessor))
    }

    /// For each node, whether over valid edges it reaches a node where a
    /// behaviour may idle forever, or a strongly connected set whose
    /// divergence the checker cannot rule out. The components are computed
    /// once, under the caller's `cancel`, and divergence is propagated back
    /// along the valid edges.
    #[implements("FR-245-AC-5")]
    fn divergent(&self) -> Step<Vec<bool>, O> {
        let count = self.certificate.nodes.len();
        let mut edges = Vec::with_capacity(count);
        let mut into = Vec::with_capacity(count);
        let mut within = Vec::with_capacity(count);
        for state in &self.states {
            self.charge_live_work(1)?;
            edges.push(Vec::new());
            into.push(Vec::new());
            within.push(state.is_some());
        }
        for (index, edge) in self.certificate.edges.iter().enumerate() {
            self.charge_live_work(1)?;
            if self.covers[index].is_some() {
                if edge.to >= count || edge.from >= count {
                    return Err(fault(CheckerFault::Graph));
                }
                edges[edge.from].push(edge.to);
                into[edge.to].push(edge.from);
            }
        }
        let found = crate::certificate::scc::ordered_components(
            &edges,
            &into,
            Some(&within),
            &mut |_| {
                if self.live.is_some() {
                    self.charge_live_work(1)
                } else {
                    self.poll()
                }
            },
            || fault(CheckerFault::Graph),
        )?;
        let mut divergent = Vec::with_capacity(count);
        for (node, &reached) in within.iter().enumerate() {
            self.charge_live_work(1)?;
            divergent.push(reached && self.idles(node)?);
        }
        for component in &found {
            self.charge_live_work(1)?;
            let mut has_edge = component.len() > 1;
            if let [node] = component.as_slice() {
                for &target in &edges[*node] {
                    self.charge_live_work(1)?;
                    if target == *node {
                        has_edge = true;
                        break;
                    }
                }
            }
            if !has_edge {
                continue;
            }
            self.poll()?;
            let mut members = BTreeSet::new();
            for &member in component {
                self.charge_live_work(1)?;
                members.insert(member);
            }
            let mut inside = Vec::new();
            for &member in &members {
                self.charge_live_work(1)?;
                for &index in &self.leaving[member] {
                    self.charge_live_work(1)?;
                    if self.covers[index].is_some()
                        && members.contains(&self.certificate.edges[index].to)
                    {
                        inside.push(index);
                    }
                }
            }
            if !self.zeno(&members, &inside)? {
                for &member in &members {
                    self.charge_live_work(1)?;
                    divergent[member] = true;
                }
            }
        }
        let mut queue = Vec::new();
        for (node, &marked) in divergent.iter().enumerate() {
            self.charge_live_work(1)?;
            if marked {
                queue.push(node);
            }
        }
        while let Some(node) = queue.pop() {
            self.charge_live_work(1)?;
            for &from in &into[node] {
                self.charge_live_work(1)?;
                if !divergent[from] {
                    divergent[from] = true;
                    queue.push(from);
                }
            }
        }
        Ok(divergent)
    }

    /// Whether a behaviour may idle at `node` forever: under a dense source
    /// a quiescent state where time elapses, under a tick source one that
    /// enables no step, whose stutter ticks (FR-231).
    fn idles(&self, node: usize) -> Step<bool, O> {
        let state = self.state(node)?;
        self.charge_live_work(1)?;
        if self.timed.tick_period().is_none() {
            return Ok(self.timed.is_quiescent(state).or_else(undecided)? && self.elapses(state)?);
        }
        if let Some(successors) = &self.successors[node] {
            for successor in successors {
                self.charge_live_work(1)?;
                if successor.step.is_some() {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Whether an edge lets time advance under a tick source: a tick step,
    /// or a terminal state's stutter, which counts as a tick (FR-231).
    fn ticks(&self, index: usize) -> Step<bool, O> {
        Ok(match &self.covered(index)?.step {
            Some(step) => {
                self.timed.tick_of(step.operation()) > Rational::from_integer(Integer::zero())
            }
            None => true,
        })
    }

    /// Whether no time diverges inside the strongly connected `members`
    /// with the `edges` among them. Under a dense source: every member is
    /// urgent, or some clock that none of `edges` assigns is bounded above
    /// by the time invariants of every member's own state, which every
    /// real valuation there satisfies. Under a tick source: none of
    /// `edges` ticks.
    fn zeno(&self, members: &BTreeSet<usize>, edges: &[usize]) -> Step<bool, O> {
        if self.timed.tick_period().is_some() {
            for &index in edges {
                self.charge_live_work(1)?;
                if self.ticks(index)? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        dense_zeno(
            members,
            edges,
            |member| {
                let state = self.state(member)?;
                Ok((self.elapses(state)?, self.invariants(state)?))
            },
            |index| {
                Ok(self
                    .covered(index)?
                    .step
                    .as_ref()
                    .into_iter()
                    .flat_map(|step| {
                        step.resets().iter().map(|&(place, _)| Some(place)).chain(
                            step.carries()
                                .iter()
                                .map(|&(target, source)| (target != source).then_some(target)),
                        )
                    }))
            },
            || self.charge_live_work(1),
        )
    }

    fn predicate_values(
        &self,
        predicate: &filament_checked::model::state_graph::CheckedStatePredicate,
        role: filament_checked::model::state_graph::PredicateRole,
        over: Option<&filament_exact::ObjectReference>,
    ) -> Step<Vec<bool>, O> {
        if predicate.is_constant_true() {
            return Ok(self.states.iter().map(Option::is_some).collect());
        }
        self.states
            .iter()
            .enumerate()
            .map(|(index, state)| {
                let Some(state) = state else {
                    return Ok(false);
                };
                self.poll()?;
                let system = self.timed.system();
                let readings = if let Some(body) = predicate.predicate_body() {
                    system.state_predicates_with_cancel(state, &[(body, over)], self.cancel)
                } else {
                    let claim = self
                        .state_graph
                        .as_ref()
                        .ok_or(Halt::Refusal(ZoneCertificateRefusal::Undecided))?;
                    system.state_graph_predicates(state, &[(claim.claim, role, over)])
                }
                .map_err(|_| Halt::Refusal(ZoneCertificateRefusal::Undecided))?;
                match readings.as_slice() {
                    [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
                    [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
                    [fsl_eval::simulation::model::PredicateReading::Undefined { .. }]
                    | [fsl_eval::simulation::model::PredicateReading::Refused(_)] => {
                        reject(CertificateRule::PredicateUndefined, at_node(index))
                    }
                    _ => Err(fault(CheckerFault::Automaton)),
                }
            })
            .collect()
    }

    /// `admitted`: a path of valid edges from an initial node to a
    /// divergent target, recomputed in exact zones from the initial state,
    /// each held to its state's own invariants, so the path is one some
    /// behaviour takes. It proves that a time-divergent behaviour exists,
    /// as FR-244 TD-6 says, not that a fair one does: FR-240's vacuity
    /// under fairness has no certificate part (spec gap STD-493, comment
    /// 8eafddf9, item 3; SR-1647002 FND-002).
    #[implements("FR-245-AC-2", "FR-245-AC-7")]
    fn admitted(&self) -> Step<(), O> {
        let Some(witness) = &self.certificate.admitted else {
            return malformed(CertificateMember::Admitted);
        };
        let mut at = witness.start;
        let fails = |at: usize| reject(CertificateRule::WitnessFails, at_node(at));
        if !self.certificate.initials.contains(&at) || self.states[at].is_none() {
            return fails(at);
        }
        // A refinement form's witness starts at a positioned initial node: a
        // locked one has no admitted behaviour (FR-245).
        if let Some(refined) = &self.refined {
            let listed = &self.certificate.nodes[at];
            if listed.locked || listed.automaton_state >= refined.part.positions.len() {
                return fails(at);
            }
        }
        let Some(mut zone) = self.initial_zone(at)? else {
            return fails(at);
        };
        for &index in &witness.path {
            self.charge_live_work(1)?;
            let edge = &self.certificate.edges[index];
            if edge.from != at || self.covers[index].is_none() {
                return fails(at);
            }
            zone = self.post(index, &zone, true)?;
            at = edge.to;
            if zone.is_empty() {
                return fails(at);
            }
        }
        let holds = match &witness.target {
            DivergentTarget::Quiescent(node) => {
                *node == at && self.timed.tick_period().is_none() && self.idles(at)?
            }
            DivergentTarget::Terminal(node) => {
                *node == at && self.timed.tick_period().is_some() && self.idles(at)?
            }
            DivergentTarget::Cycle(cycle) => {
                self.advancing_cycle(at, cycle)? && self.recurrent_cycle(cycle, &zone)?
            }
        };
        if holds {
            Ok(())
        } else {
            fails(at)
        }
    }

    /// The exact zone of an initial state the initial node `node` holds.
    #[implements("FR-230-AC-78")]
    fn initial_zone(&self, node: usize) -> Step<Option<Zone>, O> {
        let listed = &self.certificate.nodes[node];
        let result = self
            .timed
            .visit_initials(&mut self.shape_meter(), self.cancel, |start| {
                match self.initial_match(listed, start.discrete()) {
                    Ok(None) => Ok(()),
                    found => Err(found),
                }
            })
            .map_err(|stop| timed_halt(stop, self.cancel, self.timed))?;
        result.err().unwrap_or(Ok(None))
    }

    #[implements("FR-230-AC-78")]
    fn initial_match(&self, listed: &CertNode, state: &ModelSimState) -> Step<Option<Zone>, O> {
        if self.state_key(state)? != listed.state_key {
            return Ok(None);
        }
        let mut zone = Zone::zero(self.dim());
        if self.live.is_some() {
            let cell = self.cell_zone_of(state, &zone)?;
            self.settle_within(state, &mut zone, Some(&cell))?;
            if !zone.is_empty() {
                return Ok(Some(zone));
            }
            return Ok(None);
        }
        let zero = Rational::from_integer(Integer::zero());
        let q = self.read(None, state, Stamp::At(&zero), false)?;
        if self.bound.get(&listed.automaton_state) != Some(&q) && self.window.is_some() {
            return Ok(None);
        }
        self.settle(state, &mut zone)?;
        Ok((!zone.is_empty()).then_some(zone))
    }

    /// Apply a valid edge to `zone`, optionally including delay at its
    /// target.
    fn post(&self, index: usize, zone: &Zone, settle_after: bool) -> Step<Zone, O> {
        let edge = &self.certificate.edges[index];
        let source = self.state(edge.from)?;
        let successor = self.covered(index)?;
        let mut next = zone.clone();
        if let Some(cell) = &successor.cell {
            // A liveness product's move, within the target's cell.
            let post = successor.step.as_ref().map_or(source, GuardedStep::post);
            match (&successor.step, successor.silent.as_ref()) {
                (Some(step), _) => {
                    let part = successor
                        .part
                        .and_then(|part| step.parts().get(part))
                        .ok_or(fault(CheckerFault::EdgeWithoutSuccessor))?;
                    self.constrain(&mut next, part)?;
                    self.apply_clock_updates(&mut next, step)?;
                    self.constrain(&mut next, &self.invariants(post)?)?;
                }
                (None, Some(SilentMove::Wait)) => {
                    next.up();
                    self.constrain(&mut next, &self.invariants(source)?)?;
                }
                (None, Some(SilentMove::Diverge)) => {
                    let z = self.z_clock();
                    next.constrain(0, z, &self.divergence_bound()?.neg(), false)?;
                    if !next.is_empty() {
                        next.reset(z, &Integer::zero())?;
                    }
                }
                (None, Some(SilentMove::Dies { .. })) => {}
                (None, None) => {}
            }
            if let Some(read) = &successor.read {
                self.read_at(&mut next, read)?;
            }
            if settle_after {
                self.settle_within(post, &mut next, Some(cell))?;
            }
            return Ok(next);
        }
        if let (None, Some(SilentMove::Dies { .. }), Some(cut)) =
            (&successor.step, successor.silent.as_ref(), &successor.cut)
        {
            // A death edge: time passes, then only the valuations at which the
            // survivors' invariants hold and the candidate's fails remain.
            next.up();
            self.constrain(&mut next, &self.invariants(source)?)?;
            self.constrain(&mut next, cut)?;
            return Ok(next);
        }
        let post = match &successor.step {
            Some(step) => {
                let part = successor
                    .part
                    .and_then(|part| step.parts().get(part))
                    .ok_or(fault(CheckerFault::EdgeWithoutSuccessor))?;
                self.constrain(&mut next, part)?;
                self.apply_clock_updates(&mut next, step)?;
                self.constrain(&mut next, &self.invariants(step.post())?)?;
                step.post()
            }
            None => source,
        };
        if let Some(horizon) = &successor.horizon {
            self.constrain(&mut next, horizon)?;
        }
        if successor.frees {
            next.free(self.horizon_clock())?;
        }
        if settle_after {
            self.settle(post, &mut next)?;
        }
        Ok(next)
    }

    /// The valuations of `target`, at a valid edge's target, whose
    /// predecessors along the edge lie at its source: the inverse of
    /// [`Self::post`].
    fn pre(&self, index: usize, target: &Zone) -> Step<Zone, O> {
        let edge = &self.certificate.edges[index];
        let source = self.state(edge.from)?;
        let successor = self.covered(index)?;
        let post = successor.step.as_ref().map_or(source, GuardedStep::post);
        let invariants = self.invariants(post)?;
        let mut zone = target.clone();
        if let (None, Some(SilentMove::Dies { .. }), Some(cut)) =
            (&successor.step, successor.silent.as_ref(), &successor.cut)
        {
            self.constrain(&mut zone, cut)?;
        }
        let hold = |zone: &mut Zone| -> Step<(), O> {
            self.constrain(zone, &invariants)?;
            if let Some(cell) = &successor.cell {
                intersect(zone, cell)?;
            }
            Ok(())
        };
        hold(&mut zone)?;
        if self.elapses(post)? && !zone.is_empty() {
            zone.down();
            hold(&mut zone)?;
        }
        match successor.silent.as_ref() {
            Some(SilentMove::Wait) => {
                if !zone.is_empty() {
                    zone.down();
                }
            }
            Some(SilentMove::Diverge) => {
                let z = self.z_clock();
                zone.constrain(z, 0, &Integer::zero(), false)?;
                zone.free(z)?;
                zone.constrain(0, z, &self.divergence_bound()?.neg(), false)?;
            }
            Some(SilentMove::Dies { .. }) | None => {}
        }
        if let Some(read) = &successor.read {
            self.read_before(&mut zone, read)?;
        }
        if let Some(horizon) = &successor.horizon {
            self.constrain(&mut zone, horizon)?;
        }
        if successor.frees {
            zone.free(self.horizon_clock())?;
        }
        if let Some(step) = &successor.step {
            zone = self.preimage_clock_updates(&zone, step)?;
            let part = successor
                .part
                .and_then(|part| step.parts().get(part))
                .ok_or(fault(CheckerFault::EdgeWithoutSuccessor))?;
            self.constrain(&mut zone, part)?;
        }
        self.constrain(&mut zone, &self.invariants(source)?)?;
        Ok(zone)
    }

    /// Whether a ticking `cycle` can be repeated forever from some valuation of
    /// `zone`, the exact zone the path reaches at its start. The greatest
    /// set of valuations at the start, within its invariants, each of which
    /// takes the cycle back into the set, is computed from the whole
    /// invariant zone down: each round keeps the valuations whose cycle
    /// lands in the last round's set. Each round is one zone, and each of
    /// its bounds only falls, so the rounds end, at a fixed point or the
    /// empty set. A valuation of `zone` in the fixed point is reached and
    /// repeats the cycle forever: a clock the cycle never resets may drift
    /// at each repetition. Each round reads the cycle's edges again, charged
    /// to `max_certificate_edges`.
    #[implements("FR-245-AC-2")]
    fn repeats(&self, cycle: &[usize], zone: &Zone) -> Step<bool, O> {
        if cycle.is_empty() {
            return Ok(false);
        }
        let start = self.state(self.certificate.edges[cycle[0]].from)?;
        let invariants = self.invariants(start)?;
        let mut held = Zone::universe(self.dim());
        self.constrain(&mut held, &invariants)?;
        let length = u64::try_from(cycle.len()).unwrap_or(u64::MAX);
        loop {
            self.charge(length)?;
            let mut back = held.clone();
            for &index in cycle.iter().rev() {
                back = self.pre(index, &back)?;
                if back.is_empty() {
                    return Ok(false);
                }
            }
            // The valuations at the start from which a delay reaches the
            // first step.
            self.constrain(&mut back, &invariants)?;
            if self.elapses(start)? && !back.is_empty() {
                back.down();
                self.constrain(&mut back, &invariants)?;
            }
            let mut next = held.clone();
            intersect(&mut next, &back)?;
            if next.is_empty() {
                return Ok(false);
            }
            if next.includes(&held)? {
                let mut met = next;
                intersect(&mut met, zone)?;
                if met.is_empty() {
                    return Ok(false);
                }
                return Ok(true);
            }
            held = next;
        }
    }

    /// Whether `cycle` contains valid edges from and back to `at`, and a tick
    /// under a tick source. Dense-time progress is proved independently by
    /// `recurrent_cycle`, over the actual path-reached zone.
    #[implements("FR-245-AC-2")]
    fn advancing_cycle(&self, at: usize, cycle: &[usize]) -> Step<bool, O> {
        let mut node = at;
        for &index in cycle {
            self.charge_live_work(1)?;
            let edge = &self.certificate.edges[index];
            if edge.from != node || self.covers[index].is_none() {
                return Ok(false);
            }
            node = edge.to;
        }
        if cycle.is_empty() || node != at {
            return Ok(false);
        }
        // Each divergence reset requires the fixed positive delay.
        if cycle
            .iter()
            .any(|&index| self.certificate.edges[index].silent == Some(SilentMove::Diverge))
        {
            return Ok(true);
        }
        if self.timed.tick_period().is_some() {
            for &index in cycle {
                if self.ticks(index)? {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
        Ok(true)
    }
}

/// A dense component is Zeno if every member is urgent, or if a clock has
/// an upper bound in every member and no internal edge assigns it.
fn dense_zeno<O, I: IntoIterator<Item = Option<usize>>>(
    members: &BTreeSet<usize>,
    edges: &[usize],
    clocks_at: impl Fn(usize) -> Step<(bool, Vec<PlaceConstraint>), O>,
    assignments: impl Fn(usize) -> Step<I, O>,
    work: impl Fn() -> Step<(), O>,
) -> Step<bool, O> {
    let mut urgent = true;
    let mut bounded: Option<BTreeSet<usize>> = None;
    for &member in members {
        work()?;
        let (elapses, constraints) = clocks_at(member)?;
        urgent &= !elapses;
        let mut here = BTreeSet::new();
        for bound in constraints {
            work()?;
            if matches!(
                bound.op(),
                ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
            ) {
                here.insert(bound.place());
            }
        }
        bounded = Some(match bounded {
            None => here,
            Some(earlier) => {
                let mut common = BTreeSet::new();
                for place in earlier {
                    work()?;
                    if here.contains(&place) {
                        common.insert(place);
                    }
                }
                common
            }
        });
    }
    if urgent {
        return Ok(true);
    }
    let mut assigned = BTreeSet::new();
    for &index in edges {
        work()?;
        for place in assignments(index)? {
            work()?;
            if let Some(place) = place {
                assigned.insert(place);
            }
        }
    }
    for place in bounded.into_iter().flatten() {
        work()?;
        if !assigned.contains(&place) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// `zone` intersected with `other`, cell by cell.
fn intersect(zone: &mut Zone, other: &Zone) -> Result<(), ZoneError> {
    for i in 0..zone.dim().min(other.dim()) {
        for j in 0..zone.dim().min(other.dim()) {
            if let Some((value, strict)) = other.bound(i, j)? {
                zone.constrain(i, j, &value, strict)?;
            }
        }
    }
    Ok(())
}

/// `zone` with one new clock fixed at zero, used to measure elapsed time
/// without changing any of the certificate's clock updates.
fn extend_with_zero_observer(zone: &Zone) -> Result<Zone, ZoneError> {
    let observer = zone.dim();
    let mut extended = Zone::universe(observer + 1);
    for i in 0..observer {
        for j in 0..observer {
            if let Some((bound, strict)) = zone.bound(i, j)? {
                extended.constrain(i, j, &bound, strict)?;
            }
        }
    }
    let zero = Integer::zero();
    extended.constrain(observer, 0, &zero, false)?;
    extended.constrain(0, observer, &zero, false)?;
    Ok(extended)
}

/// `value` in units of `1 / scale`; `None` when the scale does not make it
/// an integer.
fn scaled(value: &Rational, scale: &Integer) -> Option<Integer> {
    let product = value.mul(&Rational::from_integer(scale.clone()));
    (product.denominator().as_big() == &num_bigint::BigInt::from(1))
        .then(|| Integer::from_big(product.numerator().as_big().clone()))
}

/// The LU bounds the checker computes from the model and, for a TT-2
/// claim, its automaton's `constants` for the horizon clock: per clock,
/// the largest constant a guard, invariant or reset compares it with, in its
/// field or in one a collection write carries it into, from below and from
/// above, scaled; `None` when the scale makes any constant
/// not an integer.
#[implements("FR-245-AC-2")]
#[allow(
    clippy::type_complexity,
    reason = "one list of lower and one of upper bounds"
)]
fn computed_bounds(
    timed: &TimedSystem<'_, '_>,
    constants: Option<&[Rational]>,
    scale: &Integer,
) -> Option<(Vec<Option<Integer>>, Vec<Option<Integer>>)> {
    let Some(model) = timed.timed_model() else {
        return Some((Vec::new(), Vec::new()));
    };
    let fields = model.clocks().len();
    let mut lower: Vec<Vec<Rational>> = vec![Vec::new(); fields];
    let mut upper: Vec<Vec<Rational>> = vec![Vec::new(); fields];
    let mut record = |clock: usize, op: ClockOp, bound: &Rational| {
        if clock >= fields {
            return;
        }
        if matches!(
            op,
            ClockOp::Greater | ClockOp::GreaterOrEqual | ClockOp::Equal
        ) {
            lower[clock].push(bound.clone());
        }
        if matches!(op, ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal) {
            upper[clock].push(bound.clone());
        }
    };
    for constraint in clock_constraints(timed) {
        record(
            constraint.clock().index(),
            constraint.op(),
            constraint.bound(),
        );
    }
    for resets in model.resets() {
        for reset in resets.resets() {
            record(reset.clock().index(), ClockOp::Equal, reset.value());
        }
    }
    // Every constant, not only the largest, must be exact at the scale: a
    // checker zone reads each one.
    let all = lower
        .iter()
        .chain(&upper)
        .flatten()
        .chain(constants.into_iter().flatten());
    for value in all {
        scaled(value, scale)?;
    }
    let max = |values: &[Rational]| -> Option<Option<Integer>> {
        match values.iter().max() {
            Some(value) => scaled(value, scale).map(Some),
            None => Some(None),
        }
    };
    let of_places = |fields: &[Vec<Rational>]| -> Option<Vec<Option<Integer>>> {
        let mut largest: Vec<Option<&Rational>> =
            fields.iter().map(|values| values.iter().max()).collect();
        follow_carries(timed, &mut largest);
        timed
            .places()
            .iter()
            .map(|place| match largest.get(place.clock().index())? {
                Some(value) => scaled(value, scale).map(Some),
                None => Some(None),
            })
            .collect()
    };
    let mut lows = of_places(&lower)?;
    let mut highs = of_places(&upper)?;
    if let Some(constants) = constants {
        // The horizon clock is compared with every interval end, from both
        // sides.
        lows.push(max(constants)?);
        highs.push(max(constants)?);
    }
    Some((lows, highs))
}

#[implements("FR-230-AC-78")]
fn uniform_banks(timed: &TimedSystem<'_, '_>, bounds: &LuBounds) -> bool {
    (0..timed.places().len()).all(|i| {
        timed.bank_start(i).is_none_or(|start| {
            bounds.lower.get(i) == bounds.lower.get(start)
                && bounds.upper.get(i) == bounds.upper.get(start)
        })
    })
}

/// The size a check charges against `max_certificate_bytes`: each node's
/// key and zone cells, each edge, the LU bounds, the witnesses and the
/// component numbering, at their integers' magnitudes. It bounds the certificate's in-memory reading,
/// not an encoding: FR-418's byte encoding of the certificate does not
/// exist yet (spec gap STD-493).
fn certificate_bytes<O>(certificate: &ZoneCertificate<O>) -> u64 {
    let integer = |value: &Integer| value.magnitude_bits() / 8 + 1;
    let mut bytes = integer(&certificate.scale);
    for bound in certificate
        .lu_bounds
        .lower
        .iter()
        .chain(&certificate.lu_bounds.upper)
        .flatten()
    {
        bytes = bytes.saturating_add(integer(bound));
    }
    for node in &certificate.nodes {
        bytes = bytes.saturating_add(40);
        let dim = node.zone.dim();
        for i in 0..dim {
            for j in 0..dim {
                let cell = match node.zone.bound(i, j) {
                    Ok(Some((value, _))) => integer(&value) + 1,
                    _ => 1,
                };
                bytes = bytes.saturating_add(cell);
            }
        }
    }
    let edges = u64::try_from(certificate.edges.len()).unwrap_or(u64::MAX);
    let mut parts = certificate.admitted.as_ref().map_or(0, witness_bytes);
    if let Some(part) = &certificate.state_graph {
        parts = parts
            .saturating_add(std::mem::size_of_val(&part.form) as u64)
            .saturating_add(
                (part.ef_nodes.len() as u64).saturating_mul(std::mem::size_of::<usize>() as u64),
            );
    }
    if let Some(components) = &certificate.components {
        parts = parts.saturating_add(components_bytes(components));
    }
    for witness in certificate.divergence.iter().flatten() {
        parts = parts.saturating_add(witness_bytes(witness));
    }
    if let Some(part) = &certificate.refinement {
        let mut refined = 32_u64;
        for position in &part.positions {
            let history = u64::try_from(position.history.len()).unwrap_or(u64::MAX);
            let states = u64::try_from(position.abstract_states.len()).unwrap_or(u64::MAX);
            refined = refined
                .saturating_add(40)
                .saturating_add(history)
                .saturating_add(states.saturating_mul(40));
        }
        let taken = u64::try_from(part.taken.len()).unwrap_or(u64::MAX);
        parts = parts
            .saturating_add(refined)
            .saturating_add(taken.saturating_mul(8));
    }
    if let Some(product) = &certificate.task_product {
        let rows = u64::try_from(product.queue_bounds.len()).unwrap_or(u64::MAX);
        let clocks = u64::try_from(product.clock_ceilings.len()).unwrap_or(u64::MAX);
        let constraints = u64::try_from(product.diagonal_constraints.len()).unwrap_or(u64::MAX);
        let subtractions = u64::try_from(product.subtractions.len()).unwrap_or(u64::MAX);
        parts = parts
            .saturating_add(96)
            .saturating_add(rows.saturating_mul(128))
            .saturating_add(clocks.saturating_mul(32))
            .saturating_add(constraints.saturating_mul(64))
            .saturating_add(subtractions.saturating_mul(96));
    }
    bytes
        .saturating_add(edges.saturating_mul(48))
        .saturating_add(parts)
}

/// [`certificate_bytes`] of a divergence witness: its edges, each 8.
fn witness_bytes(witness: &DivergenceWitness) -> u64 {
    let cycle = match &witness.target {
        DivergentTarget::Cycle(cycle) => cycle.len(),
        DivergentTarget::Quiescent(_) | DivergentTarget::Terminal(_) => 1,
    };
    u64::try_from(witness.path.len().saturating_add(cycle).saturating_add(1))
        .unwrap_or(u64::MAX)
        .saturating_mul(8)
}

/// [`certificate_bytes`] of a component numbering: each node's index and
/// each reason, 8 per entry, nested numberings included. Read without
/// recursion, however deep the nesting.
fn components_bytes(components: &Components) -> u64 {
    let mut bytes = 0_u64;
    let mut pending = vec![components];
    while let Some(components) = pending.pop() {
        let entries = components
            .numbering
            .len()
            .saturating_add(components.reasons.len());
        bytes = bytes.saturating_add(u64::try_from(entries).unwrap_or(u64::MAX).saturating_mul(8));
        for reason in &components.reasons {
            if let ComponentReason::Strong {
                constraints,
                nested,
            } = reason
            {
                let listed = u64::try_from(constraints.len()).unwrap_or(u64::MAX);
                bytes = bytes.saturating_add(listed.saturating_mul(8));
                pending.push(nested);
            }
        }
    }
    bytes
}

/// Whether `components` numbers `nodes` nodes into its reasons, and each
/// strong reason's nested numbering does too, numbering a strict subset of
/// that reason's component: the engine nests a strong reason only below a
/// node that enables one of its constraints, which the nested numbering
/// leaves out. Each level then numbers fewer nodes, so the nesting is no
/// deeper than the node count (SR-1647001 FND-001). Read without
/// recursion.
fn numbering_ok(components: &Components, nodes: usize) -> bool {
    let mut pending = vec![components];
    while let Some(components) = pending.pop() {
        if components.numbering.len() != nodes {
            return false;
        }
        let mut sizes = vec![0_usize; components.reasons.len()];
        for &index in components.numbering.iter().flatten() {
            match sizes.get_mut(index) {
                Some(size) => *size += 1,
                None => return false,
            }
        }
        for (index, reason) in components.reasons.iter().enumerate() {
            let ComponentReason::Strong { nested, .. } = reason else {
                continue;
            };
            if nested.numbering.len() != nodes {
                return false;
            }
            let mut numbered = 0_usize;
            for (inner, outer) in nested.numbering.iter().zip(&components.numbering) {
                if inner.is_some() {
                    if *outer != Some(index) {
                        return false;
                    }
                    numbered += 1;
                }
            }
            if numbered >= sizes[index] {
                return false;
            }
            pending.push(nested);
        }
    }
    true
}
