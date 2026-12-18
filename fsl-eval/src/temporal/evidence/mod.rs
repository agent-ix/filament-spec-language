// SPDX-License-Identifier: AGPL-3.0-or-later
//! The temporal evidence call's clock binding, result identity and work
//! counters (FR-522, FR-523).
//!
//! * [`TraceBinding`] and [`ClauseSelection`]: a request's asserted profile,
//!   clock name and clock parameters are compared with the checked clause's
//!   own rows before any position is visited, and the agreeing binding is
//!   retained as an [`AuthenticatedBinding`] (FR-522).
//! * [`IdentityBuilder`]: the result identity is an equality of the members
//!   a result was computed from (FR-522).
//! * [`TemporalEvidenceLimits`], [`CallMeter`] and [`EvidenceUsage`]: the
//!   thirteen counters, their ceilings and the `temporal_evidence.*`
//!   settings, with the stop scope of one call (FR-523).

mod activation;
mod binding;
mod call;
mod counters;
mod identity;
mod ledger;
mod limits;
mod owner;
mod package;
mod producer;
pub use producer::producer_bundle;
mod request;
mod trigger;
mod work;

/// Selected evaluator failure types returned by temporal evidence calls.
pub use filament_eval::{CallAdmissionFailure, CallAdmissionLocus, CallFailure};
/// Selected meter and limit types used by temporal evidence calls.
pub use filament_exact::{LimitKind, Meter, ScalarLimits, Undefined};

pub use super::facts::{ClauseFacts, ClauseFormula};
pub use activation::{
    activate, ActivationDisposition, ActivationFault, ActivationInput, ActivationResult,
    ActivationStop, ClauseShape, Completeness, Contradiction, ExecutionDisposition, FaultKind,
    FaultSubject, Instance, InstanceState, SurplusCapture, UnknownKind,
};
pub use binding::{
    authenticate_clock, AuthenticatedBinding, BindingMismatch, ClauseSelection,
    MismatchedDimension, TraceBinding, ADMIT_STAGE,
};
pub use call::{evaluate_temporal_evidence, matches_result_identity, EvaluatedEvidence};
pub use counters::{
    CallMeter, ClauseStop, EvidenceCancellation, EvidenceEvent, EvidenceStop, LimitReached, Visit,
};
pub use identity::{
    IdentityBuilder, IdentityMember, InputIdentity, MemberEncoder, MemberFault, ResultIdentity,
};
pub use ledger::{
    CaptureEntry, CaptureEnvironment, EvidenceLedger, ObligationKey, ResultEntry, RetainedInstance,
    SourceBinding,
};
pub use limits::{CounterKind, EvidenceCounter, EvidenceUsage, TemporalEvidenceLimits};
pub use package::{
    bound_atom_indices, native_atom_operands, ClauseName, EvidencePackage, PackageMismatch,
    PackageRows,
};
pub use request::{
    ActivationRow, ActivationState, ClockScale, CompletenessRecord, EvidenceIncomplete,
    EvidencePosition, EvidenceRef, EvidenceRequest, EvidenceResult, EvidenceSubject, Indeterminate,
    NonValue, NonValueKind, Relation, ResultSubject, SubjectOccurrence, SupportRef,
    TemporalEvidenceSettlement, Truth,
};
pub use trigger::{
    CaptureFact, CapturedValue, EmptyIdentity, Evicted, ExecutionOrigin, Payload, Receipt,
    SemanticTriggerIdentity, TriggerDelivery, TriggerEvidence, TriggerRecord, TriggerScope,
};
pub(super) use work::shape;
pub use work::{ClauseWork, NodeReach, NodeShape, ReachFault};
