// SPDX-License-Identifier: AGPL-3.0-or-later
//! The verification planner's native settlement (FSL FR-529, FSpec FR-488,
//! FR-490, FR-492): read one `filament.planner-settlement/v1` request for an
//! implementation-guarantee item, admit it, and settle the item from the
//! premise results it carries.
//!
//! The module is in layer 6, the replay crates (ADR-011 section 6.1), because it
//! reads FR-331 result entries into [`TerminalRecord`](fsl_replay_settle::TerminalRecord)s,
//! which `fsl-replay-settle` defines (ADR-013 O-24). It reads the checked package for the
//! package identity and the declaration a request names. The transfer entry
//! derives its rule facts from the owning checked refinement and clause nodes.
//!
//! - [`read_result_entry`] reads one FR-331 result entry in the order FSpec
//!   FR-331 "Result entries" gives; a plugin's entry goes through FR-290's
//!   readers.
//! - [`read_premise_item`] reads the slot-key members of a premise's request
//!   item.
//! - [`read_settlement_request`] applies FSpec FR-492 "Admission".
//! - [`settle()`](settle()) applies FSpec FR-492 "Slot outcome" and "Decision
//!   order", FSpec FR-488 "Settlement" for a guarantee and FSpec FR-489
//!   "Discharge", "Cycles" and "Settlement" for an `assume-guarantee`
//!   composition, whose premise discharge record is
//!   [`PlannerResult::discharge`].

mod accounting;
mod admitted_declaration;
mod ag1;
mod compose;
mod composition_graph;
mod declaration;
use fsl_replay_settle::settle::entry;
mod from_admitted;
mod from_package;
mod item;
mod json;
mod key;
mod key_build;
#[cfg(test)]
mod mismatch_tests;
mod mismatch_wire;
mod native;
mod request;
mod result_pair;
mod settle;
mod step_for_step;
mod transfer;

#[cfg(test)]
use request::{read_declared, read_declared_with_budget};
#[cfg(test)]
use settle::settle_declared;

#[cfg(test)]
#[path = "../../fsl-package/tests/support/composition_input.rs"]
mod admitted_fixture;
#[cfg(test)]
mod composition_tests;
#[cfg(test)]
mod mutation_tests;
#[cfg(test)]
mod test_values;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod transfer_tests;

pub use accounting::AccountingContext;
pub use admitted_declaration::AdmittedDeclarationRefusal;
pub use ag1::{
    canonical_digest, content_digest, scope_of, DocumentDigest, RunBinding, ScopeAnswer,
    ScopeReason,
};
pub use compose::{DischargeEntry, DischargeRecord, DischargeSource, Relation};
pub(crate) use declaration::strength_implies;
pub use declaration::{
    ClauseFacts, ClauseForm, DerivedSlot, EnvSupplies, EnvironmentMember, ItemRole,
    PlannerDeclaration, SchedulingPremise, SlotBacking, SlotRole,
};
pub use entry::{
    read_analyze_record, read_analyze_stopped_at_producer, read_result_entry, EntryCause,
    ProviderParty, ResultEntry, ResultEntryRefusal, TaskSearchEdge, TaskSearchEvidence,
    TaskSearchFrontier, TaskSearchNode,
};
pub use from_admitted::{
    PackageComposition, PackageCompositionClause, PackageCompositionCycle,
    PackageCompositionRefusal, PackageCompositionSlot,
};
pub use from_package::{
    composition_premises, subject_text, CompositionPremise, DeclarationRefusal,
};
pub use fsl_replay_settle::settle::mismatch::{
    interface_mismatch, interface_mismatch_bounded, InterfaceMismatch, MismatchClauseFairness,
    MismatchFacts, MismatchNeed, MismatchReason, MismatchRefusal, MismatchSupply,
};
pub use item::{read_premise_item, PremiseItem};
pub use json::{Cause, Fault};
pub use key::{
    ClaimKind, Correspondence, CorrespondenceRole, FairnessKey, ItemKey, KeyWireError, LocalKey,
    OperationRef, PremiseKey, SlotKey, TemporalItemKind, TemporalKey,
};
pub use mismatch_wire::InterfaceMismatchWire;
pub use native::{settle_native, NativePremise, NATIVE_COMPOSITION_BACKEND};
pub use request::{
    charge_original_json, dependency_graphs, read_context_dependency_graph,
    read_settlement_request, read_settlement_request_with_budget, DependencyGraphs,
    DependencyGraphsRefusal, Discharge, Discharger, EnvironmentRecord, ItemRef, PremiseResult,
    ReadLimits, RecordSupplies, RequestRefusal, RequestSlot, SettlementRequest, SlotFill,
    DEFAULT_MAX_STEPS, FORMAT,
};
pub use result_pair::{PairFreshness, PlannerResultPair, PlannerResultPairError, PAIR_FORMAT};
pub use settle::{
    settle, Budget, Conclusion, ConclusionExtent, PlannerCause, PlannerResult, PlannerValue,
    SettleRefusal, SlotOutcome, SlotValue,
};
pub use step_for_step::StepForStep;
pub(crate) use step_for_step::{StepArm, StepRow};
pub use transfer::{
    admit_transfer_subjects, read_supplied_transfer_premise, settle_transfer,
    AdmittedTransferSubjects, SettledTransfer, SuppliedTransferPremise, TransferClauseSelection,
    TransferPremise, TransferSettlementRefusal,
};
