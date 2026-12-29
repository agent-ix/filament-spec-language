// SPDX-License-Identifier: AGPL-3.0-or-later
//! Issuing parents keep original rows outside the step-checking entry.

use filament_checked::model::capability::Capability;
use filament_contract_model::CheckedOccurrenceRole;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::RequestIndex;
use fsl_replay_base::contract_check::vocabulary::ContractSubject;
use fsl_replay_base::outcome::ItemLabel;
use fsl_replay_base::proof_result::certificate_locus::QueryPart;
use fsl_replay_base::proof_result::transfer_context::TransferContextInput;
use fsl_replay_base::proof_result::{Certification, TerminalValue};
use fsl_route::request::RequirementItem;

use super::step_settle::StepSimulationSettlement;
use crate::settle::entry::{ClaimKind, ResultEntry};
use crate::TerminalRecord;
use fsl_foundation::BackendId;
use ix_trace_rs::implements;

/// One actual issued row, or an explicitly supplied/capped request/result pair.
/// Neither a bare verdict nor a caller-selected replacement cause can construct it.
///
/// ```compile_fail,E0560
/// use fsl_replay_settle::model_check::step_records::StepRecordResult;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use fsl_foundation::RequestIndex;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
/// fn raw(value: TerminalValue) {
///     let _ = StepRecordResult { request_index: RequestIndex::new(0), result: Some(value) };
/// }
/// ```
///
/// Decoded results cannot become native rows, even after extraction.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::{model_check::step_records::StepRecordResult, settle::entry::ResultEntry};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn decoded(entry: ResultEntry) { let _ = StepRecordResult::from_terminal(entry.record); }
/// ```
///
/// A genuine supplied pair retains its observational origin instead.
///
/// ```
/// use fsl_replay_settle::{model_check::step_records::StepRecordResult, settle::entry::ResultEntry};
/// use fsl_route::request::RequirementItem;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-529-AC-12")]
/// fn supplied(request: RequirementItem, entry: ResultEntry) {
///     let _ = StepRecordResult::supplied(request, entry);
/// }
/// ```
pub struct StepRecordResult {
    source: Source,
}

enum Source {
    Native(Box<TerminalRecord>),
    Supplied {
        request: Box<RequirementItem>,
        entry: Box<ResultEntry>,
        part: QueryPart,
    },
    NoCandidate {
        request: Box<RequirementItem>,
        part: QueryPart,
    },
}

impl std::fmt::Debug for StepRecordResult {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("StepRecordResult")
            .field("request_index", &self.request_index())
            .finish_non_exhaustive()
    }
}

impl StepRecordResult {
    /// Retain the actual native row handle, refusing generic or foreign-kind
    /// records without rewriting their original value or cause.
    #[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
    pub fn from_terminal(record: TerminalRecord) -> Result<Self, Box<TerminalRecord>> {
        let record = Box::new(record);
        let valid = record.transfer_context().is_some_and(|context| {
            context.kind == Capability::OperationContract
                && context.matches_value(record.value())
                && context.contract.as_ref().is_some_and(|selected| {
                    selected.claim() == context.claim()
                        && matches!(selected.subject(), ContractSubject::Simulation { .. })
                })
                && context.contract_query.is_some()
                && effective(record.value()).is_some()
        });
        if !valid {
            return Err(record);
        }
        Ok(Self {
            source: Source::Native(record),
        })
    }

    /// Capture the original emitted request of an empty candidate route.
    /// Its absence of a result never grants proof or refutation standing.
    #[implements("FR-146-AC-3", "FR-146-AC-8")]
    pub fn no_candidate(request: RequirementItem) -> Result<Self, Box<RequirementItem>> {
        let request = Box::new(request);
        let Some(part) = emitted_part(&request) else {
            return Err(request);
        };
        Ok(Self {
            source: Source::NoCandidate { request, part },
        })
    }

    /// Retain an explicitly supplied pair permanently as an observation.
    /// Certification is capped from the record itself, independently of the
    /// caller-visible diagnostic copy of its declared certification.
    #[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8", "FR-529-AC-12")]
    pub fn supplied(
        request: RequirementItem,
        mut entry: ResultEntry,
    ) -> Result<Self, Box<(RequirementItem, ResultEntry)>> {
        let Some(part) = emitted_part(&request) else {
            return Err(Box::new((request, entry)));
        };
        if entry.kind != ClaimKind::OperationContract
            || entry.record.request_index() != request.index()
            || u64::try_from(request.index().get()).ok() != Some(entry.request_index)
            || effective(entry.record.value()).is_none()
        {
            return Err(Box::new((request, entry)));
        }
        entry.record = entry.record.cap_certification_from_bytes();
        entry.certification = entry.record.value().certification();
        Ok(Self {
            source: Source::Supplied {
                request: Box::new(request),
                entry: Box::new(entry),
                part,
            },
        })
    }

    /// The original route's index, not a later vector position.
    pub fn request_index(&self) -> RequestIndex {
        match &self.source {
            Source::Native(record) => record.request_index(),
            Source::Supplied { request, .. } | Source::NoCandidate { request, .. } => {
                request.index()
            }
        }
    }

    #[implements("FR-289-AC-3", "FR-1051-AC-42")]
    pub(super) fn project(&self) -> StepRecordVerdict<'_> {
        match &self.source {
            Source::Native(record) => {
                let context = record
                    .transfer_context()
                    .expect("native construction retains context");
                StepRecordVerdict {
                    occurrence: context.claim(),
                    kind: context.kind,
                    part: context
                        .contract_query
                        .as_ref()
                        .expect("native row query is captured"),
                    decision: effective(record.value())
                        .expect("native row classification is closed"),
                    context: Some(context),
                    matches_original: context.matches_value(record.value()),
                    supplied: false,
                }
            }
            Source::Supplied {
                request,
                entry,
                part,
            } => StepRecordVerdict {
                occurrence: request.occurrence(),
                kind: request.kind(),
                part,
                decision: effective(entry.record.value())
                    .expect("supplied row classification is closed"),
                context: None,
                matches_original: true,
                supplied: true,
            },
            Source::NoCandidate { request, part } => StepRecordVerdict {
                occurrence: request.occurrence(),
                kind: request.kind(),
                part,
                decision: EffectiveStepDecision::NoCandidate,
                context: None,
                matches_original: true,
                supplied: false,
            },
        }
    }

    pub(super) fn original_value(&self) -> Option<&TerminalValue> {
        match &self.source {
            Source::Native(record) => Some(record.value()),
            Source::Supplied { entry, .. } => Some(entry.record.value()),
            Source::NoCandidate { .. } => None,
        }
    }

    /// Materialization is private to the parent that holds this exact source.
    /// No replacement handle or caller-selected row can reach this operation.
    #[implements("FR-289-AC-3", "FR-146-AC-8")]
    pub(super) fn materialize(
        self,
        settlement: Option<StepSimulationSettlement>,
        backend: &BackendId,
    ) -> StepSimulationRecord {
        let index = self.request_index();
        match settlement {
            Some(settlement) => {
                let output = match &self.source {
                    Source::Supplied { .. } => Record::Supplied(Box::new(
                        fsl_replay_base::proof_result::TerminalRecord::decoded_observation(
                            index,
                            backend.clone(),
                            settlement.value,
                        )
                        .cap_certification_from_bytes(),
                    )),
                    Source::Native(_) | Source::NoCandidate { .. } => {
                        Record::Native(Box::new(settlement.into_terminal(index, backend.clone())))
                    }
                };
                StepSimulationRecord {
                    output,
                    original: Some(self),
                }
            }
            None => StepSimulationRecord {
                output: Record::Original(self),
                original: None,
            },
        }
    }
}

/// A settled row keeps supplied observations distinct from native records.
/// Construction and all replacement operations belong to its issuing parent.
pub struct StepSimulationRecord {
    output: Record,
    original: Option<StepRecordResult>,
}

enum Record {
    Original(StepRecordResult),
    Native(Box<TerminalRecord>),
    Supplied(Box<fsl_replay_base::proof_result::TerminalRecord>),
}

impl std::fmt::Debug for StepSimulationRecord {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("StepSimulationRecord")
            .field("request_index", &self.request_index())
            .finish_non_exhaustive()
    }
}

impl StepSimulationRecord {
    /// The exact source retained by this row, including its original cause.
    pub fn original_value(&self) -> Option<&TerminalValue> {
        match &self.output {
            Record::Original(source) => source.original_value(),
            Record::Native(_) | Record::Supplied(_) => self
                .original
                .as_ref()
                .and_then(StepRecordResult::original_value),
        }
    }
    /// The original request index of this row.
    pub fn request_index(&self) -> RequestIndex {
        match &self.output {
            Record::Original(original) => original.request_index(),
            Record::Native(record) => record.request_index(),
            Record::Supplied(record) => record.request_index(),
        }
    }
    /// Borrow the output without granting mutation or native standing.
    pub fn value(&self) -> &TerminalValue {
        match &self.output {
            Record::Original(original) => original
                .original_value()
                .expect("only an actual backend result retains its original row"),
            Record::Native(record) => record.value(),
            Record::Supplied(record) => record.value(),
        }
    }
    /// Read a genuinely native row for the higher output codec.
    pub fn native(&self) -> Option<&TerminalRecord> {
        match &self.output {
            Record::Native(record)
            | Record::Original(StepRecordResult {
                source: Source::Native(record),
            }) => Some(&**record),
            Record::Original(_) | Record::Supplied(_) => None,
        }
    }
    /// Read a supplied row only as its observational storage type.
    pub fn supplied(&self) -> Option<&fsl_replay_base::proof_result::TerminalRecord> {
        match &self.output {
            Record::Supplied(record) => Some(&**record),
            Record::Original(StepRecordResult {
                source: Source::Supplied { entry, .. },
            }) => Some(&entry.record),
            Record::Original(_) | Record::Native(_) => None,
        }
    }
    pub(super) fn into_value(self) -> TerminalValue {
        match self.output {
            Record::Original(original) => match original.source {
                Source::Native(record) => (*record).into_value(),
                Source::Supplied { entry, .. } => entry.record.into_value(),
                Source::NoCandidate { .. } => {
                    unreachable!("an absent result has a generated unsupported row")
                }
            },
            Record::Native(record) => (*record).into_value(),
            Record::Supplied(record) => (*record).into_value(),
        }
    }
}

#[implements("FR-146-AC-3", "FR-146-AC-8")]
fn emitted_part(request: &RequirementItem) -> Option<QueryPart> {
    if request.kind() != Capability::OperationContract
        || request.occurrence().origin().role().as_str()
            != CheckedOccurrenceRole::Generated.as_wire()
    {
        return None;
    }
    Some(match request.occurrence().origin().ordinal() {
        0 => QueryPart::Base,
        ordinal => QueryPart::Step {
            row: Some(ordinal - 1),
        },
    })
}

/// Pure effective decisions; original causes and their handles stay outside
/// the checking entry in StepRecordResult.
#[derive(Clone, Copy, Debug)]
pub(super) enum EffectiveStepDecision {
    NoCandidate,
    Holds,
    RetainedProof(Certification),
    Counterexample,
    Other { label: ItemLabel },
}

/// Read-only projection of an actual issued result or supplied route attempt.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::model_check::step_safety::StepRecordVerdict;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
/// fn caller_holds() { let _ = StepRecordVerdict::Holds; }
/// ```
pub struct StepRecordVerdict<'a> {
    pub(super) occurrence: &'a OccurrenceKey,
    pub(super) kind: Capability,
    pub(super) part: &'a QueryPart,
    pub(super) decision: EffectiveStepDecision,
    pub(super) context: Option<&'a TransferContextInput>,
    pub(super) matches_original: bool,
    pub(super) supplied: bool,
}

/// One hypothesis row's original verdict, read against the request it
/// answers.
pub struct HypothesisVerdict<'a> {
    pub(super) occurrence: &'a OccurrenceKey,
    pub(super) label: ItemLabel,
    pub(super) certification: Option<Certification>,
    pub(super) context: &'a TransferContextInput,
    pub(super) matches_original: bool,
}

impl StepRecordVerdict<'_> {
    #[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8", "FR-1030-AC-13")]
    pub(super) fn bound_to(
        &self,
        request: &fsl_replay_certificate_check::certificate::smt::RefinementSmtRequest<'_>,
        read: Option<&fsl_package::AdmittedPackageRead<'_>>,
    ) -> bool {
        if !self.matches_original {
            return false;
        }
        let Some(context) = self.context else {
            return self.supplied || matches!(self.decision, EffectiveStepDecision::NoCandidate);
        };
        context.contract.as_ref().is_some_and(|selected| {
            selected.claim() == self.occurrence
                && selected.form()
                    == fsl_replay_base::proof_result::claim_forms::ContractForm::Simulation
                && match (selected.subject(), self.part) {
                    (ContractSubject::Simulation { row: None }, QueryPart::Base) => true,
                    (
                        ContractSubject::Simulation { row: Some(actual) },
                        QueryPart::Step {
                            row: Some(expected),
                        },
                    ) => u64::try_from(*actual).ok() == Some(*expected),
                    _ => false,
                }
        }) && context.abstract_initial() == Some(request.abstract_.initial.as_slice())
            && bound_subject(context, request, read)
    }
}

impl HypothesisVerdict<'_> {
    #[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8", "FR-1030-AC-13")]
    pub(super) fn bound_to(
        &self,
        request: &fsl_replay_certificate_check::certificate::smt::RefinementSmtRequest<'_>,
        read: Option<&fsl_package::AdmittedPackageRead<'_>>,
    ) -> bool {
        let Some(original) = request
            .package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| {
                clause.identity() == self.occurrence.node()
                    && clause.claim() == self.occurrence.origin()
                    && clause.kind()
                        == filament_semantic_value::temporal::StateClauseKind::Invariant
            })
        else {
            return false;
        };
        self.matches_original
            && bound_subject(self.context, request, read)
            && self.context.contract.as_ref().is_some_and(|selected| {
                selected.claim() == self.occurrence
                    && selected.form()
                        == fsl_replay_base::proof_result::claim_forms::ContractForm::Invariant
                    && matches!(selected.subject(), ContractSubject::Invariant { clause, context }
                        if clause == original.identity() && context == original.context())
            })
    }
}

/// Compare the admitted stored selection; unrelated documents do not enter
/// this item's binding, and absent selected snapshots never compare equal.
#[implements("FR-289-AC-3", "FR-146-AC-8", "FR-1030-AC-13")]
fn bound_subject(
    context: &TransferContextInput,
    request: &fsl_replay_certificate_check::certificate::smt::RefinementSmtRequest<'_>,
    read: Option<&fsl_package::AdmittedPackageRead<'_>>,
) -> bool {
    use fsl_replay_base::proof_result::transfer_context::TransferOwner;
    let owner = match context.owner() {
        TransferOwner::Source(graph) => {
            std::sync::Arc::ptr_eq(graph, &request.package.shared_graph())
        }
        TransferOwner::Admitted { binding, .. } => read.is_some_and(|read| {
            std::sync::Arc::ptr_eq(
                &read.source().shared_graph(),
                &request.package.shared_graph(),
            ) && read.admitted().retains(binding)
        }),
    };
    owner
        && context.kind == Capability::OperationContract
        && !context.stutter_closure()
        && context.initial() == request.concrete.initial
        && context.universe_selectors() == request.concrete.universe_selectors
        && context.universes() == request.concrete.universes
        && context
            .initial()
            .iter()
            .chain(context.universe_selectors())
            .all(|document| {
                match (
                    context.documents().get(document),
                    request.concrete.snapshots.get(document),
                ) {
                    (Some(original), Some(selected)) => original == selected.as_slice(),
                    _ => false,
                }
            })
        && context
            .abstract_initial()
            .into_iter()
            .flatten()
            .all(|document| {
                match (
                    context.documents().get(document),
                    request.abstract_.snapshots.get(document),
                ) {
                    (Some(original), Some(selected)) => original == selected.as_slice(),
                    _ => false,
                }
            })
}

#[implements("FR-289-AC-3", "FR-146-AC-3", "FR-146-AC-8")]
pub(super) fn hypothesis(record: &TerminalRecord) -> Option<HypothesisVerdict<'_>> {
    let context = record.transfer_context()?;
    if context.kind != Capability::OperationContract
        || context.contract_query.is_some()
        || !context.matches_value(record.value())
        || !context.contract.as_ref().is_some_and(|selected| {
            selected.claim() == context.claim()
                && matches!(selected.subject(), ContractSubject::Invariant { .. })
        })
    {
        return None;
    }
    Some(HypothesisVerdict {
        occurrence: context.claim(),
        label: ItemLabel::of(record.value()),
        certification: record.value().certification(),
        context,
        matches_original: context.matches_value(record.value()),
    })
}

fn effective(value: &TerminalValue) -> Option<EffectiveStepDecision> {
    if matches!(value.native_value(), TerminalValue::ProofView(_)) {
        return value
            .certification()
            .map(EffectiveStepDecision::RetainedProof);
    }
    Some(match value.native_value() {
        TerminalValue::Proved { .. } => EffectiveStepDecision::Holds,
        TerminalValue::Refuted => EffectiveStepDecision::Counterexample,
        TerminalValue::Inconclusive(_)
        | TerminalValue::Incomplete(_)
        | TerminalValue::IncompleteShared(_)
        | TerminalValue::Unsupported(_)
        | TerminalValue::Failed
        | TerminalValue::SpillStorageFailed(_)
        | TerminalValue::ToolFailed(_) => EffectiveStepDecision::Other {
            label: ItemLabel::of(value),
        },
        TerminalValue::Tested
        | TerminalValue::Measured(_)
        | TerminalValue::Computed(_)
        | TerminalValue::CheckedStationary { .. }
        | TerminalValue::Declined { .. } => return None,
        TerminalValue::Shared(_) | TerminalValue::ProofView(_) => {
            unreachable!("native views are resolved")
        }
    })
}
