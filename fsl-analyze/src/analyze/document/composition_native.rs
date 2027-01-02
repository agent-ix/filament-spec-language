// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1044 "Native assume-guarantee settlement": an acyclic
//! `assume-guarantee` composition item is settled by the in-process backend
//! `fsl-composition`, after its premise items and from their records, by
//! FSpec FR-176 rule AG-1, through the planner's [`settle_native`].
//!
//! Resolution has already answered the cycle step and the scope step over the
//! declaration alone; the planner answers the extent bounds and
//! makes the interface-mismatch, real-refutation and premise decisions. The
//! item's record carries no FSpec FR-243 basis member: its witness is the
//! `discharge` record written beside it, or the counterexample.

use std::collections::BTreeMap;

use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::planner::{
    read_premise_item, scope_of, settle_native, DocumentDigest, InterfaceMismatchWire,
    NativePremise, PlannerCause, PlannerDeclaration, PlannerResult, PlannerValue, RunBinding,
    SlotValue, NATIVE_COMPOSITION_BACKEND,
};
use fsl_replay::{
    CertificationPolicy, IncompleteCause, InconclusiveCause, ItemLabel, SettlementBasis,
    TerminalRecord, TerminalValue,
};

use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::composition_item::{self, Guarantee, ImplementationGuaranteePlan};
use super::{AnalyzeDocumentError, Echo};
use crate::analyze::{Counterexample, ItemCounterexample};

/// What the native settlement of one composition item reads.
pub(super) struct NativePlan {
    /// Original admitted query, moved here after its request echo is written.
    claim: Option<filament_semantic_value::provenance::OccurrenceKey>,
    /// The checked declaration's planner declaration.
    declaration: PlannerDeclaration,
    /// The content digests of the default subject's documents.
    documents: Vec<DocumentDigest>,
    /// Each `component-guarantee` slot and the premise item that fills it.
    premises: Vec<Guarantee>,
    /// The run's certification requirement (FR-1052).
    policy: CertificationPolicy,
    /// Each slot's guarantee as `Component::Clause`, which a scope answer
    /// names.
    names: Vec<Option<String>>,
}

impl NativePlan {
    /// The plan of `declaration` over the subject `documents`, whose slots'
    /// guarantees are `names`; the premise items and the policy are bound
    /// later in the run.
    pub(super) fn new(
        declaration: PlannerDeclaration,
        documents: Vec<DocumentDigest>,
        names: Vec<Option<String>>,
    ) -> Self {
        Self {
            claim: None,
            declaration,
            documents,
            names,
            premises: Vec::new(),
            policy: CertificationPolicy::default(),
        }
    }

    /// Keep the actual selected occurrence without copying its owned role.
    #[implements("FR-289-AC-3", "FR-1030-AC-13")]
    pub(super) fn bind_claim(&mut self, claim: filament_semantic_value::provenance::OccurrenceKey) {
        self.claim = Some(claim);
    }

    /// Bind the premise items, as `premise_items` numbered them.
    pub(super) fn bind_premises(&mut self, premises: Vec<Guarantee>) {
        self.premises = premises;
    }

    /// Bind the run's certification requirement.
    pub(super) fn bind_policy(&mut self, policy: CertificationPolicy) {
        self.policy = policy;
    }
}

/// Bind the run's certification requirement to every native composition plan
/// among `echoes`.
pub(super) fn bind_policies(
    mut echoes: BTreeMap<RequestIndex, Echo>,
    policy: CertificationPolicy,
) -> BTreeMap<RequestIndex, Echo> {
    for plan in echoes.values_mut().filter_map(|echo| echo.native.as_mut()) {
        plan.bind_policy(policy);
    }
    echoes
}

/// What the writer adds to a native composition item beside its record.
#[derive(Default)]
pub(super) struct NativeMembers {
    /// `discharge` and `conditional_on`, as the item carries them.
    pub members: Map<String, Value>,
    /// The claim name of the component guarantee whose counterexample the
    /// item carries: its `replay` target.
    pub replay: Option<String>,
    /// Whether the record is a `proved` one whose basis member the writer
    /// drops: its witness is the discharge record.
    pub without_basis: bool,
    /// The payload members of a planner-only cause, which the FR-621
    /// record writer leaves to the planner result.
    pub cause: Map<String, Value>,
    /// The FSpec FR-243 basis the planner gives the label (FSpec FR-489
    /// "Settlement"), which the item's `axes.settlement` states (FR-622): a
    /// composition rests on its premises' records and its discharge record,
    /// not on a closed scope of its own. `None` for a scope answer, whose
    /// disposition row already gives it.
    pub settlement: Option<SettlementBasis>,
}

impl NativeMembers {
    /// Write the members into the FR-621 `item`.
    #[implements("FR-1044-AC-2", "FR-1044-AC-18")]
    pub(super) fn write(&self, item: &mut Value) {
        if self.without_basis {
            if let Some(record) = item.get_mut("record").and_then(Value::as_object_mut) {
                record.remove("basis");
            }
        }
        if let Some(cause) = item
            .pointer_mut("/record/cause")
            .and_then(Value::as_object_mut)
        {
            cause.extend(self.cause.clone());
        }
        if let Some(members) = item.as_object_mut() {
            members.extend(self.members.clone());
        }
    }
}

/// Settle every native composition item of `echoes` in `records`, replacing
/// its placeholder, and return what the writer adds beside each. A premise
/// item's record is read and put back unchanged; a refuted composition's
/// counterexample is the deciding premise item's, written again at the
/// composition's index.
///
/// # Errors
///
/// [`AnalyzeDocumentError::Fault`] when a composition's record is missing or
/// the planner refuses its own declaration.
#[implements("FR-1044-AC-2", "FR-1044-AC-9", "FR-1044-AC-19", "FSpec-FR-489-AC-15")]
pub(super) fn settle_natives(
    records: &mut [TerminalRecord],
    counterexamples: &mut Vec<ItemCounterexample>,
    echoes: &BTreeMap<RequestIndex, Echo>,
    subject: Option<(
        fsl_replay_base::certificate::subject::vocabulary::SubjectPackage<'_>,
        &fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'_>,
    )>,
    exec: Option<&fsl_eval::context::EvalContext<'_>>,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<BTreeMap<RequestIndex, NativeMembers>, AnalyzeDocumentError> {
    let mut written = BTreeMap::new();
    for (index, echo) in echoes {
        let Some(plan) = echo.native.as_deref() else {
            continue;
        };
        let mut premises = BTreeMap::new();
        let mut positions = BTreeMap::new();
        let run = RunBinding {
            run: String::new(),
            documents: plan.documents.clone(),
        };
        for guarantee in &plan.premises {
            let slot =
                usize::try_from(guarantee.premise).map_err(|_| AnalyzeDocumentError::Fault)?;
            let Some(position) = position_of(records, guarantee.item) else {
                continue;
            };
            let request_index =
                u64::try_from(guarantee.item.get()).map_err(|_| AnalyzeDocumentError::Fault)?;
            let record = std::mem::replace(&mut records[position], placeholder(guarantee.item));
            let item = echoes
                .get(&guarantee.item)
                .and_then(|echo| read_premise_item(&echo.request).ok());
            let bounds = item
                .as_ref()
                .map(|item| item.bounds.clone())
                .unwrap_or_default();
            let subject = item
                .as_ref()
                .and_then(|premise| premise.key.temporal.as_ref())
                .map(|temporal| temporal.subject.clone());
            let mut native_premise = NativePremise::new(
                request_index,
                record,
                bounds,
                counterexample_entry(counterexamples, guarantee.item),
                subject,
            );
            if let Some(implementation) = &guarantee.implementation {
                native_premise = native_premise.requiring_settlement(
                    implementation.root.clone(),
                    implementation
                        .slots
                        .iter()
                        .map(|(slot, key, _)| (*slot, key.clone()))
                        .collect(),
                );
                if item
                    .as_ref()
                    .is_some_and(|item| item.key == implementation.root)
                {
                    native_premise = native_premise.with_item_key(implementation.root.clone());
                }
                let settlement = settle_implementation(
                    implementation,
                    request_index,
                    records,
                    counterexamples,
                    echoes,
                    &run,
                    plan.policy,
                )?;
                if let Some(settlement) = settlement {
                    native_premise = native_premise.with_settlement(settlement);
                }
            }
            premises.insert(slot, native_premise);
            positions.insert(slot, position);
        }
        let bounds: BTreeMap<usize, Vec<Value>> = premises
            .iter()
            .map(|(slot, premise)| (*slot, premise.bounds.clone()))
            .collect();
        let mut settlement =
            settle_native(plan.declaration.clone(), None, premises, run, plan.policy)
                .map_err(|_| AnalyzeDocumentError::Fault)?;
        let returned = settlement.take_records();
        let result = settlement.result();
        for (slot, record) in returned {
            let position = positions.get(&slot).ok_or(AnalyzeDocumentError::Fault)?;
            records[*position] = record;
        }
        let answer = scope_answered(result.value, result.cause.as_deref())
            .then(|| scope_of(&plan.declaration, &|slot| bounds.get(&slot).cloned()))
            .flatten();
        let (record, members) = match answer {
            Some(answer) => (
                composition_item::out_of_scope(*index, &plan.names, answer),
                NativeMembers::default(),
            ),
            None => {
                let deciding = deciding_record(&result, &plan.premises, records);
                native_record(
                    *index,
                    &result,
                    deciding,
                    counterexamples,
                    echoes,
                    subject.ok_or(AnalyzeDocumentError::Fault)?,
                    exec,
                    output,
                    plan,
                    records,
                )?
            }
        };
        let position = position_of(records, *index).ok_or(AnalyzeDocumentError::Fault)?;
        records[position] = record;
        written.insert(*index, members);
    }
    Ok(written)
}

/// Settle one component implementation guarantee with the same native
/// planner route used for its parent composition. Missing or wrong-key child
/// items remain unfilled, so the resulting receipt cannot satisfy the
/// parent's exact slot census.
fn settle_implementation(
    implementation: &ImplementationGuaranteePlan,
    request_index: u64,
    records: &mut [TerminalRecord],
    counterexamples: &[ItemCounterexample],
    echoes: &BTreeMap<RequestIndex, Echo>,
    run: &RunBinding,
    policy: CertificationPolicy,
) -> Result<Option<fsl_replay::planner::NativeSettlementReceipt>, AnalyzeDocumentError> {
    let mut premises = BTreeMap::new();
    let mut positions = BTreeMap::new();
    for (slot, expected_key, item_index) in &implementation.slots {
        let Some(position) = position_of(records, *item_index) else {
            continue;
        };
        let item = echoes
            .get(item_index)
            .and_then(|echo| read_premise_item(&echo.request).ok());
        let Some(item) = item.filter(|item| item.key == *expected_key) else {
            continue;
        };
        let record = std::mem::replace(&mut records[position], placeholder(*item_index));
        let subject = item
            .key
            .temporal
            .as_ref()
            .map(|temporal| temporal.subject.clone());
        let premise = NativePremise::new(
            u64::try_from(item_index.get()).map_err(|_| AnalyzeDocumentError::Fault)?,
            record,
            item.bounds,
            counterexample_entry(counterexamples, *item_index),
            subject,
        )
        .with_item_key(expected_key.clone());
        premises.insert(*slot, premise);
        positions.insert(*slot, position);
    }
    let mut settlement = settle_native(
        implementation.declaration.clone(),
        Some((request_index, implementation.root.clone())),
        premises,
        run.clone(),
        policy,
    )
    .map_err(|_| AnalyzeDocumentError::Fault)?;
    for (slot, record) in settlement.take_records() {
        let Some(position) = positions.get(&slot) else {
            return Err(AnalyzeDocumentError::Fault);
        };
        records[*position] = record;
    }
    Ok(Some(settlement))
}

/// Bind each discharge entry of the native composition items among `items`
/// (`native`'s indices) to the content digest of the canonical bytes of the
/// `certificate` its premise item carries, as that item is written, or null
/// when the premise item carries none (FR-1044-AC-18).
///
/// # Errors
///
/// [`AnalyzeDocumentError::Fault`] when a certificate has no canonical form.
#[implements("FR-1044-AC-18")]
pub(super) fn bind_certificates(
    items: &mut [Value],
    native: &BTreeMap<RequestIndex, NativeMembers>,
) -> Result<(), AnalyzeDocumentError> {
    let mut digests = BTreeMap::new();
    for item in items.iter() {
        let (Some(index), Some(certificate)) = (
            item.get("request_index").and_then(Value::as_u64),
            item.get("certificate")
                .filter(|certificate| !certificate.is_null()),
        ) else {
            continue;
        };
        let digest = fsl_replay::planner::canonical_digest(certificate)
            .map_err(|_| AnalyzeDocumentError::Fault)?;
        digests.insert(index, digest);
    }
    for item in items.iter_mut() {
        let index = item.get("request_index").and_then(Value::as_u64);
        if !native
            .keys()
            .any(|composition| u64::try_from(composition.get()).ok() == index)
        {
            continue;
        }
        let Some(entries) = item
            .pointer_mut("/discharge/discharges")
            .and_then(Value::as_array_mut)
        else {
            continue;
        };
        for entry in entries {
            let premise = entry
                .pointer("/premise/request_index")
                .and_then(Value::as_u64);
            entry["certificate"] = premise
                .and_then(|premise| digests.get(&premise))
                .map_or(Value::Null, |digest| json!(digest));
        }
    }
    Ok(())
}

fn position_of(records: &[TerminalRecord], index: RequestIndex) -> Option<usize> {
    records
        .iter()
        .position(|record| record.request_index() == index)
}

/// The record a native composition item holds until its premise items have
/// settled: a broken invariant if the run never replaces it.
pub(super) fn placeholder(index: RequestIndex) -> TerminalRecord {
    TerminalRecord::disposition_failed(
        index,
        filament_semantic_value::catalog::InternalFault::new(
            "composition-native",
            "settled-after-premises",
        )
        .catalog_code(),
    )
}

/// The FSpec FR-331 `counterexamples` entry of the premise item at `index`,
/// for a replayed temporal counterexample over the model subject: the only
/// counterexample the real-counterexample test reads.
fn counterexample_entry(
    counterexamples: &[ItemCounterexample],
    index: RequestIndex,
) -> Option<Value> {
    let found = counterexamples
        .iter()
        .find(|found| found.request_index == index)?;
    if !matches!(found.counterexample, Counterexample::Temporal { .. }) {
        return None;
    }
    let wire = found.wire.as_ref().ok()?;
    if wire.get("counterexample").is_some() {
        return Some(wire.clone());
    }
    Some(json!({
        "request_index": index.get(),
        "backend": found.backend.as_str(),
        "counterexample": wire,
    }))
}

/// Whether the planner settled the composition `unsupported` by a
/// diagnostic, as it answers a composition outside rule AG-1 (FSpec FR-176
/// "Scope"). Only the planner sees the premise items' extent bounds, so a
/// bounded peer proved over other bounds is answered after the premises
/// ran: the item then carries the disposition record resolution writes for
/// a scope answer, naming the deciding edge, and the premise records stay as
/// they settled.
#[implements("FR-1044-AC-17", "FSpec-FR-176-AC-9")]
fn scope_answered(value: PlannerValue, cause: Option<&PlannerCause>) -> bool {
    value == PlannerValue::Unsupported
        && matches!(
            cause,
            Some(PlannerCause::Unsupported {
                diagnostic: Some(_),
                ..
            })
        )
}

/// The premise record of the first slot, in slot order, that neither proved
/// nor was supplied, when the composition settled `unsupported` or
/// `incomplete` from it.
fn deciding_record<'r>(
    result: &PlannerResult,
    premises: &[Guarantee],
    records: &'r [TerminalRecord],
) -> Option<&'r TerminalRecord> {
    if !matches!(
        result.value,
        PlannerValue::Unsupported | PlannerValue::Incomplete
    ) {
        return None;
    }
    let slot = result.slots.iter().find(|outcome| {
        !matches!(
            outcome.value,
            SlotValue::Label(ItemLabel::Proved) | SlotValue::Supplied
        )
    })?;
    let premise = premises
        .iter()
        .find(|guarantee| usize::try_from(guarantee.premise).ok() == Some(slot.slot))?;
    records
        .iter()
        .find(|record| record.request_index() == premise.item)
}

/// The composition's own record and the members written beside it.
///
/// Its `settlement` is the planner's basis for the label, so a `proved`
/// composition settles `decisive-witness` as the FSpec FR-492 entry does.
#[ix_trace_rs::string_edge]
#[implements("FR-622-AC-5", "FSpec-FR-176-AC-8")]
fn native_record(
    index: RequestIndex,
    result: &PlannerResult,
    deciding: Option<&TerminalRecord>,
    counterexamples: &mut Vec<ItemCounterexample>,
    echoes: &BTreeMap<RequestIndex, Echo>,
    subject: (
        fsl_replay_base::certificate::subject::vocabulary::SubjectPackage<'_>,
        &fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'_>,
    ),
    exec: Option<&fsl_eval::context::EvalContext<'_>>,
    output: &mut fsl_foundation::budget::OutputAdmission,
    plan: &NativePlan,
    records: &[TerminalRecord],
) -> Result<(TerminalRecord, NativeMembers), AnalyzeDocumentError> {
    let backend = BackendId::new(NATIVE_COMPOSITION_BACKEND);
    let mut members = NativeMembers {
        members: Map::new(),
        replay: None,
        without_basis: false,
        cause: Map::new(),
        settlement: Some(result.value.basis()),
    };
    let claim = plan.claim.as_ref().ok_or(AnalyzeDocumentError::Fault)?;
    if result.mismatch.is_some() {
        let exec = exec.ok_or(AnalyzeDocumentError::Fault)?;
        use fsl_replay::settle::mismatch::{
            settle_package_declared_mismatch, settle_source_declared_mismatch,
            MismatchSettlementRefusal,
        };
        use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
        let issued = match subject.0 {
            SubjectPackage::Source { package, .. } => settle_source_declared_mismatch(
                index,
                backend.clone(),
                package,
                claim,
                exec.bounds(),
                exec.builder(),
            ),
            SubjectPackage::Package(input) => settle_package_declared_mismatch(
                index,
                backend.clone(),
                input.package(),
                claim,
                exec.bounds(),
                exec.builder(),
            ),
        };
        let (record, mismatch) = match issued {
            Ok(issued) => issued,
            Err(MismatchSettlementRefusal::Selection | MismatchSettlementRefusal::Witness) => {
                return Err(AnalyzeDocumentError::Fault)
            }
            Err(MismatchSettlementRefusal::Retention { original, failure }) => {
                return Err(super::super::AnalyzeRefusal::InterfaceMismatchRetention {
                    original,
                    failure,
                }
                .into())
            }
            Err(MismatchSettlementRefusal::Package(original)) => {
                return Err(super::super::AnalyzeRefusal::InterfaceMismatchPackage {
                    original,
                    denial: None,
                }
                .into())
            }
        };
        // A declared interface mismatch is built, not replayed, and carries
        // no discharge record.
        counterexamples.push(ItemCounterexample {
            request_index: index,
            backend: backend.clone(),
            wire: mismatch
                .to_wire()
                .map(|wire| {
                    json!({
                        "request_index": index.get(),
                        "backend": NATIVE_COMPOSITION_BACKEND,
                        "counterexample": wire,
                    })
                })
                .map_err(|_| fsl_replay::CounterexampleWireError::Unspelled("interface mismatch")),
            counterexample: Counterexample::InterfaceMismatch(Box::new(mismatch)),
        });
        return Ok((record, members));
    }
    let wire = result.to_wire().map_err(|_| AnalyzeDocumentError::Fault)?;
    for member in ["discharge", "conditional_on"] {
        if let Some(value) = wire.get(member) {
            let mut value = value.clone();
            if member == "discharge" {
                // The analyze request's digest is bound after the run.
                value["run"] = Value::Null;
            }
            members.members.insert(member.to_owned(), value);
        }
    }
    let record = match result.value {
        PlannerValue::Proved => {
            members.without_basis = true;
            let certification = result.certification.ok_or(AnalyzeDocumentError::Fault)?;
            TerminalRecord::proved_by_provider(index, backend, certification)
        }
        PlannerValue::Refuted => {
            let selected = result
                .counterexamples
                .as_ref()
                .and_then(|entry| entry.get("request_index"))
                .and_then(Value::as_u64)
                .and_then(|at| usize::try_from(at).ok())
                .map(RequestIndex::new)
                .ok_or(AnalyzeDocumentError::Fault)?;
            let row = records
                .iter()
                .find(|record| record.request_index() == selected)
                .ok_or(AnalyzeDocumentError::Fault)?;
            let slot = plan
                .premises
                .iter()
                .find(|premise| premise.item == selected)
                .and_then(|premise| usize::try_from(premise.premise).ok())
                .ok_or(AnalyzeDocumentError::Fault)?;
            let exec = exec.ok_or(AnalyzeDocumentError::Fault)?;
            let (record, premise) = match subject.0 {
                fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
                    package,
                    ..
                } => {
                    use fsl_replay::settle::composition::{
                        settle_source_component_refutation, ComponentRefutationRefusal,
                    };
                    match settle_source_component_refutation(
                        index,
                        backend.clone(),
                        package,
                        claim,
                        slot,
                        fsl_replay::settle::premise::PremiseDecision::native(row),
                        subject.1,
                        exec.bounds(),
                        exec.builder(),
                    ) {
                        Ok(issued) => issued,
                        Err(ComponentRefutationRefusal::Stopped(stop)) => {
                            return Err(super::stopped(exec, stop))
                        }
                        Err(original) => {
                            return Err(
                                super::super::AnalyzeRefusal::ComponentRefutation(original).into()
                            )
                        }
                    }
                }
                fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Package(
                    input,
                ) => {
                    use fsl_replay::settle::composition::{
                        settle_package_component_refutation, ComponentRefutationRefusal,
                    };
                    let issued = settle_package_component_refutation(
                        index,
                        backend.clone(),
                        input.package(),
                        claim,
                        slot,
                        fsl_replay::settle::premise::PremiseDecision::native(row),
                        subject.1,
                        exec.bounds(),
                        exec.builder(),
                    );
                    match issued {
                        Ok(issued) => issued,
                        Err(ComponentRefutationRefusal::Stopped(stop)) => {
                            return Err(super::stopped(exec, stop))
                        }
                        Err(ComponentRefutationRefusal::Package(original)) => {
                            return Err(super::super::AnalyzeRefusal::InterfaceMismatchPackage {
                                original,
                                denial: None,
                            }
                            .into());
                        }
                        Err(original) => {
                            return Err(
                                super::super::AnalyzeRefusal::ComponentRefutation(original).into()
                            )
                        }
                    }
                }
            };
            let found = counterexamples
                .iter()
                .find(|found| found.request_index == premise)
                .ok_or(AnalyzeDocumentError::Fault)?;
            let Counterexample::Temporal {
                counterexample,
                over,
            } = &found.counterexample
            else {
                return Err(AnalyzeDocumentError::Fault);
            };
            let copy = ItemCounterexample {
                request_index: index,
                backend: found.backend.clone(),
                counterexample: Counterexample::Temporal {
                    counterexample: Box::new(
                        counterexample
                            .copy_within(exec.bounds(), exec.builder())
                            .map_err(|stop| super::stopped(exec, stop))?,
                    ),
                    over: over.clone(),
                },
                wire: found.wire.clone().map(|mut wire| {
                    if let Some(at) = wire.get_mut("request_index") {
                        *at = json!(index.get());
                    }
                    wire
                }),
            };
            counterexamples.push(copy);
            members.replay = echoes.get(&premise).map(|echo| echo.claim_name.clone());
            record
        }
        PlannerValue::Inconclusive => {
            if let Some(cause) = wire.get("cause").and_then(Value::as_object) {
                members.cause.extend(
                    cause
                        .iter()
                        .filter(|(name, _)| matches!(name.as_str(), "premise" | "result"))
                        .map(|(name, value)| (name.clone(), value.clone())),
                );
            }
            let cause = match result.cause.as_deref() {
                Some(PlannerCause::Inconclusive(cause)) => copy_inconclusive(cause),
                _ => None,
            }
            .ok_or(AnalyzeDocumentError::Fault)?;
            TerminalRecord::inconclusive(index, backend, cause)
        }
        PlannerValue::Unsupported | PlannerValue::Incomplete => kept_cause(
            index,
            backend,
            deciding,
            exec.ok_or(AnalyzeDocumentError::Fault)?,
        )?,
    };
    Ok((record, members))
}

/// A planner-decided inconclusive cause, which the composition's record
/// carries as its own.
fn copy_inconclusive(cause: &InconclusiveCause) -> Option<InconclusiveCause> {
    match cause {
        InconclusiveCause::PremiseUnproved { premise, result } => {
            Some(InconclusiveCause::PremiseUnproved {
                premise: *premise,
                result: *result,
            })
        }
        InconclusiveCause::ProofNotCertified {
            basis: None,
            certification,
        } => Some(InconclusiveCause::ProofNotCertified {
            basis: None,
            certification: *certification,
        }),
        _ => None,
    }
}

/// The record of a composition decided by an `unsupported` or `incomplete`
/// premise: that premise's cause, under the composition's own index and
/// backend (FR-1044 "Native assume-guarantee settlement", step 5). A cause
/// this writer cannot restate settles `failed`, never another cause.
fn kept_cause(
    index: RequestIndex,
    backend: BackendId,
    record: Option<&TerminalRecord>,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<TerminalRecord, AnalyzeDocumentError> {
    let unrestated = || {
        TerminalRecord::disposition_failed(
            index,
            filament_semantic_value::catalog::InternalFault::new(
                "composition-native",
                "premise-cause-not-restated",
            )
            .catalog_code(),
        )
    };
    let Some(record) = record else {
        return Ok(unrestated());
    };
    match record.value() {
        TerminalValue::Unsupported(_) => match (record.diagnostic(), record.disposition_detail()) {
            (Some(diagnostic), detail) => Ok(TerminalRecord::disposition_unsupported_by(
                index,
                Some(backend),
                diagnostic,
                detail.cloned().unwrap_or_default(),
            )),
            (None, _) => return Ok(unrestated()),
        },
        TerminalValue::Incomplete(cause) => {
            let copied = match cause {
                IncompleteCause::ResourceExhausted => IncompleteCause::ResourceExhausted,
                IncompleteCause::TimedOut => IncompleteCause::TimedOut,
                IncompleteCause::Stopped { stop } => {
                    IncompleteCause::Stopped { stop: stop.clone() }
                }
                IncompleteCause::UnresolvedDynamics => IncompleteCause::UnresolvedDynamics,
                IncompleteCause::CertificateUnchecked => IncompleteCause::CertificateUnchecked,
                IncompleteCause::RouteUnavailableRegionMdp => {
                    IncompleteCause::RouteUnavailableRegionMdp
                }
                _ => return Ok(unrestated()),
            };
            Ok(TerminalRecord::incomplete(index, backend, copied))
        }
        _ => Ok(unrestated()),
    }
}

/// Bind each native composition item's `discharge.run` to the content digest
/// of the analyze request's canonical RFC 8785 bytes (FSpec FR-492
/// `discharge`, FR-1044 "The discharge record").
///
/// # Errors
///
/// [`AnalyzeDocumentError::Fault`] when `request` is not a JSON document.
#[implements("FR-1044-AC-18")]
pub(super) fn bind_run_digest(
    items: &mut [Value],
    request: &[u8],
) -> Result<(), AnalyzeDocumentError> {
    let native = |item: &Value| {
        item.get("record")
            .and_then(|record| record.get("backend"))
            .and_then(Value::as_str)
            == Some(NATIVE_COMPOSITION_BACKEND)
            && item.get("discharge").is_some()
    };
    // A run with no native composition item reads no request document.
    if !items.iter().any(native) {
        return Ok(());
    }
    let document: Value =
        serde_json::from_slice(request).map_err(|_| AnalyzeDocumentError::Fault)?;
    let digest = fsl_replay::planner::canonical_digest(&document)
        .map_err(|_| AnalyzeDocumentError::Fault)?;
    for item in items.iter_mut().filter(|item| native(item)) {
        item["discharge"]["run"] = json!({"digest": digest});
    }
    Ok(())
}

impl super::SettledRun {
    /// Bind the `discharge.run` member of each native composition item to the
    /// content digest of `request`, the analyze request document's bytes,
    /// in canonical RFC 8785 form (FR-1044-AC-18).
    ///
    /// # Errors
    ///
    /// [`AnalyzeDocumentError::Fault`] when the settled document has no item
    /// array or a native composition item requires a malformed request.
    #[implements("FR-1044-AC-18")]
    pub fn bind_run(&mut self, request: &[u8]) -> Result<(), AnalyzeDocumentError> {
        let items = self
            .document
            .get_mut("items")
            .and_then(Value::as_array_mut)
            .ok_or(AnalyzeDocumentError::Fault)?;
        bind_run_digest(items, request)
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::bind_run_digest;

    /// FR-1044-AC-18: `run.digest` is the content digest of the request's
    /// canonical bytes, whatever the order and spacing of its members, and
    /// only a native composition item is bound.
    #[trace("TC-3307", "FR-1044-AC-18")]
    #[test]
    fn the_run_digest_is_the_digest_of_the_canonical_request() {
        let mut items = vec![
            json!({"record": {"backend": "fsl-composition"}, "discharge": {"run": null}}),
            json!({"record": {"backend": "en-1"}, "discharge": {"run": null}}),
        ];
        let request = br#"{ "request": {"b": 1, "a": [2]}, "format": "native-analyze/1" }"#;
        bind_run_digest(&mut items, request).expect("a JSON request");
        let canonical = br#"{"format":"native-analyze/1","request":{"a":[2],"b":1}}"#;
        assert_eq!(
            items[0]["discharge"]["run"],
            json!({"digest": fsl_replay::planner::content_digest(canonical)})
        );
        assert_eq!(items[1]["discharge"]["run"], json!(null));
        assert!(bind_run_digest(&mut items, b"not json").is_err());
    }

    /// FR-1044-AC-17: a composition the planner settles `unsupported` by a
    /// diagnostic, after its premises ran, carries the scope answer's
    /// disposition record naming the deciding edge; any other planner
    /// outcome keeps its own record.
    #[trace("TC-3307", "FR-1044-AC-17", "FSpec-FR-176-AC-9")]
    #[test]
    fn a_planner_scope_answer_writes_the_edge_disposition_record() {
        use fsl_foundation::RequestIndex;
        use fsl_replay::planner::{PlannerCause, PlannerValue, ScopeAnswer, ScopeReason};
        use fsl_replay::{TerminalValue, UnavailabilityCause};

        use super::super::composition_item::out_of_scope;
        use super::scope_answered;

        let unsupported = |diagnostic| PlannerCause::Unsupported {
            cause: UnavailabilityCause::Disposition,
            diagnostic,
        };
        let diagnosed = unsupported(Some(json!({"code": "unsupported_projection"})));
        assert!(scope_answered(PlannerValue::Unsupported, Some(&diagnosed)));
        assert!(!scope_answered(
            PlannerValue::Unsupported,
            Some(&unsupported(None))
        ));
        assert!(!scope_answered(PlannerValue::Unsupported, None));
        assert!(!scope_answered(
            PlannerValue::Inconclusive,
            Some(&diagnosed)
        ));

        let names = [
            Some("PA::Bounded".to_owned()),
            Some("PC::Capped".to_owned()),
            None,
        ];
        let answer = ScopeAnswer {
            slot: 2,
            reason: ScopeReason::Extent,
            guarantee: 1,
            peer: Some(0),
        };
        let record = out_of_scope(RequestIndex::new(4), &names, answer);
        assert!(matches!(
            record.value(),
            TerminalValue::Unsupported(UnavailabilityCause::Disposition)
        ));
        assert!(record.settled_by_disposition());
        let code = record.diagnostic().expect("a diagnostic");
        assert_eq!(
            (code.code(), code.cause()),
            ("unsupported_projection", "unsupported-requested-capability")
        );
        let detail = record.disposition_detail().expect("a detail");
        assert_eq!(detail["kind"], "composition");
        assert_eq!(detail["form"], "assume-guarantee");
        assert_eq!(detail["slot"], 2);
        assert_eq!(detail["reason"], "extent");
        assert_eq!(detail["edge"], json!(["PC::Capped", "PA::Bounded"]));
        assert!(detail.get("guarantee").is_none());
    }
}
