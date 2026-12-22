// SPDX-License-Identifier: AGPL-3.0-or-later
//! `planner::settle` for an `assume-guarantee` composition (FSL FR-530,
//! FSpec FR-489 "Implication" and "Settlement", FR-492 "Slot outcome" and
//! "Interface mismatch"): discharge each premise slot from the guarantee
//! pool, the supplied scheduling constraints and the `discharges` records,
//! write the premise discharge record, and refute a composition whose
//! declared interface is absent or weaker than a premise needs.
//!
//! The planner decides exactly one entailment, FR-489 "Implication": a
//! supplied guarantee discharges a `rely` or `liveness-dependency` slot when
//! its request item has the slot's peer subject and clause, its claim
//! occurrence matches the source-derived peer item key, its result is
//! `proved`, and every constraint of its fairness set is implied by a
//! constraint the composition supplies. It never decides that a stronger or
//! different clause or occurrence discharges a premise, and a result that is
//! not `proved` (an `inconclusive` one included) discharges nothing. It
//! computes no fixed point: a composition whose dependency graph holds a cycle
//! has no planner declaration.

use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use super::ag1::{self, ComponentDischarge, RunRecord};
use super::declaration::{
    strength_implies, DerivedSlot, EnvSupplies, PlannerDeclaration, SlotBacking, SlotRole,
};
use super::key::{
    extent_class_spelling, ClaimKind, ExtentClass, FairnessKey, KeyWireError, TemporalItemKind,
};
use super::request::{Discharger, PremiseResult, SettlementRequest, SlotFill};
use super::settle::{
    decide, fairness_value, fold_certification, item_outcome, PlannerCause, PlannerResult,
    PlannerValue, SettleRefusal, SlotOutcome, SlotValue,
};
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::Certification;

/// The relation by which a discharger implies a premise (FSpec FR-489
/// "Outputs").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Relation {
    /// The slot's own item, or a supplied guarantee of the same subject and
    /// clause, is the premise.
    Identity,
    /// A supplied scheduling constraint implies the premise under FSpec
    /// FR-380.
    FairnessImplication,
    /// An environment record is the premise, listed as an assumption.
    Assumption,
}

impl Relation {
    /// The relation's wire spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Identity => "identity",
            Self::FairnessImplication => "fairness-implication",
            Self::Assumption => "assumption",
        }
    }
}

/// What discharged a slot.
#[derive(Clone, Debug)]
pub enum DischargeSource {
    /// The slot's own premise result (`component-guarantee`).
    OwnResult,
    /// The supplied guarantee at this index of the request's pool.
    Pool(usize),
    /// The peer's own `component-guarantee` slot, with no equal pool entry.
    Peer,
    /// A supplied scheduling constraint of the composition.
    Supplied(FairnessConstraint),
    /// The filled environment record of this name.
    Environment(String),
}

/// One discharged slot of the premise discharge record.
#[derive(Clone, Debug)]
pub struct DischargeEntry {
    /// The slot index.
    pub slot: usize,
    /// The slot's role.
    pub role: SlotRole,
    /// What discharged it.
    pub source: DischargeSource,
    /// The subject the discharger names, in the canonical text of the
    /// request item's `subject` member, when it has one.
    pub(super) subject: Option<String>,
    /// The relation by which the discharger implies the premise.
    pub relation: Relation,
    /// The discharger's certification (FSpec FR-354).
    pub(super) certification: Option<Certification>,
    /// The discharger's extent classification.
    pub(super) extent: Option<ExtentClass>,
    /// A `bounded` extent's bounds, as written.
    pub(super) bounds: Vec<Value>,
    /// The peer's own `component-guarantee` slot that discharges a `rely` or
    /// `liveness-dependency` slot (FSpec FR-176 AG-1 condition 3).
    pub peer_slot: Option<usize>,
    /// The members of a `component-guarantee` entry.
    pub(super) component: Option<ComponentDischarge>,
}

/// FSpec FR-489's premise discharge record: one entry per discharged slot, in
/// slot order. An undischarged slot has no entry; its outcome is in the
/// planner result's slots.
#[derive(Clone, Debug, Default)]
pub struct DischargeRecord {
    /// The entries.
    pub entries: Vec<DischargeEntry>,
    /// Exact selected profile for a cyclic fixed-point composition.
    pub composition_profile: Option<DefinitionRef>,
    /// Every synchronous fixed-point round, when selected by the source.
    pub iterations: Vec<FixedPointRecord>,
    /// The run members of an `assume-guarantee` record.
    pub(super) run: Option<RunRecord>,
}

/// One checked fixed-point round written into the composition discharge.
#[derive(Clone, Debug)]
pub struct FixedPointRecord {
    /// The zero-based SCC group marker.
    pub scc: usize,
    /// Whether this group is cyclic or an acyclic singleton.
    pub kind: &'static str,
    /// The group's component-guarantee slots.
    pub component_guarantees: Vec<usize>,
    /// The local rounds, each with one exact result per component guarantee.
    pub rounds: Vec<FixedPointRoundRecord>,
}

/// One fixed-point round or acyclic singleton result group.
#[derive(Clone, Debug)]
pub struct FixedPointRoundRecord {
    /// The zero-based round number within the SCC.
    pub round: usize,
    /// The SCC-local proved slots before this round.
    pub assumptions: Vec<usize>,
    /// Exact group, slot, request and result evidence.
    pub results: Vec<FixedPointResultRecord>,
}

/// One checked result, explicitly bound to its SCC and slot.
#[derive(Clone, Debug)]
pub struct FixedPointResultRecord {
    /// The SCC group marker.
    pub scc: usize,
    /// The component-guarantee slot.
    pub slot: usize,
    /// The exact request/result pair.
    pub pair: Value,
}

struct SettlementWork<'a> {
    context: Option<&'a super::accounting::AccountingContext>,
}

impl SettlementWork<'_> {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn poll(&mut self) -> Result<(), SettleRefusal> {
        if let Some(context) = self.context {
            context.poll()?;
        }
        Ok(())
    }
}

/// The parts of a fairness constraint FSpec FR-380 compares.
struct Parts {
    kind: FairnessKind,
    granularity: FairnessGranularity,
    operation: Value,
}

impl Parts {
    /// The parts of `key`, or `None` for a spelling FR-362 does not give.
    fn of(key: &FairnessKey) -> Option<Self> {
        Self::of_value(&key.to_value().ok()?)
    }

    /// The parts of a written constraint `{kind, operation, granularity}`.
    #[ix_trace_rs::string_edge]
    fn of_value(value: &Value) -> Option<Self> {
        let kind = match value.get("kind")?.as_str()? {
            "weak" => FairnessKind::Weak,
            "strong" => FairnessKind::Strong,
            _ => return None,
        };
        let granularity = match value.get("granularity")?.as_str()? {
            "whole" => FairnessGranularity::Whole,
            "each" => FairnessGranularity::Each,
            _ => return None,
        };
        Some(Self {
            kind,
            granularity,
            operation: value.get("operation")?.clone(),
        })
    }

    /// FSpec FR-380 "Fairness implication": the same operation, then the
    /// kind and granularity rule.
    #[implements("FSpec-FR-362-AC-9")]
    fn implies(&self, needed: &Self) -> bool {
        self.operation == needed.operation
            && strength_implies(
                (self.kind, self.granularity),
                (needed.kind, needed.granularity),
            )
    }
}

/// The parts of the conclusion fairness: every `supplies` constraint, then
/// every environment scheduling constraint (FSpec FR-176 "Fairness").
#[implements("FSpec-FR-489-AC-19")]
fn conclusion_parts(
    declaration: &PlannerDeclaration,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<Vec<Parts>, ConclusionPartsRefusal> {
    let environment = declaration
        .environment
        .iter()
        .filter_map(|member| match &member.supplies {
            EnvSupplies::Fairness(premise) => Some(&premise.constraint),
            EnvSupplies::Assumption(_) => None,
        });
    let mut parts = Vec::new();
    for constraint in declaration.supplies.iter().chain(environment) {
        if let Some(context) = context {
            context.poll().map_err(ConclusionPartsRefusal::Request)?;
        }
        parts.extend(Parts::of(
            &FairnessKey::of(constraint).map_err(ConclusionPartsRefusal::Key)?,
        ));
    }
    Ok(parts)
}

pub(super) enum ConclusionPartsRefusal {
    Key(KeyWireError),
    Request(super::RequestRefusal),
}

impl From<ConclusionPartsRefusal> for super::RequestRefusal {
    fn from(refusal: ConclusionPartsRefusal) -> Self {
        match refusal {
            ConclusionPartsRefusal::Request(refusal) => refusal,
            ConclusionPartsRefusal::Key(_) => Self::Invalid(super::json::Fault::invalid(
                "/declaration/fairness".to_owned(),
            )),
        }
    }
}

/// What one slot settled to.
struct Settled {
    outcome: SlotOutcome,
    entry: Option<DischargeEntry>,
}

struct Composition<'a> {
    declaration: &'a PlannerDeclaration,
    request: &'a SettlementRequest,
    /// The parts of the composition's `supplies`, in declaration order.
    supplies: Vec<Parts>,
}

/// Select the guarantee pool entry the admitted request's existing FR-489
/// discharge rule chooses for one slot, without settling the composition.
#[implements("FSpec-FR-492-AC-21", "FSpec-FR-176-AC-8")]
pub(super) fn selected_guarantee(
    request: &SettlementRequest,
    slot: usize,
) -> Result<Option<usize>, SettleRefusal> {
    let declaration = &request.declaration;
    let Some(derived) = declaration.slots.get(slot) else {
        return Ok(None);
    };
    if !matches!(derived.role, SlotRole::Rely | SlotRole::LivenessDependency) {
        return Ok(None);
    }
    let supplies =
        conclusion_parts(declaration, request.context.as_ref()).map_err(|error| match error {
            ConclusionPartsRefusal::Key(error) => SettleRefusal::Constraint(error),
            ConclusionPartsRefusal::Request(error) => SettleRefusal::from(error),
        })?;
    let composition = Composition {
        declaration,
        request,
        supplies,
    };
    // Under AG-1 the peer's own slot result discharges the slot, and the pool
    // entry selected is the one equal to it.
    if let Some(peer) = ag1::peer_slot(declaration, slot).filter(|_| !declaration.cyclic) {
        return Ok(composition
            .own_peer_result(derived, peer, request.context.as_ref())?
            .map(|own| composition.pool_entry_equal_to(slot, own, request.context.as_ref()))
            .transpose()?
            .flatten());
    }
    let named = composition.named_pool_candidates(slot, request.context.as_ref())?;
    for index in named
        .iter()
        .copied()
        .chain((0..request.guarantees.len()).filter(|index| !named.contains(index)))
    {
        if let Some(context) = request.context.as_ref() {
            context.poll()?;
        }
        let Some(guarantee) = request.guarantees.get(index) else {
            continue;
        };
        if composition.discharges(derived, guarantee, request.context.as_ref())? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

/// Settle an `assume-guarantee` composition from its admitted request.
#[implements("FR-530-AC-12", "FR-530-AC-13")]
#[implements("FSpec-FR-492-AC-20")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
pub(super) fn settle_composition(
    declaration: &PlannerDeclaration,
    request: &SettlementRequest,
) -> Result<PlannerResult, SettleRefusal> {
    if declaration.rule.as_deref() != Some("assume-guarantee") {
        return Err(SettleRefusal::UnsupportedRule);
    }
    request.account_buffer::<Parts>(declaration.supplies.len())?;
    request.account_buffer::<DischargeEntry>(declaration.slots.len())?;
    let supplies =
        conclusion_parts(declaration, request.context.as_ref()).map_err(|error| match error {
            ConclusionPartsRefusal::Key(error) => SettleRefusal::Constraint(error),
            ConclusionPartsRefusal::Request(error) => SettleRefusal::from(error),
        })?;
    if declaration.cyclic {
        return settle_fixed_point(declaration, request, supplies);
    }
    let bounds = |slot| request_bounds(declaration, request, slot);
    if let Some((slot, reason)) = ag1::scope_answer(declaration, &bounds) {
        return Ok(PlannerResult {
            item: (declaration.role, declaration.node.clone()),
            request: request.result_request()?,
            value: PlannerValue::Unsupported,
            cause: Some(
                PlannerCause::Unsupported {
                    cause: fsl_replay_base::proof_result::UnavailabilityCause::Disposition,
                    diagnostic: Some(ag1::scope_diagnostic(slot, reason)),
                }
                .into(),
            ),
            certification: None,
            slots: Vec::new(),
            conclusion: None,
            discharge: None,
            mismatch: None,
            counterexamples: None,
        });
    }
    let composition = Composition {
        declaration,
        request,
        supplies,
    };
    let mut meter = SettlementWork {
        context: request.context.as_ref(),
    };
    let mut slots = Vec::with_capacity(declaration.slots.len());
    let mut entries = Vec::new();
    for (index, derived) in declaration.slots.iter().enumerate() {
        match composition.settle_slot(index, derived, &mut meter) {
            Ok(Settled { outcome, entry }) => {
                slots.push(outcome);
                entries.extend(entry);
            }
            Err(error) => return Err(error),
        }
    }
    let item = (declaration.role, declaration.node.clone());
    let discharge = Some(DischargeRecord {
        entries,
        composition_profile: None,
        iterations: Vec::new(),
        run: Some(composition.run_record(&mut meter)?),
    });
    if let Some(mismatch) = declaration.mismatch.clone() {
        return Ok(PlannerResult {
            item,
            request: request.result_request()?,
            value: PlannerValue::Refuted,
            cause: None,
            certification: None,
            slots,
            conclusion: None,
            discharge,
            mismatch: Some(mismatch),
            counterexamples: None,
        });
    }
    // FSpec FR-176 "Failed component check" decides before the first-slot
    // rule: a real component refutation refutes the composition.
    let counterexamples = composition.real_refutation(&mut meter)?;
    let (value, cause) = match counterexamples {
        Some(_) => (PlannerValue::Refuted, None),
        None => decide(&slots),
    };
    let certification = (value == PlannerValue::Proved).then(|| capped(fold_certification(&slots)));
    Ok(PlannerResult {
        item,
        request: request.result_request()?,
        value,
        cause,
        certification,
        slots,
        conclusion: None,
        discharge,
        mismatch: None,
        counterexamples,
    })
}

/// The extent bounds of the request item of the `component-guarantee` slot
/// `slot`: the declaration's original effective request when it holds one,
/// else the item of the result the request fills the slot with; `None` for
/// an unfilled slot.
#[implements("FSpec-FR-176-AC-9")]
fn request_bounds(
    declaration: &PlannerDeclaration,
    request: &SettlementRequest,
    slot: usize,
) -> Option<Vec<Value>> {
    if let Some(original) = declaration.original_requests.get(&slot) {
        return super::read_premise_item(original)
            .ok()
            .map(|item| item.bounds);
    }
    match request.slots.get(slot).map(|filled| &filled.fill) {
        Some(SlotFill::Result(result)) => Some(result.item.bounds.clone()),
        _ => None,
    }
}

/// FSpec FR-489 "Certification of the composition": no checker re-derives
/// the discharge record, so the planner's own fold is at most `uncertified`,
/// or `trusted` when a deciding premise is `trusted`.
#[implements("FSpec-FR-489-AC-18", "FSpec-FR-492-AC-26")]
fn capped(certification: Certification) -> Certification {
    match certification {
        Certification::Certified => Certification::Uncertified,
        other => other,
    }
}

#[implements("FR-530-AC-12", "FR-530-AC-13")]
#[implements("FSpec-FR-492-AC-20")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn settle_fixed_point(
    declaration: &PlannerDeclaration,
    request: &SettlementRequest,
    supplies: Vec<Parts>,
) -> Result<PlannerResult, SettleRefusal> {
    let composition = Composition {
        declaration,
        request,
        supplies,
    };
    let mut meter = SettlementWork {
        context: request.context.as_ref(),
    };
    let item = (declaration.role, declaration.node.clone());
    let mut slots = Vec::with_capacity(declaration.slots.len());
    let mut entries = Vec::new();
    for (index, derived) in declaration.slots.iter().enumerate() {
        match composition.settle_slot(index, derived, &mut meter) {
            Ok(Settled { outcome, entry }) => {
                slots.push(outcome);
                entries.extend(entry);
            }
            Err(error) => return Err(error),
        }
    }
    let Some(groups) = request.fixed_point.as_ref() else {
        return Err(SettleRefusal::Mismatch);
    };
    let mismatch = declaration.mismatch.clone();
    if mismatch.is_some() {
        return Ok(PlannerResult {
            item,
            request: request.result_request()?,
            value: PlannerValue::Refuted,
            cause: None,
            certification: None,
            slots,
            conclusion: None,
            discharge: Some(DischargeRecord {
                entries,
                composition_profile: declaration.composition_profile.clone(),
                iterations: Vec::new(),
                run: None,
            }),
            mismatch,
            counterexamples: None,
        });
    }

    let mut iteration_records = Vec::new();
    let mut terminal_outcome: Option<(PlannerValue, Option<std::sync::Arc<PlannerCause>>)> = None;
    let mut refutation = None;
    for group in groups {
        meter.poll()?;
        request.account_buffer::<usize>(group.component_guarantees.len())?;
        request.account_buffer::<FixedPointRoundRecord>(group.rounds.len())?;
        let mut group_record = FixedPointRecord {
            scc: group.scc,
            kind: if group.cyclic { "cyclic" } else { "acyclic" },
            component_guarantees: group.component_guarantees.clone(),
            rounds: Vec::with_capacity(group.rounds.len()),
        };
        let mut local_prior = std::collections::BTreeSet::new();
        let mut group_terminal = false;
        for round in &group.rounds {
            meter.poll()?;
            request.account_buffer::<FixedPointResultRecord>(round.results.len())?;
            request.account_buffer::<SlotOutcome>(round.results.len())?;
            request.account_buffer::<ItemLabel>(round.results.len())?;
            let mut result_records = Vec::with_capacity(round.results.len());
            let mut outcomes = Vec::with_capacity(round.results.len());
            let mut labels = Vec::with_capacity(round.results.len());
            for result_ref in &round.results {
                meter.poll()?;
                if result_ref.scc != group.scc {
                    return Err(SettleRefusal::Mismatch);
                }
                let Some(result) = request.guarantees.get(result_ref.pool_index) else {
                    return Err(SettleRefusal::Mismatch);
                };
                let Some(derived) = declaration.slots.get(result_ref.slot) else {
                    return Err(SettleRefusal::Mismatch);
                };
                if let Some(wire) = result.wire.as_ref() {
                    request.account_json(wire, "planner_round_copy")?;
                }
                let Some(wire) = result.wire.as_ref() else {
                    return Err(SettleRefusal::Mismatch);
                };
                let request_wire = wire
                    .get("request")
                    .cloned()
                    .ok_or(SettleRefusal::Mismatch)?;
                let result_wire = wire.get("result").cloned().ok_or(SettleRefusal::Mismatch)?;
                let outcome = item_outcome(
                    result_ref.slot,
                    derived,
                    result,
                    &std::collections::BTreeSet::new(),
                );
                labels.push(ItemLabel::of(result.record.value()));
                outcomes.push(outcome);
                result_records.push(FixedPointResultRecord {
                    scc: result_ref.scc,
                    slot: result_ref.slot,
                    pair: json!({
                        "request": request_wire,
                        "result": result_wire,
                        "counterexamples": wire.get("counterexamples"),
                    }),
                });
            }
            for (result_ref, outcome) in round.results.iter().zip(outcomes.iter()) {
                meter.poll()?;
                let Some(slot) = slots.get_mut(result_ref.slot) else {
                    return Err(SettleRefusal::Mismatch);
                };
                *slot = outcome.clone();
            }
            group_record.rounds.push(FixedPointRoundRecord {
                round: round.round,
                assumptions: round.assumptions.clone(),
                results: result_records,
            });

            refutation =
                round_refutation(request, &composition.supplies, round, &labels, &mut meter)?;
            if refutation.is_some() {
                terminal_outcome = Some((PlannerValue::Refuted, None));
                group_terminal = true;
                break;
            }
            let mut typed: Option<(usize, &ItemLabel)> = None;
            for (position, label) in labels.iter().enumerate() {
                meter.poll()?;
                if matches!(label, ItemLabel::Unsupported | ItemLabel::Incomplete)
                    && typed.is_none_or(|(previous, _)| {
                        round.results[position].slot < round.results[previous].slot
                    })
                {
                    typed = Some((position, label));
                }
            }
            if let Some((position, label)) = typed {
                let outcome = outcomes.get(position).ok_or(SettleRefusal::Mismatch)?;
                let value = if *label == ItemLabel::Unsupported {
                    PlannerValue::Unsupported
                } else {
                    PlannerValue::Incomplete
                };
                terminal_outcome = Some((value, outcome.cause.clone()));
                group_terminal = true;
                break;
            }
            if !group.cyclic {
                if labels.first() == Some(&ItemLabel::Proved) {
                    continue;
                }
                let outcome = outcomes.first().ok_or(SettleRefusal::Mismatch)?;
                let result = match outcome.value {
                    SlotValue::Label(label) => {
                        fsl_replay_base::proof_result::PremiseOutcome::Label(label)
                    }
                    SlotValue::Supplied | SlotValue::Absent => {
                        fsl_replay_base::proof_result::PremiseOutcome::Absent
                    }
                    SlotValue::Assumption => {
                        fsl_replay_base::proof_result::PremiseOutcome::Assumption
                    }
                };
                terminal_outcome = Some((
                    PlannerValue::Inconclusive,
                    Some(
                        PlannerCause::Inconclusive(
                            fsl_replay_base::proof_result::InconclusiveCause::PremiseUnproved {
                                premise: u64::try_from(
                                    round.results.first().ok_or(SettleRefusal::Mismatch)?.slot,
                                )
                                .unwrap_or(u64::MAX),
                                result,
                            },
                        )
                        .into(),
                    ),
                ));
                group_terminal = true;
                break;
            }
            let mut next = local_prior.clone();
            for (result_ref, label) in round.results.iter().zip(&labels) {
                meter.poll()?;
                if *label == ItemLabel::Proved {
                    next.insert(result_ref.slot);
                }
            }
            if next == local_prior {
                let mut complete = true;
                for slot in &group.component_guarantees {
                    meter.poll()?;
                    complete &= next.contains(slot);
                }
                if !complete {
                    let group_slots = group
                        .component_guarantees
                        .iter()
                        .copied()
                        .collect::<std::collections::BTreeSet<_>>();
                    let cycle_index = declaration
                        .cycle_guarantee_slots
                        .iter()
                        .position(|cycle| {
                            cycle
                                .iter()
                                .copied()
                                .collect::<std::collections::BTreeSet<_>>()
                                == group_slots
                        })
                        .ok_or(SettleRefusal::Mismatch)?;
                    let guarantees = declaration
                        .cycle_guarantees
                        .get(cycle_index)
                        .ok_or(SettleRefusal::Mismatch)?;
                    let diagnostic = json!({
                        "code": "unsupported_projection",
                        "cause": "unsupported-requested-capability",
                        "detail": {
                            "kind": "composition",
                            "form": "fixed-point",
                            "guarantees": guarantees,
                        }
                    });
                    terminal_outcome = Some((
                        PlannerValue::Unsupported,
                        Some(
                            PlannerCause::Unsupported {
                                cause:
                                    fsl_replay_base::proof_result::UnavailabilityCause::Disposition,
                                diagnostic: Some(diagnostic),
                            }
                            .into(),
                        ),
                    ));
                    group_terminal = true;
                }
                break;
            }
            local_prior = next;
        }
        if !group_record.rounds.is_empty() {
            iteration_records.push(group_record);
        }
        if group_terminal {
            break;
        }
    }
    let (value, cause) = terminal_outcome.unwrap_or_else(|| decide(&slots));
    let certification = (value == PlannerValue::Proved).then(|| capped(fold_certification(&slots)));
    Ok(PlannerResult {
        item,
        request: request.result_request()?,
        value,
        cause,
        certification,
        slots,
        conclusion: None,
        discharge: Some(DischargeRecord {
            entries,
            composition_profile: declaration.composition_profile.clone(),
            iterations: iteration_records,
            run: None,
        }),
        mismatch: None,
        counterexamples: refutation,
    })
}

/// FSpec FR-176 "Failed component check" over a `refuted` component result's
/// FR-331 `counterexamples` entry. The counterexample is real when it is an
/// FR-364 model-arm formula counterexample (a first-party result FSL writes
/// only after replay reproduced it on the slot's subject, which the scope
/// answer made the shared subject), it holds no closure stutter step, and it
/// is a bad prefix (a safety violation), a lasso looping on the terminal
/// stutter step, or a lasso whose own fairness set implies every
/// conclusion-fairness constraint. A counterexample named only by a
/// transcript, or of another arm or kind, is one this route cannot replay,
/// and so is not real.
#[implements(
    "FSpec-FR-176-AC-13",
    "FSpec-FR-492-AC-25",
    "FR-530-AC-21",
    "FR-1044-AC-9"
)]
fn real_counterexample(
    counterexamples: &Value,
    conclusion: &[Parts],
    context: Option<&super::accounting::AccountingContext>,
) -> Result<bool, super::RequestRefusal> {
    let Some(trace) = counterexamples.get("counterexample") else {
        return Ok(false);
    };
    let arm = |member: &str| trace.get(member).and_then(Value::as_str);
    if arm("trace") != Some("model") || arm("kind") != Some("formula") {
        return Ok(false);
    }
    let steps = |member: &str| trace.get(member).and_then(Value::as_array);
    let (Some(prefix), Some(lasso)) = (steps("prefix"), steps("loop")) else {
        return Ok(false);
    };
    let transition = |step: &Value| {
        step.get("transition")
            .and_then(|transition| transition.get("type"))
            .and_then(Value::as_str)
            .map(str::to_owned)
    };
    for step in prefix.iter().chain(lasso) {
        if let Some(context) = context {
            context.poll()?;
        }
        if transition(step).as_deref() == Some("closure-stutter") {
            return Ok(false);
        }
    }
    if lasso.is_empty()
        || lasso
            .iter()
            .all(|step| transition(step).as_deref() == Some("terminal-stutter"))
    {
        return Ok(true);
    }
    let mut fair = Vec::new();
    for value in trace
        .get("fairness")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
    {
        if let Some(context) = context {
            context.poll()?;
        }
        if let Some(parts) = Parts::of_value(value) {
            fair.push(parts);
        }
    }
    for needed in conclusion {
        let mut implied = false;
        for held in &fair {
            if let Some(context) = context {
                context.poll()?;
            }
            if held.implies(needed) {
                implied = true;
                break;
            }
        }
        if !implied {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The `counterexamples` entry of the lowest-slot `refuted` result of a
/// fixed-point round whose counterexample is real (FSpec FR-176 "Discharge
/// fixed point"); a refutation that is not real adds no guarantee.
#[implements("FR-530-AC-24", "FR-530-AC-13", "FSpec-FR-176-AC-14")]
fn round_refutation(
    request: &SettlementRequest,
    conclusion: &[Parts],
    round: &super::request::FixedPointRound,
    labels: &[ItemLabel],
    meter: &mut SettlementWork<'_>,
) -> Result<Option<Value>, SettleRefusal> {
    let mut selected: Option<(usize, Value)> = None;
    for (label, result) in labels.iter().zip(&round.results) {
        meter.poll()?;
        if *label != ItemLabel::Refuted {
            continue;
        }
        let Some(entry) = request
            .guarantees
            .get(result.pool_index)
            .and_then(|guarantee| guarantee.wire.as_ref())
            .and_then(|wire| wire.get("counterexamples"))
        else {
            continue;
        };
        if real_counterexample(entry, conclusion, meter.context).map_err(SettleRefusal::from)?
            && selected
                .as_ref()
                .is_none_or(|(slot, _): &(usize, Value)| result.slot < *slot)
        {
            selected = Some((result.slot, entry.clone()));
        }
    }
    Ok(selected.map(|(_, entry)| entry))
}

/// Whether an admitted fixed-point round holds a `refuted` result whose
/// counterexample is real, which ends its group; a refutation that is not
/// real lets the rounds continue (FSpec FR-176 "Discharge fixed point").
#[implements("FR-530-AC-24", "FSpec-FR-176-AC-14")]
pub(super) fn real_round(
    declaration: &PlannerDeclaration,
    round: Option<&super::request::FixedPointRound>,
    guarantees: &[PremiseResult],
    context: Option<&super::accounting::AccountingContext>,
) -> Result<bool, super::RequestRefusal> {
    let conclusion = conclusion_parts(declaration, context)?;
    for round in round {
        for result_ref in &round.results {
            if let Some(context) = context {
                context.poll()?;
            }
            let Some(result) = guarantees.get(result_ref.pool_index) else {
                continue;
            };
            if ItemLabel::of(result.record.value()) != ItemLabel::Refuted {
                continue;
            }
            if let Some(entry) = result
                .wire
                .as_ref()
                .and_then(|wire| wire.get("counterexamples"))
            {
                if real_counterexample(entry, &conclusion, context)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

impl Composition<'_> {
    /// The `counterexamples` entry of the lowest `component-guarantee` slot
    /// whose `refuted` result carries a real counterexample.
    #[implements("FSpec-FR-176-AC-13", "FR-530-AC-21", "FR-1044-AC-9")]
    fn real_refutation(
        &self,
        meter: &mut SettlementWork<'_>,
    ) -> Result<Option<Value>, SettleRefusal> {
        for (derived, slot) in self.declaration.slots.iter().zip(&self.request.slots) {
            meter.poll()?;
            let SlotFill::Result(result) = &slot.fill else {
                continue;
            };
            if derived.role != SlotRole::ComponentGuarantee
                || ItemLabel::of(result.record.value()) != ItemLabel::Refuted
            {
                continue;
            }
            let Some(entry) = result
                .wire
                .as_ref()
                .and_then(|wire| wire.get("counterexamples"))
            else {
                continue;
            };
            if real_counterexample(entry, &self.supplies, meter.context)
                .map_err(SettleRefusal::from)?
            {
                return Ok(Some(entry.clone()));
            }
        }
        Ok(None)
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn settle_slot(
        &self,
        index: usize,
        derived: &DerivedSlot,
        meter: &mut SettlementWork,
    ) -> Result<Settled, SettleRefusal> {
        meter.poll()?;
        if let SlotFill::Result(result) = &self.request.slots[index].fill {
            if let Some(wire) = &result.wire {
                if let Some(context) = meter.context {
                    context.json(wire, "planner_result_copy")?;
                }
            }
        }
        let fill = &self.request.slots[index].fill;
        let bare = |value, cause| SlotOutcome {
            slot: index,
            role: derived.role,
            value,
            certification: None,
            extent: None,
            bounds: Vec::new(),
            cause,
            source: derived.source.clone(),
            assumptions_used: None,
        };
        Ok(match (derived.role, &derived.backing, fill) {
            (SlotRole::ComponentGuarantee, SlotBacking::Item, SlotFill::Result(result)) => {
                self.own_result(index, derived, result)
            }
            (SlotRole::Rely | SlotRole::LivenessDependency, _, _) => {
                self.discharge_from_pool(index, derived, meter)?
            }
            (SlotRole::Fairness, _, _) => self.discharge_from_supplies(index, derived, meter)?,
            (
                SlotRole::Environment,
                SlotBacking::Environment { member: Some(_) },
                SlotFill::Record(record),
            ) => Settled {
                entry: Some(DischargeEntry {
                    slot: index,
                    role: derived.role,
                    source: DischargeSource::Environment(record.name.clone()),
                    subject: None,
                    relation: Relation::Assumption,
                    certification: None,
                    extent: None,
                    bounds: Vec::new(),
                    peer_slot: None,
                    component: None,
                }),
                outcome: bare(SlotValue::Supplied, None),
            },
            _ => Settled {
                outcome: bare(SlotValue::Absent, None),
                entry: None,
            },
        })
    }

    /// An item-backed slot settles as its own premise result does.
    /// A `component-guarantee` slot is filled by weakening: admission admits
    /// only a used set that is a subset of the key's `assumptions`, and the
    /// outcome and entry record it (FSpec FR-176 "Filling a slot by
    /// weakening").
    #[implements("FSpec-FR-492-AC-23", "FSpec-FR-176-AC-11")]
    fn own_result(&self, index: usize, derived: &DerivedSlot, result: &PremiseResult) -> Settled {
        let mut outcome = item_outcome(index, derived, result, &std::collections::BTreeSet::new());
        let proved = outcome.value == SlotValue::Label(ItemLabel::Proved);
        if proved {
            outcome.assumptions_used = Some(result.assumptions_used.clone());
        }
        let entry = proved.then(|| DischargeEntry {
            slot: index,
            role: derived.role,
            source: DischargeSource::OwnResult,
            subject: subject_of(result),
            relation: Relation::Identity,
            certification: outcome.certification,
            extent: outcome.extent,
            bounds: outcome.bounds.clone(),
            peer_slot: None,
            component: self.component(derived, result),
        });
        Settled { outcome, entry }
    }

    /// The `component-guarantee` members of a discharge entry (FSpec FR-489
    /// "Outputs").
    #[implements("FSpec-FR-489-AC-17", "FSpec-FR-492-AC-26")]
    fn component(
        &self,
        derived: &DerivedSlot,
        result: &PremiseResult,
    ) -> Option<ComponentDischarge> {
        let key = ag1::component_key(derived)?;
        let documents = key
            .temporal
            .as_ref()
            .map(|temporal| self.request.run.of_subject(&temporal.subject))
            .unwrap_or_default();
        let certificate = result
            .wire
            .as_ref()
            .and_then(|wire| wire.get("result"))
            .and_then(|entry| entry.get("certificate"))
            .and_then(|certificate| ag1::canonical_digest(certificate).ok());
        Some(ComponentDischarge {
            assumptions: key.assumptions.clone(),
            assumptions_used: result.assumptions_used.clone(),
            request_index: result.item.request_index,
            key: derived.key.to_wire().ok()?,
            documents,
            certificate,
        })
    }

    /// The run members of the discharge record (FSpec FR-489 "Outputs").
    #[implements("FSpec-FR-489-AC-17", "FSpec-FR-492-AC-26", "FSpec-FR-492-AC-28")]
    fn run_record(&self, meter: &mut SettlementWork<'_>) -> Result<RunRecord, SettleRefusal> {
        let mut environment = Vec::new();
        for slot in &self.request.slots {
            meter.poll()?;
            if let SlotFill::Record(record) = &slot.fill {
                environment.push(ag1::EnvironmentDigest {
                    name: record.name.clone(),
                    digest: ag1::canonical_digest(&super::settle::record_value(record)?)?,
                });
            }
        }
        Ok(RunRecord {
            run: self.request.run.run.clone(),
            order: ag1::topological_order(self.declaration),
            fairness: ag1::conclusion_fairness(self.declaration)?,
            environment,
        })
    }

    /// FSpec FR-176 AG-1 condition 3: a `rely` or `liveness-dependency` slot
    /// whose peer has its own `component-guarantee` slot is discharged by
    /// that slot's `proved` result; the pool entry equal to it, when there is
    /// one, is the selected `guarantee`.
    #[implements("FSpec-FR-176-AC-8", "FSpec-FR-492-AC-26")]
    fn discharge_from_peer(
        &self,
        index: usize,
        derived: &DerivedSlot,
        peer: usize,
        meter: &mut SettlementWork<'_>,
    ) -> Result<Settled, SettleRefusal> {
        let Some(own) = self.own_peer_result(derived, peer, meter.context)? else {
            return Ok(Settled {
                outcome: undischarged(index, derived, SlotValue::Absent),
                entry: None,
            });
        };
        let pool = self.pool_entry_equal_to(index, own, meter.context)?;
        let certification = Some(own.certification.unwrap_or(Certification::Uncertified));
        let extent = Some(own.item.key.extent);
        Ok(Settled {
            outcome: SlotOutcome {
                slot: index,
                role: derived.role,
                value: SlotValue::Label(ItemLabel::Proved),
                certification,
                extent,
                bounds: own.item.bounds.clone(),
                cause: None,
                source: derived.source.clone(),
                assumptions_used: None,
            },
            entry: Some(DischargeEntry {
                slot: index,
                role: derived.role,
                source: pool.map_or(DischargeSource::Peer, DischargeSource::Pool),
                subject: subject_of(own),
                relation: Relation::Identity,
                certification,
                extent,
                bounds: own.item.bounds.clone(),
                peer_slot: Some(peer),
                component: None,
            }),
        })
    }

    /// FSpec FR-489 "Implication" over the pool, the explicitly named
    /// entries first.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn discharge_from_pool(
        &self,
        index: usize,
        derived: &DerivedSlot,
        meter: &mut SettlementWork,
    ) -> Result<Settled, SettleRefusal> {
        if let Some(peer) =
            ag1::peer_slot(self.declaration, index).filter(|_| !self.declaration.cyclic)
        {
            meter.poll()?;
            return self.discharge_from_peer(index, derived, peer, meter);
        }
        let pool = &self.request.guarantees;
        let named = self.named_pool_candidates(index, meter.context)?;
        for at in named
            .iter()
            .copied()
            .chain((0..pool.len()).filter(|at| !named.contains(at)))
        {
            meter.poll()?;
            let entry = &pool[at];
            if let Some(context) = meter.context {
                if let Some(wire) = &entry.wire {
                    context.json(wire, "planner_pool_comparison")?;
                }
            }
            if !self.discharges(derived, entry, meter.context)? {
                continue;
            }
            let certification = Some(entry.certification.unwrap_or(Certification::Uncertified));
            let extent = Some(entry.item.key.extent);
            return Ok(Settled {
                outcome: SlotOutcome {
                    slot: index,
                    role: derived.role,
                    value: SlotValue::Label(ItemLabel::Proved),
                    certification,
                    extent,
                    bounds: entry.item.bounds.clone(),
                    cause: None,
                    source: derived.source.clone(),
                    assumptions_used: None,
                },
                entry: Some(DischargeEntry {
                    slot: index,
                    role: derived.role,
                    source: DischargeSource::Pool(at),
                    subject: subject_of(entry),
                    relation: Relation::Identity,
                    certification,
                    extent,
                    bounds: entry.item.bounds.clone(),
                    peer_slot: None,
                    component: None,
                }),
            });
        }
        // No pool entry discharges it: a filled environment record named as
        // its only discharger is an assumption, not a discharge.
        let mut assumed = false;
        for discharge in &self.request.discharges {
            meter.poll()?;
            assumed |=
                discharge.slot == index && matches!(discharge.by, Discharger::Environment(_));
        }
        let value = if assumed {
            SlotValue::Assumption
        } else {
            SlotValue::Absent
        };
        Ok(Settled {
            outcome: undischarged(index, derived, value),
            entry: None,
        })
    }

    /// Whether `entry` discharges the `rely` or `liveness-dependency` slot
    /// `derived` (FSpec FR-489 "Implication"). A result that is not `proved`
    /// discharges nothing.
    #[implements("FR-530-AC-2")]
    fn discharges(
        &self,
        derived: &DerivedSlot,
        entry: &PremiseResult,
        context: Option<&super::accounting::AccountingContext>,
    ) -> Result<bool, SettleRefusal> {
        let (Some(subject), Some(clause), Some(occurrence)) = (
            &derived.premise_subject,
            &derived.peer_clause,
            &derived.peer_occurrence,
        ) else {
            return Ok(false);
        };
        let Some(temporal) = &entry.item.key.temporal else {
            return Ok(false);
        };
        // FR-489 "Implication": FR-363 gives the guarantee the premise's form,
        // so a `rely` takes a safety `temporal-satisfaction` formula and a
        // `liveness-dependency` one over the stutter closure.
        if ItemLabel::of(entry.record.value()) != ItemLabel::Proved
            || temporal.subject != *subject
            || entry.item.key.claim.node() != clause
            || entry.item.key.claim != *occurrence
            || entry.item.key.kind != ClaimKind::TemporalSatisfaction
            || temporal.item_kind != TemporalItemKind::Formula
            || temporal.stutter_closure != (derived.role == SlotRole::LivenessDependency)
        {
            return Ok(false);
        }
        for key in &temporal.fairness {
            if let Some(context) = context {
                context.poll()?;
            }
            let Some(needed) = Parts::of(key) else {
                return Ok(false);
            };
            let mut implied = false;
            for supplied in &self.supplies {
                if let Some(context) = context {
                    context.poll()?;
                }
                if supplied.implies(&needed) {
                    implied = true;
                    break;
                }
            }
            if !implied {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The peer's own `component-guarantee` slot result, when it discharges
    /// `derived`.
    fn own_peer_result(
        &self,
        derived: &DerivedSlot,
        peer: usize,
        context: Option<&super::accounting::AccountingContext>,
    ) -> Result<Option<&PremiseResult>, SettleRefusal> {
        match self.request.slots.get(peer).map(|slot| &slot.fill) {
            Some(SlotFill::Result(result)) if self.discharges(derived, result, context)? => {
                Ok(Some(result))
            }
            _ => Ok(None),
        }
    }

    /// The pool entry whose wire equals `own`, entries named for `index` first.
    fn pool_entry_equal_to(
        &self,
        index: usize,
        own: &PremiseResult,
        context: Option<&super::accounting::AccountingContext>,
    ) -> Result<Option<usize>, SettleRefusal> {
        let named = self.named_pool_candidates(index, context)?;
        for at in named.into_iter().chain(0..self.request.guarantees.len()) {
            if let Some(context) = context {
                context.poll()?;
            }
            if self
                .request
                .guarantees
                .get(at)
                .is_some_and(|entry| entry.wire.is_some() && entry.wire == own.wire)
            {
                return Ok(Some(at));
            }
        }
        Ok(None)
    }

    fn named_pool_candidates(
        &self,
        index: usize,
        context: Option<&super::accounting::AccountingContext>,
    ) -> Result<Vec<usize>, SettleRefusal> {
        let mut candidates = Vec::new();
        for discharge in &self.request.discharges {
            if let Some(context) = context {
                context.poll()?;
            }
            if discharge.slot == index {
                if let Discharger::Guarantee(at) = discharge.by {
                    candidates.push(at);
                }
            }
        }
        Ok(candidates)
    }

    /// A `fairness` slot is discharged by a supplied constraint that implies
    /// it under FSpec FR-380.
    /// A filled environment record whose scheduling constraint implies
    /// `needed` (FSpec FR-176 "Fairness": environment scheduling constraints
    /// count as supplied).
    #[implements("FSpec-FR-492-AC-28")]
    fn environment_supplier(
        &self,
        needed: &Parts,
        meter: &mut SettlementWork<'_>,
    ) -> Result<Option<DischargeSource>, SettleRefusal> {
        for member in &self.declaration.environment {
            meter.poll()?;
            let EnvSupplies::Fairness(premise) = &member.supplies else {
                continue;
            };
            let mut filled = false;
            for slot in &self.request.slots {
                meter.poll()?;
                filled |=
                    matches!(&slot.fill, SlotFill::Record(record) if record.name == member.name);
                if filled {
                    break;
                }
            }
            let Some(parts) = FairnessKey::of(&premise.constraint)
                .ok()
                .and_then(|key| Parts::of(&key))
            else {
                continue;
            };
            if filled && parts.implies(needed) {
                return Ok(Some(DischargeSource::Environment(member.name.clone())));
            }
        }
        Ok(None)
    }

    fn discharge_from_supplies(
        &self,
        index: usize,
        derived: &DerivedSlot,
        meter: &mut SettlementWork<'_>,
    ) -> Result<Settled, SettleRefusal> {
        meter.poll()?;
        let needed = derived
            .constraint
            .as_ref()
            .and_then(|constraint| FairnessKey::of(constraint).ok())
            .and_then(|key| Parts::of(&key));
        let mut supplier = None;
        if let Some(needed) = &needed {
            for (constraint, parts) in self.declaration.supplies.iter().zip(&self.supplies) {
                meter.poll()?;
                if parts.implies(needed) {
                    supplier = Some(DischargeSource::Supplied(constraint.clone()));
                    break;
                }
            }
            if supplier.is_none() {
                supplier = self.environment_supplier(needed, meter)?;
            }
        }
        Ok(match supplier {
            Some(source) => Settled {
                outcome: SlotOutcome {
                    slot: index,
                    role: derived.role,
                    value: SlotValue::Label(ItemLabel::Proved),
                    certification: Some(Certification::Certified),
                    extent: Some(ExtentClass::Unbounded),
                    bounds: Vec::new(),
                    cause: None,
                    source: derived.source.clone(),
                    assumptions_used: None,
                },
                entry: Some(DischargeEntry {
                    slot: index,
                    role: derived.role,
                    source,
                    subject: None,
                    relation: Relation::FairnessImplication,
                    certification: Some(Certification::Certified),
                    extent: Some(ExtentClass::Unbounded),
                    bounds: Vec::new(),
                    peer_slot: None,
                    component: None,
                }),
            },
            None => Settled {
                outcome: undischarged(index, derived, SlotValue::Absent),
                entry: None,
            },
        })
    }
}

fn undischarged(index: usize, derived: &DerivedSlot, value: SlotValue) -> SlotOutcome {
    SlotOutcome {
        slot: index,
        role: derived.role,
        value,
        certification: None,
        extent: None,
        bounds: Vec::new(),
        cause: None,
        source: derived.source.clone(),
        assumptions_used: None,
    }
}

fn subject_of(result: &PremiseResult) -> Option<String> {
    result
        .item
        .key
        .temporal
        .as_ref()
        .map(|temporal| temporal.subject.clone())
}

// ---- Wire --------------------------------------------------------------

impl DischargeEntry {
    /// The entry as it is written in the premise discharge record.
    ///
    /// # Errors
    ///
    /// [`KeyWireError`] when a member cannot be written.
    pub fn to_wire(&self) -> Result<Value, KeyWireError> {
        let by = match &self.source {
            DischargeSource::OwnResult => json!({"slot": self.slot}),
            DischargeSource::Pool(at) => match self.peer_slot {
                Some(peer) => json!({"slot": peer, "guarantee": at}),
                None => json!({"guarantee": at}),
            },
            DischargeSource::Peer => json!({"slot": self.peer_slot}),
            DischargeSource::Supplied(constraint) => {
                json!({"supplies": fairness_value(constraint)?})
            }
            DischargeSource::Environment(name) => json!({"environment": name}),
        };
        let mut entry = Map::new();
        entry.insert("slot".to_owned(), json!(self.slot));
        entry.insert("role".to_owned(), json!(self.role.as_str()));
        entry.insert("by".to_owned(), by);
        if let Some(subject) = &self.subject {
            entry.insert(
                "subject".to_owned(),
                serde_json::from_str(subject).map_err(|_| KeyWireError)?,
            );
        }
        entry.insert("relation".to_owned(), json!(self.relation.as_str()));
        if let Some(certification) = self.certification {
            entry.insert("certification".to_owned(), json!(certification.as_str()));
        }
        if let Some(extent) = self.extent {
            entry.insert("extent".to_owned(), json!(extent_class_spelling(extent)));
            if extent == ExtentClass::Bounded {
                entry.insert("bounds".to_owned(), Value::Array(self.bounds.clone()));
            }
        }
        if let Some(component) = &self.component {
            component.write(&mut entry);
        }
        Ok(Value::Object(entry))
    }
}

impl DischargeRecord {
    /// FSpec FR-492 `conditional_on`: the environment records the record
    /// uses, when there is one.
    #[implements("FSpec-FR-492-AC-28", "FSpec-FR-489-AC-18")]
    pub(super) fn conditional_on(&self) -> Option<Value> {
        let run = self
            .run
            .as_ref()
            .filter(|run| !run.environment.is_empty())?;
        Some(Value::Array(
            run.environment
                .iter()
                .map(ag1::EnvironmentDigest::to_wire)
                .collect(),
        ))
    }

    /// FSpec FR-489's premise discharge record.
    ///
    /// # Errors
    ///
    /// [`KeyWireError`] when a member cannot be written.
    #[implements("FR-530-AC-12")]
    pub fn to_wire(&self) -> Result<Value, KeyWireError> {
        let entries: Result<Vec<Value>, KeyWireError> =
            self.entries.iter().map(DischargeEntry::to_wire).collect();
        let mut record = Map::new();
        if let Some(run) = &self.run {
            run.write(&mut record);
        }
        record.insert("discharges".to_owned(), Value::Array(entries?));
        if let Some(profile) = &self.composition_profile {
            record.insert(
                "composition_profile".to_owned(),
                json!({"authority": profile.authority(), "identity": profile.identity()}),
            );
            record.insert(
                "iterations".to_owned(),
                Value::Array(
                    self.iterations
                        .iter()
                        .map(FixedPointRecord::to_wire)
                        .collect::<Result<Vec<_>, _>>()?,
                ),
            );
        }
        Ok(Value::Object(record))
    }
}

impl FixedPointRecord {
    #[implements("FR-530-AC-12")]
    fn to_wire(&self) -> Result<Value, KeyWireError> {
        let rounds = self
            .rounds
            .iter()
            .map(FixedPointRoundRecord::to_wire)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(json!({
            "scc": self.scc,
            "kind": self.kind,
            "component_guarantees": self.component_guarantees,
            "rounds": rounds,
        }))
    }
}

impl FixedPointRoundRecord {
    #[implements("FR-530-AC-12")]
    fn to_wire(&self) -> Result<Value, KeyWireError> {
        let results = self
            .results
            .iter()
            .map(FixedPointResultRecord::to_wire)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(json!({
            "round": self.round,
            "assumptions": self.assumptions,
            "results": results,
        }))
    }
}

impl FixedPointResultRecord {
    #[implements("FR-530-AC-12")]
    fn to_wire(&self) -> Result<Value, KeyWireError> {
        let mut result = json!({
            "scc": self.scc,
            "slot": self.slot,
            "request": self.pair.get("request").cloned().ok_or(KeyWireError)?,
            "result": self.pair.get("result").cloned().ok_or(KeyWireError)?,
        });
        if let Some(counterexamples) = self
            .pair
            .get("counterexamples")
            .filter(|value| !value.is_null())
        {
            result["counterexamples"] = counterexamples.clone();
        }
        Ok(result)
    }
}

#[cfg(test)]
mod fairness_strength_tests {
    use super::Parts;
    use crate::planner::tests::constraint;
    use crate::planner::FairnessKey;
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-362-AC-9")]
    fn composition_supplies_require_strong_each_to_discharge_whole() {
        use FairnessGranularity::{Each, Whole};
        use FairnessKind::{Strong, Weak};
        let parts = |kind, granularity| {
            Parts::of(&FairnessKey::of(&constraint(kind, granularity)).expect("fairness key"))
                .expect("fairness parts")
        };
        let weak_whole = parts(Weak, Whole);
        assert!(!parts(Weak, Each).implies(&weak_whole));
        assert!(parts(Strong, Each).implies(&weak_whole));
        assert!(parts(Strong, Each).implies(&parts(Strong, Whole)));
        assert!(parts(Weak, Whole).implies(&weak_whole));
        let mut foreign = weak_whole;
        foreign.operation = serde_json::json!({"operation": "other"});
        assert!(!parts(Strong, Each).implies(&foreign));
    }
}
