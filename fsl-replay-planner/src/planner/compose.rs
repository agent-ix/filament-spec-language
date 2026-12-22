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
    decide, fairness_value, fold_certification, item_outcome, Budget, PlannerCause, PlannerResult,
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

/// The planner's work budget ran out.
enum Exhausted {
    Planner,
    Original(Box<super::RequestRefusal>),
}

/// FSpec FR-492 `limits.max_steps`: slot reads, pool comparisons, SCC groups,
/// local rounds and checked fixed-point results.
struct SettlementWork<'a> {
    context: Option<&'a super::accounting::AccountingContext>,
    spent: u64,
    max: u64,
}

impl SettlementWork<'_> {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn exhausted_n(&mut self, units: u64) -> Result<bool, SettleRefusal> {
        match self.charge_n(units) {
            Ok(()) => Ok(false),
            Err(Exhausted::Planner) => Ok(true),
            Err(Exhausted::Original(error)) => Err((*error).into()),
        }
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn charge(&mut self) -> Result<(), Exhausted> {
        if self.spent >= self.max {
            return Err(Exhausted::Planner);
        }
        if let Some(context) = self.context {
            context
                .charge(1, 0, "planner_settlement_work")
                .map_err(|error| Exhausted::Original(Box::new(error)))?;
        }
        self.spent += 1;
        Ok(())
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn charge_n(&mut self, units: u64) -> Result<(), Exhausted> {
        let remaining = self.max.saturating_sub(self.spent);
        if units > remaining {
            return Err(Exhausted::Planner);
        }
        if let Some(context) = self.context {
            context
                .charge(u128::from(units), 0, "planner_settlement_work")
                .map_err(|error| Exhausted::Original(Box::new(error)))?;
        }
        self.spent += units;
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
fn conclusion_parts(declaration: &PlannerDeclaration) -> Result<Vec<Parts>, KeyWireError> {
    let environment = declaration
        .environment
        .iter()
        .filter_map(|member| match &member.supplies {
            EnvSupplies::Fairness(premise) => Some(&premise.constraint),
            EnvSupplies::Assumption(_) => None,
        });
    let mut parts = Vec::new();
    for constraint in declaration.supplies.iter().chain(environment) {
        parts.extend(Parts::of(&FairnessKey::of(constraint)?));
    }
    Ok(parts)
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
) -> Result<Option<usize>, KeyWireError> {
    let declaration = &request.declaration;
    let Some(derived) = declaration.slots.get(slot) else {
        return Ok(None);
    };
    if !matches!(derived.role, SlotRole::Rely | SlotRole::LivenessDependency) {
        return Ok(None);
    }
    let supplies = conclusion_parts(declaration)?;
    let composition = Composition {
        declaration,
        request,
        supplies,
    };
    // Under AG-1 the peer's own slot result discharges the slot, and the pool
    // entry selected is the one equal to it.
    if let Some(peer) = ag1::peer_slot(declaration, slot).filter(|_| !declaration.cyclic) {
        return Ok(composition
            .own_peer_result(derived, peer)
            .and_then(|own| composition.pool_entry_equal_to(slot, own)));
    }
    let named = composition.named_pool_candidates(slot);
    for index in named
        .iter()
        .copied()
        .chain((0..request.guarantees.len()).filter(|index| !named.contains(index)))
    {
        let Some(guarantee) = request.guarantees.get(index) else {
            continue;
        };
        if composition.discharges(derived, guarantee) {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

/// The `incomplete` result of a settlement that exhausted its work limit.
fn work_limited(
    declaration: &PlannerDeclaration,
    request: &SettlementRequest,
    item: (super::declaration::ItemRole, filament_exact::NodeKey),
    max_steps: u64,
    slots: Vec<SlotOutcome>,
    entries: Vec<DischargeEntry>,
) -> Result<PlannerResult, SettleRefusal> {
    Ok(PlannerResult {
        item,
        request: request.result_request()?,
        value: PlannerValue::Incomplete,
        cause: Some(PlannerCause::StepLimit { value: max_steps }.into()),
        certification: None,
        slots,
        conclusion: None,
        discharge: Some(DischargeRecord {
            entries,
            composition_profile: declaration.composition_profile.clone(),
            iterations: Vec::new(),
            run: None,
        }),
        mismatch: None,
        counterexamples: None,
    })
}

/// Settle an `assume-guarantee` composition from its admitted request.
#[implements("FR-530-AC-12", "FR-530-AC-13")]
#[implements("FSpec-FR-492-AC-20")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
pub(super) fn settle_composition(
    declaration: &PlannerDeclaration,
    request: &SettlementRequest,
    budget: Budget,
) -> Result<PlannerResult, SettleRefusal> {
    if declaration.rule.as_deref() != Some("assume-guarantee") {
        return Err(SettleRefusal::UnsupportedRule);
    }
    request.account_buffer::<Parts>(declaration.supplies.len())?;
    request.account_buffer::<DischargeEntry>(declaration.slots.len())?;
    let supplies = conclusion_parts(declaration)?;
    if declaration.cyclic {
        return settle_fixed_point(declaration, request, budget, supplies);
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
    // FSpec FR-492 "Interface mismatch" relaxes none of the limits: a declared
    // mismatch settles `refuted` with every slot only when the work limit
    // suffices, and `incomplete` with the slots read so far otherwise.
    let max_steps = request.effective_max_steps(budget);
    let mut meter = SettlementWork {
        context: request.context.as_ref(),
        spent: 0,
        max: max_steps,
    };
    let mut slots = Vec::with_capacity(declaration.slots.len());
    let mut entries = Vec::new();
    let mut exhausted = false;
    for (index, derived) in declaration.slots.iter().enumerate() {
        match composition.settle_slot(index, derived, &mut meter) {
            Ok(Settled { outcome, entry }) => {
                slots.push(outcome);
                entries.extend(entry);
            }
            Err(Exhausted::Original(error)) => return Err((*error).into()),
            Err(Exhausted::Planner) => {
                exhausted = true;
                break;
            }
        }
    }
    let item = (declaration.role, declaration.node.clone());
    let discharge = Some(DischargeRecord {
        entries,
        composition_profile: None,
        iterations: Vec::new(),
        run: Some(composition.run_record()?),
    });
    if exhausted {
        return Ok(PlannerResult {
            item,
            request: request.result_request()?,
            value: PlannerValue::Incomplete,
            cause: Some(PlannerCause::StepLimit { value: max_steps }.into()),
            certification: None,
            slots,
            conclusion: None,
            discharge,
            mismatch: None,
            counterexamples: None,
        });
    }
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
    let counterexamples = composition.real_refutation();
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
    budget: Budget,
    supplies: Vec<Parts>,
) -> Result<PlannerResult, SettleRefusal> {
    let composition = Composition {
        declaration,
        request,
        supplies,
    };
    let max_steps = request.effective_max_steps(budget);
    let mut meter = SettlementWork {
        context: request.context.as_ref(),
        spent: 0,
        max: max_steps,
    };
    let item = (declaration.role, declaration.node.clone());
    if meter.exhausted_n(request.fixed_point_comparisons)? || request.fixed_point_exhausted {
        return Ok(PlannerResult {
            item,
            request: request.result_request()?,
            value: PlannerValue::Incomplete,
            cause: Some(PlannerCause::StepLimit { value: max_steps }.into()),
            certification: None,
            slots: Vec::new(),
            conclusion: None,
            discharge: Some(DischargeRecord {
                entries: Vec::new(),
                composition_profile: declaration.composition_profile.clone(),
                iterations: Vec::new(),
                run: None,
            }),
            mismatch: None,
            counterexamples: None,
        });
    }
    let mut slots = Vec::with_capacity(declaration.slots.len());
    let mut entries = Vec::new();
    for (index, derived) in declaration.slots.iter().enumerate() {
        match composition.settle_slot(index, derived, &mut meter) {
            Ok(Settled { outcome, entry }) => {
                slots.push(outcome);
                entries.extend(entry);
            }
            Err(Exhausted::Original(error)) => return Err((*error).into()),
            Err(Exhausted::Planner) => {
                return work_limited(declaration, request, item, max_steps, slots, entries);
            }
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
        if meter.exhausted_n(1)? {
            terminal_outcome = Some((
                PlannerValue::Incomplete,
                Some(PlannerCause::StepLimit { value: max_steps }.into()),
            ));
            break;
        }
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
            if meter.exhausted_n(1)? {
                terminal_outcome = Some((
                    PlannerValue::Incomplete,
                    Some(PlannerCause::StepLimit { value: max_steps }.into()),
                ));
                group_terminal = true;
                break;
            }
            request.account_buffer::<FixedPointResultRecord>(round.results.len())?;
            request.account_buffer::<SlotOutcome>(round.results.len())?;
            request.account_buffer::<ItemLabel>(round.results.len())?;
            let mut result_records = Vec::with_capacity(round.results.len());
            let mut outcomes = Vec::with_capacity(round.results.len());
            let mut labels = Vec::with_capacity(round.results.len());
            for result_ref in &round.results {
                if meter.exhausted_n(1)? {
                    terminal_outcome = Some((
                        PlannerValue::Incomplete,
                        Some(PlannerCause::StepLimit { value: max_steps }.into()),
                    ));
                    group_terminal = true;
                    break;
                }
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
            if group_terminal {
                break;
            }
            for (result_ref, outcome) in round.results.iter().zip(outcomes.iter()) {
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

            refutation = round_refutation(request, &composition.supplies, round, &labels);
            if refutation.is_some() {
                terminal_outcome = Some((PlannerValue::Refuted, None));
                group_terminal = true;
                break;
            }
            let typed = labels
                .iter()
                .enumerate()
                .filter(|(_, label)| {
                    matches!(label, ItemLabel::Unsupported | ItemLabel::Incomplete)
                })
                .min_by_key(|(position, _)| round.results[*position].slot);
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
                if *label == ItemLabel::Proved {
                    next.insert(result_ref.slot);
                }
            }
            if next == local_prior {
                let complete = group
                    .component_guarantees
                    .iter()
                    .all(|slot| next.contains(slot));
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
fn real_counterexample(counterexamples: &Value, conclusion: &[Parts]) -> bool {
    let Some(trace) = counterexamples.get("counterexample") else {
        return false;
    };
    let arm = |member: &str| trace.get(member).and_then(Value::as_str);
    if arm("trace") != Some("model") || arm("kind") != Some("formula") {
        return false;
    }
    let steps = |member: &str| trace.get(member).and_then(Value::as_array);
    let (Some(prefix), Some(lasso)) = (steps("prefix"), steps("loop")) else {
        return false;
    };
    let transition = |step: &Value| {
        step.get("transition")
            .and_then(|transition| transition.get("type"))
            .and_then(Value::as_str)
            .map(str::to_owned)
    };
    if prefix
        .iter()
        .chain(lasso)
        .any(|step| transition(step).as_deref() == Some("closure-stutter"))
    {
        return false;
    }
    if lasso.is_empty()
        || lasso
            .iter()
            .all(|step| transition(step).as_deref() == Some("terminal-stutter"))
    {
        return true;
    }
    let fair: Vec<Parts> = trace
        .get("fairness")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Parts::of_value)
        .collect();
    conclusion
        .iter()
        .all(|needed| fair.iter().any(|held| held.implies(needed)))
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
) -> Option<Value> {
    labels
        .iter()
        .zip(&round.results)
        .filter(|(label, _)| **label == ItemLabel::Refuted)
        .filter_map(|(_, result)| {
            let entry = request
                .guarantees
                .get(result.pool_index)?
                .wire
                .as_ref()?
                .get("counterexamples")?;
            real_counterexample(entry, conclusion).then(|| (result.slot, entry.clone()))
        })
        .min_by_key(|(slot, _)| *slot)
        .map(|(_, entry)| entry)
}

/// Whether an admitted fixed-point round holds a `refuted` result whose
/// counterexample is real, which ends its group; a refutation that is not
/// real lets the rounds continue (FSpec FR-176 "Discharge fixed point").
#[implements("FR-530-AC-24", "FSpec-FR-176-AC-14")]
pub(super) fn real_round(
    declaration: &PlannerDeclaration,
    round: Option<&super::request::FixedPointRound>,
    guarantees: &[PremiseResult],
) -> bool {
    let Ok(conclusion) = conclusion_parts(declaration) else {
        return false;
    };
    round
        .into_iter()
        .flat_map(|round| &round.results)
        .filter_map(|result| guarantees.get(result.pool_index))
        .any(|result| {
            ItemLabel::of(result.record.value()) == ItemLabel::Refuted
                && result
                    .wire
                    .as_ref()
                    .and_then(|wire| wire.get("counterexamples"))
                    .is_some_and(|entry| real_counterexample(entry, &conclusion))
        })
}

impl Composition<'_> {
    /// The `counterexamples` entry of the lowest `component-guarantee` slot
    /// whose `refuted` result carries a real counterexample.
    #[implements("FSpec-FR-176-AC-13", "FR-530-AC-21", "FR-1044-AC-9")]
    fn real_refutation(&self) -> Option<Value> {
        self.declaration
            .slots
            .iter()
            .zip(&self.request.slots)
            .find_map(|(derived, slot)| match &slot.fill {
                SlotFill::Result(result)
                    if derived.role == SlotRole::ComponentGuarantee
                        && ItemLabel::of(result.record.value()) == ItemLabel::Refuted =>
                {
                    let entry = result.wire.as_ref()?.get("counterexamples")?;
                    real_counterexample(entry, &self.supplies).then(|| entry.clone())
                }
                _ => None,
            })
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn settle_slot(
        &self,
        index: usize,
        derived: &DerivedSlot,
        meter: &mut SettlementWork,
    ) -> Result<Settled, Exhausted> {
        // One work unit per slot read.
        meter.charge()?;
        if let SlotFill::Result(result) = &self.request.slots[index].fill {
            if let Some(wire) = &result.wire {
                if let Some(context) = meter.context {
                    context
                        .json(wire, "planner_result_copy")
                        .map_err(|error| Exhausted::Original(Box::new(error)))?;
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
            (SlotRole::Fairness, _, _) => self.discharge_from_supplies(index, derived),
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
    fn run_record(&self) -> Result<RunRecord, KeyWireError> {
        let mut environment = Vec::new();
        for slot in &self.request.slots {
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
    fn discharge_from_peer(&self, index: usize, derived: &DerivedSlot, peer: usize) -> Settled {
        let Some(own) = self.own_peer_result(derived, peer) else {
            return Settled {
                outcome: undischarged(index, derived, SlotValue::Absent),
                entry: None,
            };
        };
        let pool = self.pool_entry_equal_to(index, own);
        let certification = Some(own.certification.unwrap_or(Certification::Uncertified));
        let extent = Some(own.item.key.extent);
        Settled {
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
        }
    }

    /// FSpec FR-489 "Implication" over the pool, the explicitly named
    /// entries first.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn discharge_from_pool(
        &self,
        index: usize,
        derived: &DerivedSlot,
        meter: &mut SettlementWork,
    ) -> Result<Settled, Exhausted> {
        if let Some(peer) =
            ag1::peer_slot(self.declaration, index).filter(|_| !self.declaration.cyclic)
        {
            meter.charge()?;
            return Ok(self.discharge_from_peer(index, derived, peer));
        }
        let pool = &self.request.guarantees;
        let named = self.named_pool_candidates(index);
        for at in named
            .iter()
            .copied()
            .chain((0..pool.len()).filter(|at| !named.contains(at)))
        {
            meter.charge()?;
            let entry = &pool[at];
            if let Some(context) = meter.context {
                if let Some(wire) = &entry.wire {
                    context
                        .json(wire, "planner_pool_comparison")
                        .map_err(|error| Exhausted::Original(Box::new(error)))?;
                }
            }
            if !self.discharges(derived, entry) {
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
        let assumed = self.request.discharges.iter().any(|discharge| {
            discharge.slot == index && matches!(discharge.by, Discharger::Environment(_))
        });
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
    fn discharges(&self, derived: &DerivedSlot, entry: &PremiseResult) -> bool {
        let (Some(subject), Some(clause), Some(occurrence)) = (
            &derived.premise_subject,
            &derived.peer_clause,
            &derived.peer_occurrence,
        ) else {
            return false;
        };
        let Some(temporal) = &entry.item.key.temporal else {
            return false;
        };
        // FR-489 "Implication": FR-363 gives the guarantee the premise's form,
        // so a `rely` takes a safety `temporal-satisfaction` formula and a
        // `liveness-dependency` one over the stutter closure.
        ItemLabel::of(entry.record.value()) == ItemLabel::Proved
            && temporal.subject == *subject
            && entry.item.key.claim.node() == clause
            && entry.item.key.claim == *occurrence
            && entry.item.key.kind == ClaimKind::TemporalSatisfaction
            && temporal.item_kind == TemporalItemKind::Formula
            && temporal.stutter_closure == (derived.role == SlotRole::LivenessDependency)
            && temporal.fairness.iter().all(|key| {
                Parts::of(key).is_some_and(|needed| {
                    self.supplies
                        .iter()
                        .any(|supplied| supplied.implies(&needed))
                })
            })
    }

    /// The peer's own `component-guarantee` slot result, when it discharges
    /// `derived`.
    fn own_peer_result(&self, derived: &DerivedSlot, peer: usize) -> Option<&PremiseResult> {
        match self.request.slots.get(peer).map(|slot| &slot.fill) {
            Some(SlotFill::Result(result)) if self.discharges(derived, result) => Some(result),
            _ => None,
        }
    }

    /// The pool entry whose wire equals `own`, entries named for `index` first.
    fn pool_entry_equal_to(&self, index: usize, own: &PremiseResult) -> Option<usize> {
        self.named_pool_candidates(index)
            .into_iter()
            .chain(0..self.request.guarantees.len())
            .find(|at| {
                self.request
                    .guarantees
                    .get(*at)
                    .is_some_and(|entry| entry.wire.is_some() && entry.wire == own.wire)
            })
    }

    fn named_pool_candidates(&self, index: usize) -> Vec<usize> {
        self.request
            .discharges
            .iter()
            .filter(|discharge| discharge.slot == index)
            .filter_map(|discharge| match discharge.by {
                Discharger::Guarantee(at) => Some(at),
                Discharger::Environment(_) => None,
            })
            .collect()
    }

    /// A `fairness` slot is discharged by a supplied constraint that implies
    /// it under FSpec FR-380.
    /// A filled environment record whose scheduling constraint implies
    /// `needed` (FSpec FR-176 "Fairness": environment scheduling constraints
    /// count as supplied).
    #[implements("FSpec-FR-492-AC-28")]
    fn environment_supplier(&self, needed: &Parts) -> Option<DischargeSource> {
        self.declaration.environment.iter().find_map(|member| {
            let EnvSupplies::Fairness(premise) = &member.supplies else {
                return None;
            };
            let filled = self.request.slots.iter().any(
                |slot| matches!(&slot.fill, SlotFill::Record(record) if record.name == member.name),
            );
            let parts = FairnessKey::of(&premise.constraint)
                .ok()
                .and_then(|key| Parts::of(&key))?;
            (filled && parts.implies(needed))
                .then(|| DischargeSource::Environment(member.name.clone()))
        })
    }

    fn discharge_from_supplies(&self, index: usize, derived: &DerivedSlot) -> Settled {
        let needed = derived
            .constraint
            .as_ref()
            .and_then(|constraint| FairnessKey::of(constraint).ok())
            .and_then(|key| Parts::of(&key));
        let supplier = needed.as_ref().and_then(|needed| {
            self.declaration
                .supplies
                .iter()
                .zip(&self.supplies)
                .find(|(_, parts)| parts.implies(needed))
                .map(|(constraint, _)| DischargeSource::Supplied(constraint.clone()))
                .or_else(|| self.environment_supplier(needed))
        });
        match supplier {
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
        }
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
