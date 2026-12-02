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
//! its request item has the slot's peer subject and peer guarantee clause,
//! its result is `proved` and every constraint of its fairness set is implied
//! by a constraint the composition supplies. It never decides that a stronger
//! or different clause discharges a premise, and a result that is not
//! `proved` (an `inconclusive` one included) discharges nothing. It computes
//! no fixed point: a composition whose dependency graph holds a cycle has no
//! planner declaration.

use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::selection::DefinitionRef;
use serde_json::{json, Map, Value};

use super::declaration::{
    strength_implies, DerivedSlot, PlannerDeclaration, SlotBacking, SlotRole,
};
use super::key::{ClaimKind, ExtentClass, FairnessKey, KeyWireError, TemporalItemKind};
use super::request::{Discharger, FixedPointRound, PremiseResult, SettlementRequest, SlotFill};
use super::settle::{
    decide, fairness_value, fold_certification, item_outcome, Budget, PlannerCause, PlannerResult,
    PlannerValue, SettleRefusal, SlotOutcome, SlotValue,
};
use crate::outcome::ItemLabel;
use crate::proof_result::Certification;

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
    pub subject: Option<String>,
    /// The relation by which the discharger implies the premise.
    pub relation: Relation,
    /// The discharger's certification (FSpec FR-354).
    pub certification: Option<Certification>,
    /// The discharger's extent classification.
    pub extent: Option<ExtentClass>,
    /// A `bounded` extent's bounds, as written.
    pub bounds: Vec<Value>,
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
}

/// One checked fixed-point round written into the composition discharge.
#[derive(Clone, Debug)]
pub struct FixedPointRecord {
    /// The zero-based round number.
    pub round: usize,
    /// Proved component-guarantee slots before this round.
    pub assumptions: Vec<usize>,
    /// Exact `{request, result}` evidence for every component guarantee.
    pub results: Vec<Value>,
}

/// The planner's work budget ran out.
struct Exhausted;

/// FSpec FR-492 `limits.max_work`: one unit per slot read and per pool entry
/// compared.
struct Meter {
    spent: u64,
    max: u64,
}

impl Meter {
    fn charge(&mut self) -> Result<(), Exhausted> {
        if self.spent >= self.max {
            return Err(Exhausted);
        }
        self.spent += 1;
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
    #[ix_trace_rs::string_edge]
    fn of(key: &FairnessKey) -> Option<Self> {
        let value = key.to_value().ok()?;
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
    fn implies(&self, needed: &Self) -> bool {
        self.operation == needed.operation
            && strength_implies(
                (self.kind, self.granularity),
                (needed.kind, needed.granularity),
            )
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

/// Settle an `assume-guarantee` composition from its admitted request.
pub(super) fn settle_composition(
    declaration: &PlannerDeclaration,
    request: &SettlementRequest,
    budget: Budget,
) -> Result<PlannerResult, SettleRefusal> {
    if declaration.rule.as_deref() != Some("assume-guarantee") {
        return Err(SettleRefusal::UnsupportedRule);
    }
    let supplies = declaration
        .supplies
        .iter()
        .map(|constraint| {
            let key = FairnessKey::of(constraint)?;
            Ok(Parts::of(&key))
        })
        .collect::<Result<Vec<_>, KeyWireError>>()?
        .into_iter()
        .flatten()
        .collect();
    if declaration.cyclic {
        return settle_fixed_point(declaration, request, budget, supplies);
    }
    let composition = Composition {
        declaration,
        request,
        supplies,
    };
    // FSpec FR-492 "Interface mismatch" relaxes none of the limits: a declared
    // mismatch settles `refuted` with every slot only when the work limit
    // suffices, and `incomplete` with the slots read so far otherwise.
    let max_work = request.max_work.unwrap_or(budget.max_work);
    let mut meter = Meter {
        spent: 0,
        max: max_work,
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
            Err(Exhausted) => {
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
    });
    if exhausted {
        return Ok(PlannerResult {
            item,
            value: PlannerValue::Incomplete,
            cause: Some(PlannerCause::WorkLimit { value: max_work }),
            certification: None,
            slots,
            conclusion: None,
            discharge,
            mismatch: None,
        });
    }
    if let Some(mismatch) = declaration.mismatch.clone() {
        return Ok(PlannerResult {
            item,
            value: PlannerValue::Refuted,
            cause: None,
            certification: None,
            slots,
            conclusion: None,
            discharge,
            mismatch: Some(mismatch),
        });
    }
    let (value, cause) = decide(&slots);
    let certification = (value == PlannerValue::Proved).then(|| fold_certification(&slots));
    Ok(PlannerResult {
        item,
        value,
        cause,
        certification,
        slots,
        conclusion: None,
        discharge,
        mismatch: None,
    })
}

#[implements("FR-530-AC-12", "FR-530-AC-13")]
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
    let max_work = request.max_work.unwrap_or(budget.max_work);
    let mut meter = Meter {
        spent: 0,
        max: max_work,
    };
    let mut slots = Vec::with_capacity(declaration.slots.len());
    let mut entries = Vec::new();
    for (index, derived) in declaration.slots.iter().enumerate() {
        match composition.settle_slot(index, derived, &mut meter) {
            Ok(Settled { outcome, entry }) => {
                slots.push(outcome);
                entries.extend(entry);
            }
            Err(Exhausted) => {
                let item = (declaration.role, declaration.node.clone());
                return Ok(PlannerResult {
                    item,
                    value: PlannerValue::Incomplete,
                    cause: Some(PlannerCause::WorkLimit { value: max_work }),
                    certification: None,
                    slots,
                    conclusion: None,
                    discharge: Some(DischargeRecord {
                        entries,
                        composition_profile: declaration.composition_profile.clone(),
                        iterations: Vec::new(),
                    }),
                    mismatch: None,
                });
            }
        }
    }
    let item = (declaration.role, declaration.node.clone());
    let Some(rounds) = request.fixed_point.as_ref() else {
        return Err(SettleRefusal::Mismatch);
    };
    if let Some(mismatch) = declaration.mismatch.clone() {
        return Ok(PlannerResult {
            item,
            value: PlannerValue::Refuted,
            cause: None,
            certification: None,
            slots,
            conclusion: None,
            discharge: Some(DischargeRecord {
                entries,
                composition_profile: declaration.composition_profile.clone(),
                iterations: Vec::new(),
            }),
            mismatch: Some(mismatch),
        });
    }

    let component_slots = declaration
        .slots
        .iter()
        .enumerate()
        .filter(|(_, slot)| slot.role == SlotRole::ComponentGuarantee)
        .collect::<Vec<_>>();
    let mut iteration_records = Vec::new();
    let mut terminal_outcome = None;
    for round in rounds {
        let mut wire_results = Vec::with_capacity(round.results.len());
        let mut round_outcomes = Vec::with_capacity(round.results.len());
        let mut round_results = Vec::with_capacity(round.results.len());
        let mut exhausted = meter.charge().is_err();
        for (position, pool_index) in round.results.iter().enumerate() {
            if exhausted || meter.charge().is_err() {
                exhausted = true;
                break;
            }
            let Some(result) = request.guarantees.get(*pool_index) else {
                return Err(SettleRefusal::Mismatch);
            };
            let Some(wire) = result.wire.clone() else {
                return Err(SettleRefusal::Mismatch);
            };
            let Some((slot_index, derived)) = component_slots.get(position) else {
                return Err(SettleRefusal::Mismatch);
            };
            let outcome = item_outcome(
                *slot_index,
                *derived,
                result,
                &std::collections::BTreeSet::new(),
            );
            if let Some(slot) = slots.get_mut(*slot_index) {
                *slot = outcome.clone();
            } else {
                return Err(SettleRefusal::Mismatch);
            }
            wire_results.push(wire);
            round_outcomes.push(outcome);
            round_results.push(result);
        }
        if !exhausted && round_results.len() == component_slots.len() {
            iteration_records.push(FixedPointRecord {
                round: round.round,
                assumptions: round.assumptions.clone(),
                results: wire_results,
            });
        }
        if exhausted || round_results.len() != component_slots.len() {
            let item = (declaration.role, declaration.node.clone());
            return Ok(PlannerResult {
                item,
                value: PlannerValue::Incomplete,
                cause: Some(PlannerCause::WorkLimit { value: max_work }),
                certification: None,
                slots,
                conclusion: None,
                discharge: Some(DischargeRecord {
                    entries,
                    composition_profile: declaration.composition_profile.clone(),
                    iterations: iteration_records,
                }),
                mismatch: None,
            });
        }
        for (result, outcome) in round_results.iter().zip(&round_outcomes) {
            match ItemLabel::of(result.record.value()) {
                ItemLabel::Refuted => {
                    terminal_outcome = Some((PlannerValue::Refuted, None));
                    break;
                }
                ItemLabel::Unsupported => {
                    terminal_outcome = Some((
                        PlannerValue::Unsupported,
                        outcome.cause.clone(),
                    ));
                    break;
                }
                ItemLabel::Incomplete => {
                    terminal_outcome = Some((PlannerValue::Incomplete, outcome.cause.clone()));
                    break;
                }
                _ => {}
            }
        }
        if terminal_outcome.is_some() {
            break;
        }
    }
    let (value, cause) = if let Some((value, cause)) = terminal_outcome {
        (value, cause)
    } else {
        let all_proved = component_slots.iter().all(|(index, _)| {
            slots.get(*index).is_some_and(|slot| {
                slot.value == SlotValue::Label(ItemLabel::Proved)
            })
        });
        if !all_proved {
            let diagnostic = json!({
                "code": "unsupported_projection",
                "cause": "unsupported-requested-capability",
                "detail": {
                    "kind": "composition",
                    "form": "fixed-point",
                    "guarantees": &declaration.cycle_guarantees,
                }
            });
            (
                PlannerValue::Unsupported,
                Some(PlannerCause::Unsupported {
                    cause: crate::proof_result::UnavailabilityCause::Disposition,
                    diagnostic: Some(diagnostic),
                }),
            )
        } else {
            decide(&slots)
        }
    };
    let certification = (value == PlannerValue::Proved).then(|| fold_certification(&slots));
    Ok(PlannerResult {
        item,
        value,
        cause,
        certification,
        slots,
        conclusion: None,
        discharge: Some(DischargeRecord {
            entries,
            composition_profile: declaration.composition_profile.clone(),
            iterations: iteration_records,
        }),
        mismatch: None,
    })
}

impl Composition<'_> {
    fn settle_slot(
        &self,
        index: usize,
        derived: &DerivedSlot,
        meter: &mut Meter,
    ) -> Result<Settled, Exhausted> {
        // One work unit per slot read.
        meter.charge()?;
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
    fn own_result(&self, index: usize, derived: &DerivedSlot, result: &PremiseResult) -> Settled {
        let outcome = item_outcome(index, derived, result, &std::collections::BTreeSet::new());
        let entry =
            (outcome.value == SlotValue::Label(ItemLabel::Proved)).then(|| DischargeEntry {
                slot: index,
                role: derived.role,
                source: DischargeSource::OwnResult,
                subject: subject_of(result),
                relation: Relation::Identity,
                certification: outcome.certification,
                extent: outcome.extent,
                bounds: outcome.bounds.clone(),
            });
        Settled { outcome, entry }
    }

    /// FSpec FR-489 "Implication" over the pool, the explicitly named
    /// entries first.
    fn discharge_from_pool(
        &self,
        index: usize,
        derived: &DerivedSlot,
        meter: &mut Meter,
    ) -> Result<Settled, Exhausted> {
        let pool = &self.request.guarantees;
        let named: Vec<usize> = self
            .request
            .discharges
            .iter()
            .filter(|discharge| discharge.slot == index)
            .filter_map(|discharge| match discharge.by {
                Discharger::Guarantee(at) => Some(at),
                Discharger::Environment(_) => None,
            })
            .collect();
        let order = named
            .iter()
            .copied()
            .chain((0..pool.len()).filter(|at| !named.contains(at)));
        for at in order {
            meter.charge()?;
            let entry = &pool[at];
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
    fn discharges(&self, derived: &DerivedSlot, entry: &PremiseResult) -> bool {
        let (Some(subject), Some(clause)) = (&derived.premise_subject, &derived.peer_clause) else {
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

    /// A `fairness` slot is discharged by a supplied constraint that implies
    /// it under FSpec FR-380.
    fn discharge_from_supplies(&self, index: usize, derived: &DerivedSlot) -> Settled {
        let needed = derived
            .constraint
            .as_ref()
            .and_then(|constraint| FairnessKey::of(constraint).ok())
            .and_then(|key| Parts::of(&key));
        let supplier = needed.and_then(|needed| {
            self.declaration
                .supplies
                .iter()
                .zip(&self.supplies)
                .find(|(_, parts)| parts.implies(&needed))
                .map(|(constraint, _)| constraint.clone())
        });
        match supplier {
            Some(constraint) => Settled {
                outcome: SlotOutcome {
                    slot: index,
                    role: derived.role,
                    value: SlotValue::Label(ItemLabel::Proved),
                    certification: Some(Certification::Certified),
                    extent: Some(ExtentClass::Unbounded),
                    bounds: Vec::new(),
                    cause: None,
                    source: derived.source.clone(),
                },
                entry: Some(DischargeEntry {
                    slot: index,
                    role: derived.role,
                    source: DischargeSource::Supplied(constraint),
                    subject: None,
                    relation: Relation::FairnessImplication,
                    certification: Some(Certification::Certified),
                    extent: Some(ExtentClass::Unbounded),
                    bounds: Vec::new(),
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
            DischargeSource::Pool(at) => json!({"guarantee": at}),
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
            entry.insert("extent".to_owned(), json!(extent.as_str()));
            if extent == ExtentClass::Bounded {
                entry.insert("bounds".to_owned(), Value::Array(self.bounds.clone()));
            }
        }
        Ok(Value::Object(entry))
    }
}

impl DischargeRecord {
    /// FSpec FR-489's premise discharge record.
    ///
    /// # Errors
    ///
    /// [`KeyWireError`] when a member cannot be written.
    pub fn to_wire(&self) -> Result<Value, KeyWireError> {
        let entries: Result<Vec<Value>, KeyWireError> =
            self.entries.iter().map(DischargeEntry::to_wire).collect();
        let mut record = Map::new();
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
    fn to_wire(&self) -> Result<Value, KeyWireError> {
        Ok(json!({
            "round": self.round,
            "assumptions": self.assumptions,
            "results": self.results,
        }))
    }
}
