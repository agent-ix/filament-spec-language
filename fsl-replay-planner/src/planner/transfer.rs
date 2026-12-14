// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820's transfer-item settlement after its checked declaration and two
//! premises have been admitted.

use filament_exact::NodeKey;
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::node_wire::node_key_to_json;
use fsl_foundation::wire_format::WireFormat;
use fsl_package::CheckedPackage;
use fsl_replay_base::proof_result::subject_universes::{bind_universes, SubjectDocuments};
use fsl_replay_settle::TerminalRecord;
use fsl_semantics::check::ExtentClass;
use ix_trace_rs::implements;
use serde_json::{json, Value};

mod facts;

use super::settle::under_policy;
use super::step_for_step::StepForStep;
use super::{
    settle::{fairness_value, fold_certifications, label_str},
    Budget, PlannerCause, PlannerValue,
};
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::{
    Certification, CertificationPolicy, InconclusiveCause, PremiseOutcome, TerminalValue,
    TransferReason,
};

/// The work one transfer spends: one unit for each of its two premise slots
/// (FSpec FR-492 `limits.max_work` counts one unit per slot read).
const TRANSFER_WORK: u64 = 2;

/// Checked package facts against which a transfer settlement request is
/// admitted.
///
/// A caller cannot substitute the fairness or step decision.
///
/// ```compile_fail
/// use fsl_replay_planner::planner::TransferFacts;
/// use ix_trace_rs::trace;
/// #[trace("FR-1030-AC-13")]
/// fn forge(facts: &mut TransferFacts) {
///     facts.fairness_implied = true;
/// }
/// ```
///
/// The unchecked settlement constructor is private as well.
///
/// ```compile_fail
/// use fsl_replay_planner::planner::{TransferFacts, TransferPremiseValue, TransferSettlement};
/// use fsl_replay_base::proof_result::Certification;
/// use ix_trace_rs::trace;
/// use serde_json::json;
/// #[trace("FR-1030-AC-13")]
/// fn forge(facts: &TransferFacts) {
///     let _ = TransferSettlement::from_settled_facts(facts, true, [
///         (json!({}), TransferPremiseValue::Proved(Certification::Certified)),
///         (json!({}), TransferPremiseValue::Proved(Certification::Certified)),
///     ]);
/// }
/// ```
#[derive(Clone, Debug)]
pub(crate) struct TransferFacts {
    /// The refinement declaration node.
    pub(crate) refinement: NodeKey,
    /// The abstract clause node.
    pub(crate) clause: NodeKey,
    /// The concrete subject in FR-331 wire form.
    pub(crate) subject: Value,
    /// Slot 0's expected FR-331 identity.
    pub(crate) refinement_identity: Value,
    /// Slot 1's expected FR-331 identity.
    pub(crate) abstract_claim_identity: Value,
    /// The complete fact explaining the step-for-step decision.
    pub(crate) step_for_step: StepForStep,
    /// The first position-counting operator, when the clause has one.
    pub(crate) fragment_operator: Option<String>,
    /// Whether the refinement's abstract fairness implies the clause fairness.
    pub(crate) fairness_implied: bool,
    /// The first unimplied clause fairness constraint.
    pub(crate) unimplied_constraint: Option<FairnessConstraint>,
    /// Whether this clause needs the liveness premises.
    pub(crate) liveness: bool,
}

/// The result value and certification of one already admitted transfer slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TransferPremiseValue {
    /// A proved result, retaining its in-process or byte-reader certification.
    Proved(Certification),
    /// Any result that is not proved, by its result label.
    Other(ItemLabel),
}

impl TransferPremiseValue {
    /// The slot value a settled premise `value` gives: `proved` keeps its
    /// certification, every other label is the premise's unproved result.
    #[implements("FSpec-FR-820-AC-1")]
    pub(crate) fn of(value: &TerminalValue) -> Self {
        let raw = value.native_value();
        match (ItemLabel::of(raw), raw.certification()) {
            (ItemLabel::Proved, Some(certification)) => Self::Proved(certification),
            (label, _) => Self::Other(label),
        }
    }
}

/// The two admitted premise slots and checked transfer facts.
#[derive(Clone, Debug)]
pub(crate) struct TransferSettlement {
    /// The refinement declaration node.
    pub(crate) refinement: NodeKey,
    /// The abstract clause node.
    pub(crate) clause: NodeKey,
    /// The concrete subject in FR-331 wire form.
    pub(crate) subject: Value,
    /// The complete fact explaining the step-for-step decision.
    pub(crate) step_for_step: StepForStep,
    /// The first position-counting operator, when the clause has one.
    pub(crate) fragment_operator: Option<String>,
    /// Whether the refinement's abstract fairness implies the clause fairness.
    pub(crate) fairness_implied: bool,
    /// The first unimplied clause fairness constraint.
    pub(crate) unimplied_constraint: Option<FairnessConstraint>,
    /// Whether this clause needs the liveness premises.
    pub(crate) liveness: bool,
    /// Whether the abstract premise was checked over the stutter closure.
    pub(crate) stutter_closure: bool,
    /// The two FR-492 slot identities and result labels, in slot order.
    pub(crate) premises: [(Value, TransferPremiseValue); 2],
}

impl TransferSettlement {
    /// Build an in-process transfer after the caller has resolved the
    /// checked declaration, admitted both subjects, and settled the two
    /// premise items. Slot values retain their in-process certification.
    #[implements("FR-1030-AC-11", "FR-1030-AC-13")]
    pub(crate) fn from_settled_facts(
        facts: &TransferFacts,
        stutter_closure: bool,
        premises: [(Value, TransferPremiseValue); 2],
    ) -> Self {
        Self {
            refinement: facts.refinement.clone(),
            clause: facts.clause.clone(),
            subject: facts.subject.clone(),
            step_for_step: facts.step_for_step.clone(),
            fragment_operator: facts.fragment_operator.clone(),
            fairness_implied: facts.fairness_implied,
            unimplied_constraint: facts.unimplied_constraint.clone(),
            liveness: facts.liveness,
            stutter_closure,
            premises,
        }
    }
}

/// A settled transfer: its FR-360 label and its `filament.planner-result/v1`
/// document.
#[derive(Clone, Debug)]
pub struct SettledTransfer {
    /// The checked refinement's derived step-for-step decision.
    step_for_step: StepForStep,
    /// The settled label, the one input of a transfer's exit code.
    pub value: PlannerValue,
    /// The FSpec FR-492 `filament.planner-result/v1` document.
    pub wire: Value,
}

impl SettledTransfer {
    /// The classification derived from this transfer's checked refinement.
    #[implements("FR-1030-AC-1", "FR-1030-AC-2")]
    pub fn step_for_step(&self) -> &StepForStep {
        &self.step_for_step
    }
}

/// Settle an admitted transfer item using the FR-820 decision order,
/// admitting as `proved` what `policy` admits.
#[implements("FSpec-FR-820-AC-1")]
pub(crate) fn settle_transfer_facts(
    request: &TransferSettlement,
    budget: Budget,
    policy: CertificationPolicy,
) -> Result<SettledTransfer, super::KeyWireError> {
    let transfer = transfer_record(request)?;
    let (value, cause, certification) = transfer_decision(request, budget)?;
    let (value, cause, certification) =
        under_policy(policy, value, cause.map(std::sync::Arc::new), certification);
    let mut result = json!({
        "format": WireFormat::PlannerResult.as_str(),
        "item": {"role": "transfer", "node": node_key_to_json(&request.refinement)?},
        "value": value.as_str(),
        "basis": value.basis().as_str(),
        "slots": request.premises.iter().enumerate().map(|(slot, (_, value))| {
            match value {
                TransferPremiseValue::Proved(certification) => json!({
                    "slot": slot, "value": "proved", "certification": certification.as_str()
                }),
                TransferPremiseValue::Other(label) => {
                    json!({"slot": slot, "value": label_str(*label)})
                }
            }
        }).collect::<Vec<_>>(),
        "transfer": transfer,
    });
    if let Some(cause) = cause {
        let (member, cause) = cause.to_wire()?;
        result[member] = cause;
    }
    if let Some(certification) = certification {
        result["certification"] = json!(certification.as_str());
    }
    Ok(SettledTransfer {
        step_for_step: request.step_for_step.clone(),
        value,
        wire: result,
    })
}

/// The original refusal while binding checked transfer inputs.
#[derive(Debug, thiserror::Error)]
pub enum TransferSettlementRefusal {
    /// The original retained obligation does not match its selected slot.
    #[error("transfer premise does not retain its original {0}")]
    Binding(&'static str),
    /// A declaration, slot, subject or retained obligation did not match.
    #[error(transparent)]
    Key(#[from] super::KeyWireError),
    /// The original subject wire decoder refusal.
    #[error("invalid transfer subject: {0}")]
    Subject(#[source] serde_json::Error),
    /// The original universe admission refusal.
    #[error(transparent)]
    Universe(#[from] fsl_replay_base::proof_result::subject_universes::AmbiguousUniversePopulation),
}

/// Settle a transfer from its owning checked declarations and original
/// terminal records. Premise keys select and spell slots; they confer no
/// in-process proof or stutter-closure authority.
///
/// Callers cannot construct unchecked facts or settlements.
///
/// ```compile_fail
/// use fsl_replay_planner::planner::TransferFacts;
/// use ix_trace_rs::trace;
/// #[trace("FR-1030-AC-13")]
/// fn forge(facts: &mut TransferFacts) { facts.fairness_implied = true; }
/// ```
///
/// ```compile_fail
/// use fsl_replay_planner::planner::{TransferFacts, TransferPremiseValue, TransferSettlement};
/// use fsl_replay_base::proof_result::Certification;
/// use ix_trace_rs::trace;
/// use serde_json::json;
/// #[trace("FR-1030-AC-13")]
/// fn forge(facts: &TransferFacts) {
///     let _ = TransferSettlement::from_settled_facts(facts, true, [
///         (json!({}), TransferPremiseValue::Proved(Certification::Certified)),
///         (json!({}), TransferPremiseValue::Proved(Certification::Certified)),
///     ]);
/// }
/// ```
///
/// # Errors
/// Refuses a missing declaration, a mismatched slot, or a certified record
/// without its unchanged original checked-obligation custody.
#[implements("FR-1030-AC-13", "FR-1030-AC-11")]
pub fn settle_transfer(
    package: &CheckedPackage,
    refinement: &NodeKey,
    clause: &OccurrenceKey,
    premises: [(&super::ItemKey, &TerminalRecord); 2],
    budget: Budget,
    policy: CertificationPolicy,
    read: Option<&fsl_package::AdmittedPackageRead<'_>>,
) -> Result<SettledTransfer, TransferSettlementRefusal> {
    let graph = package.checker_record();
    for (key, _) in premises {
        admit_identity(package, key)?;
    }
    let (declaration, refinement_facts) = graph
        .refinement_emitting(refinement)
        .ok_or(super::KeyWireError)?;
    // FR-630 resolves the request spelling `refinement` to the temporal
    // capability; its temporal item kind distinguishes the refinement.
    if refinement_facts.requirement_occurrence() != Some(&premises[0].0.claim)
        || premises[0].0.kind != super::ClaimKind::TemporalSatisfaction
        || &premises[1].0.claim != clause
        || premises[1].0.kind != super::ClaimKind::TemporalSatisfaction
    {
        return Err(TransferSettlementRefusal::Binding(
            "checked refinement/clause slot",
        ));
    }
    let concrete_temporal = premises[0].0.temporal.as_ref().ok_or(super::KeyWireError)?;
    if concrete_temporal.item_kind != super::TemporalItemKind::Refinement
        || !concrete_temporal.fairness.is_empty()
        || concrete_temporal.stutter_closure
    {
        return Err(TransferSettlementRefusal::Binding("concrete item kind"));
    }
    let subject = serde_json::from_str(&concrete_temporal.subject)
        .map_err(TransferSettlementRefusal::Subject)?;
    let temporal = premises[1].0.temporal.as_ref().ok_or(super::KeyWireError)?;
    if temporal.item_kind != super::TemporalItemKind::Formula {
        return Err(TransferSettlementRefusal::Binding("abstract item kind"));
    }
    let abstract_subject =
        serde_json::from_str(&temporal.subject).map_err(TransferSettlementRefusal::Subject)?;
    let identities = [premises[0].0.to_wire()?, premises[1].0.to_wire()?];
    let facts = TransferFacts::from_package(package, refinement, clause, subject, identities)?;
    let node = graph
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.identity() == clause.node() && node.claim() == clause.origin())
        .ok_or(super::KeyWireError)?;
    let mut fairness = node
        .clause()
        .fairness()
        .iter()
        .map(super::FairnessKey::of)
        .collect::<Result<Vec<_>, _>>()?;
    fairness.sort();
    if temporal.fairness != fairness {
        return Err(TransferSettlementRefusal::Binding(
            "abstract fairness identity",
        ));
    }
    let stutter_closure = admit_record(
        package,
        read,
        premises[1].0,
        premises[1].1,
        &abstract_subject,
    )?;
    admit_record(package, read, premises[0].0, premises[0].1, &facts.subject)?;
    if let (Some(refinement), Some(claim)) = (
        premises[0].1.transfer_context(),
        premises[1].1.transfer_context(),
    ) {
        if refinement.abstract_initial() != Some(claim.initial()) {
            return Err(TransferSettlementRefusal::Binding(
                "abstract initial document references",
            ));
        }
        if claim.initial().iter().any(|document| {
            SubjectDocuments::get(&refinement.documents(), document)
                != SubjectDocuments::get(&claim.documents(), document)
                || SubjectDocuments::get(&refinement.documents(), document).is_none()
        }) {
            return Err(TransferSettlementRefusal::Binding(
                "abstract initial document contents",
            ));
        }
        if declaration.populations().len() != claim.universes().len()
            || declaration.populations().iter().any(|row| {
                let concrete = refinement.universes().iter()
                    .find(|universe| &universe.population == row.concrete_population());
                let abstract_universe = claim.universes().iter()
                    .find(|universe| &universe.population == row.abstract_population());
                !matches!((concrete, abstract_universe), (Some(concrete), Some(abstract_universe)) if concrete.keys == abstract_universe.keys)
            })
        {
            return Err(TransferSettlementRefusal::Binding("refinement population mapping"));
        }
    }
    let settled = TransferSettlement::from_settled_facts(
        &facts,
        stutter_closure,
        [
            (
                facts.refinement_identity.clone(),
                TransferPremiseValue::of(premises[0].1.value()),
            ),
            (
                facts.abstract_claim_identity.clone(),
                TransferPremiseValue::of(premises[1].1.value()),
            ),
        ],
    );
    settle_transfer_facts(&settled, budget, policy).map_err(TransferSettlementRefusal::Key)
}

#[implements("FR-1030-AC-13")]
fn admit_identity(
    package: &CheckedPackage,
    key: &super::ItemKey,
) -> Result<(), TransferSettlementRefusal> {
    if key.component_package.is_some()
        || !key.assumptions.is_empty()
        || key.correspondence.is_some()
        || !key.premises.is_empty()
    {
        return Err(TransferSettlementRefusal::Binding(
            "ordinary transfer slot qualifiers",
        ));
    }
    let requirements = package
        .checker_record()
        .requirements()
        .get_kind(
            &key.claim,
            filament_checked::model::capability::Capability::TemporalSatisfaction,
        )
        .ok_or(super::KeyWireError)?
        .requirements();
    let extent = match requirements.extent() {
        fsl_semantics::family::ClaimExtent::Bounded => ExtentClass::Bounded,
        fsl_semantics::family::ClaimExtent::Unbounded(_) => ExtentClass::Unbounded,
    };
    if key.extent != extent {
        return Err(TransferSettlementRefusal::Binding("checked claim extent"));
    }
    Ok(())
}

#[implements("FR-1030-AC-13")]
fn admit_record(
    package: &CheckedPackage,
    read: Option<&fsl_package::AdmittedPackageRead<'_>>,
    key: &super::ItemKey,
    record: &TerminalRecord,
    subject: &Value,
) -> Result<bool, TransferSettlementRefusal> {
    let temporal = key.temporal.as_ref().ok_or(super::KeyWireError)?;
    match record.transfer_context() {
        Some(context) => {
            use fsl_replay_base::proof_result::transfer_context::TransferOwner;
            let bound = match context.owner() {
                TransferOwner::Source(graph) => {
                    std::sync::Arc::ptr_eq(graph, &package.shared_graph())
                }
                TransferOwner::Admitted { binding, .. } => read.is_some_and(|read| {
                    std::sync::Arc::ptr_eq(&read.source().shared_graph(), &package.shared_graph())
                        && read.admitted().retains(binding)
                }),
            };
            if !bound {
                return Err(TransferSettlementRefusal::Binding("checked package owner"));
            }
            if context.claim() != &key.claim {
                return Err(TransferSettlementRefusal::Binding("checked obligation"));
            }
            if !context.matches_value(record.value()) {
                return Err(TransferSettlementRefusal::Binding(
                    "proof verdict and certification",
                ));
            }
            if context.stutter_closure() != temporal.stutter_closure {
                return Err(TransferSettlementRefusal::Binding(
                    "stutter-closure selection",
                ));
            }
            if subject.as_object().map(serde_json::Map::len) != Some(3) {
                return Err(TransferSettlementRefusal::Binding("model subject shape"));
            }
            let initial = context
                .initial()
                .iter()
                .map(|document| {
                    json!({
                        "authority": document.authority, "identity": document.identity,
                    })
                })
                .collect::<Vec<_>>();
            if subject.get("initial_states") != Some(&json!(initial))
                || subject.get("proof_bounds") != Some(&json!([]))
            {
                return Err(TransferSettlementRefusal::Binding(
                    "initial states and proof bounds",
                ));
            }
            let selectors = subject
                .get("universes")
                .and_then(Value::as_array)
                .ok_or(super::KeyWireError)?
                .iter()
                .map(|value| {
                    if value.as_object().map(serde_json::Map::len) != Some(2) {
                        return Err(super::KeyWireError);
                    }
                    Ok(fsl_semantics::model::observation::DocumentRef {
                        authority: value
                            .get("authority")
                            .and_then(Value::as_str)
                            .ok_or(super::KeyWireError)?
                            .to_owned(),
                        identity: value
                            .get("identity")
                            .and_then(Value::as_str)
                            .ok_or(super::KeyWireError)?
                            .to_owned(),
                    })
                })
                .collect::<Result<Vec<_>, super::KeyWireError>>()?;
            if selectors
                .iter()
                .any(|selector| SubjectDocuments::get(&context.documents(), selector).is_none())
            {
                return Err(TransferSettlementRefusal::Binding(
                    "universe document provision",
                ));
            }
            let universes = bind_universes(
                selectors,
                context.documents(),
                package.checker_record().source_packages(),
            )
            .map_err(TransferSettlementRefusal::Universe)?;
            if universes != context.universes() {
                return Err(TransferSettlementRefusal::Binding(
                    "admitted population universes",
                ));
            }
            Ok(context.stutter_closure())
        }
        None if record.value().certification() == Some(Certification::Certified) => Err(
            TransferSettlementRefusal::Binding("checked premise custody"),
        ),
        None => Ok(temporal.stutter_closure),
    }
}

#[implements("FSpec-FR-820-AC-1")]
fn transfer_decision(
    request: &TransferSettlement,
    budget: Budget,
) -> Result<(PlannerValue, Option<PlannerCause>, Option<Certification>), super::KeyWireError> {
    if budget.max_work < TRANSFER_WORK {
        return Ok((
            PlannerValue::Incomplete,
            Some(PlannerCause::WorkLimit {
                value: budget.max_work,
            }),
            None,
        ));
    }
    if !request.step_for_step.holds() {
        if let Some(operator) = &request.fragment_operator {
            return Ok(not_preserving(TransferReason::Fragment {
                operator: operator.clone(),
            }));
        }
    }
    if !request.fairness_implied {
        let constraint = request
            .unimplied_constraint
            .clone()
            .ok_or(super::KeyWireError)?;
        return Ok(not_preserving(TransferReason::Fairness { constraint }));
    }
    if request.liveness && !request.stutter_closure {
        return Ok(not_preserving(TransferReason::StutterClosure));
    }
    for (slot, (_, value)) in request.premises.iter().enumerate() {
        if let TransferPremiseValue::Other(result) = value {
            return Ok((
                PlannerValue::Inconclusive,
                Some(PlannerCause::Inconclusive(
                    InconclusiveCause::PremiseUnproved {
                        premise: u64::try_from(slot).map_err(|_| super::KeyWireError)?,
                        result: PremiseOutcome::Label(*result),
                    },
                )),
                None,
            ));
        }
    }
    let certification =
        fold_certifications(
            request
                .premises
                .iter()
                .filter_map(|(_, premise)| match premise {
                    TransferPremiseValue::Proved(certification) => Some(*certification),
                    TransferPremiseValue::Other(_) => None,
                }),
        );
    Ok((PlannerValue::Proved, None, Some(certification)))
}

fn not_preserving(
    reason: TransferReason,
) -> (PlannerValue, Option<PlannerCause>, Option<Certification>) {
    (
        PlannerValue::Inconclusive,
        Some(PlannerCause::Inconclusive(
            InconclusiveCause::TransferNotPreserving { reason },
        )),
        None,
    )
}

fn transfer_record(request: &TransferSettlement) -> Result<Value, super::KeyWireError> {
    let fragment = match &request.fragment_operator {
        Some(operator) => json!({"class": "position-counting", "operator": operator}),
        None => json!({"class": "stutter-invariant"}),
    };
    let fairness = match (&request.fairness_implied, &request.unimplied_constraint) {
        (true, _) => json!({"implied": true}),
        (false, Some(constraint)) => json!({
            "implied": false,
            "constraint": fairness_value(constraint)?
        }),
        (false, None) => return Err(super::KeyWireError),
    };
    Ok(json!({
        "refinement": node_key_to_json(&request.refinement)?,
        "clause": node_key_to_json(&request.clause)?,
        "subject": request.subject,
        "premises": request.premises.iter().enumerate().map(|(slot, (identity, _))| {
            json!({"slot": slot, "identity": identity})
        }).collect::<Vec<_>>(),
        "step_for_step": serde_json::to_value(&request.step_for_step)
            .map_err(|_| super::KeyWireError)?,
        "fragment": fragment,
        "fairness": fairness,
        "premise_form": if request.liveness {
            if request.stutter_closure { "stutter-closure" } else { "maximal" }
        } else { "safety" },
    }))
}
