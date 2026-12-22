// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820's transfer-item settlement after its checked declaration and two
//! premises have been admitted.

use filament_exact::NodeKey;
use filament_semantic_value::fairness::FairnessConstraint;
use filament_semantic_value::provenance::OccurrenceKey;
use super::key::node_value;
use fsl_foundation::wire_format::WireFormat;
use fsl_package::CheckedPackage;
use fsl_replay_base::certificate::subject::vocabulary::SubjectBinding;
use fsl_replay_base::proof_result::subject_universes::{bind_universes, SubjectDocuments};
use fsl_semantics::check::ExtentClass;
use ix_trace_rs::implements;
use serde_json::{json, Value};

mod facts;
mod premise;
mod subjects;
pub use premise::{read_supplied_transfer_premise, SuppliedTransferPremise, TransferPremise};
pub use subjects::{admit_transfer_subjects, AdmittedTransferSubjects};

use super::settle::under_policy;
use super::step_for_step::StepForStep;
use super::{
    settle::{fairness_value, fold_certifications, label_str},
    PlannerCause, PlannerValue,
};
use fsl_replay_base::proof_result::{
    Certification, CertificationPolicy, InconclusiveCause, PremiseOutcome,
    TransferReason,
};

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

use fsl_replay_settle::settle::premise::TransferPremiseValue;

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
    policy: CertificationPolicy,
) -> Result<SettledTransfer, super::KeyWireError> {
    let transfer = transfer_record(request)?;
    let (value, cause, certification) = transfer_decision(request)?;
    let (value, cause, certification) =
        under_policy(policy, value, cause.map(std::sync::Arc::new), certification);
    let mut result = json!({
        "format": WireFormat::PlannerResult.as_str(),
        "item": {"role": "transfer", "node": node_value(&request.refinement)?},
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
    /// Original initialization admission, including its stable catalog cause.
    #[error("{side} initial {index}: {source}")]
    Model {
        /// The concrete or abstract side being initialized.
        side: &'static str,
        /// The selected initial state's index.
        index: usize,
        /// The original model admission refusal.
        #[source]
        source: fsl_semantics::model::observation::AdmissionFailure,
    },
    /// Original strict explicit-universe admission.
    #[error("{side} universe: {source}")]
    SelectedUniverse {
        /// The concrete or abstract side whose universe was selected.
        side: &'static str,
        /// The original explicit-universe selection refusal.
        #[source]
        source: fsl_replay_base::proof_result::subject_universes::UniverseSelectionRefusal,
    },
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
    /// The route's bounds, storage or cancellation stopped a subject's
    /// admission; the kernel stop is kept as it arose.
    #[error("transfer subject admission stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

/// The declaration identities requested for one transfer settlement.
pub struct TransferClauseSelection<'refinement, 'clause> {
    /// The refinement declaration's node key in the checked package.
    pub refinement: &'refinement NodeKey,
    /// The abstract temporal clause's occurrence, including its origin.
    pub clause: &'clause OccurrenceKey,
}

/// Settle a transfer from its owning checked declarations and original
/// terminal records. Premise keys select and spell slots; they confer no
/// in-process proof or stutter-closure authority.
/// The concrete and abstract subject bindings are the selected request inputs.
/// Every origin is matched against them; they grant no native proof custody.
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
/// Refuses a missing declaration, a mismatched slot, or a native record
/// proof without its unchanged original checked-obligation custody. Nonproof
/// records retain their unproved slot outcome after subject admission.
#[implements(
    "FR-1030-AC-3",
    "FR-1030-AC-13",
    "FR-1030-AC-11",
    "FSpec-FR-820-AC-3",
    "FSpec-FR-820-AC-4"
)]
pub fn settle_transfer(
    package: &CheckedPackage,
    selection: TransferClauseSelection<'_, '_>,
    premises: [TransferPremise<'_>; 2],
    subjects: &AdmittedTransferSubjects<'_, '_>,
    policy: CertificationPolicy,
    read: Option<&fsl_package::AdmittedPackageRead<'_>>,
) -> Result<SettledTransfer, TransferSettlementRefusal> {
    let TransferClauseSelection { refinement, clause } = selection;
    subjects.poll()?;
    let graph = package.checker_record();
    if !std::sync::Arc::ptr_eq(&package.shared_graph(), &subjects.package.shared_graph())
        || refinement != &subjects.refinement
    {
        return Err(TransferSettlementRefusal::Binding("selected subject owner"));
    }
    for premise in premises {
        subjects.poll()?;
        admit_identity(package, premise.parts().0)?;
    }
    let [refinement_premise, claim_premise] = premises;
    let [concrete_binding, abstract_binding] = subjects.bindings;
    let (refinement_key, refinement_record) = refinement_premise.parts();
    let (claim_key, claim_record) = claim_premise.parts();
    let (declaration, refinement_facts) = graph
        .refinement_emitting(refinement)
        .ok_or(super::KeyWireError)?;
    // FR-630 resolves the request spelling `refinement` to the temporal
    // capability; its temporal item kind distinguishes the refinement.
    if refinement_facts.requirement_occurrence() != Some(&refinement_key.claim)
        || refinement_key.kind != super::ClaimKind::TemporalSatisfaction
        || &claim_key.claim != clause
        || claim_key.kind != super::ClaimKind::TemporalSatisfaction
    {
        return Err(TransferSettlementRefusal::Binding(
            "checked refinement/clause slot",
        ));
    }
    let concrete_temporal = refinement_key
        .temporal
        .as_ref()
        .ok_or(super::KeyWireError)?;
    if concrete_temporal.item_kind != super::TemporalItemKind::Refinement
        || !concrete_temporal.fairness.is_empty()
        || concrete_temporal.stutter_closure
    {
        return Err(TransferSettlementRefusal::Binding("concrete item kind"));
    }
    let subject = serde_json::from_str(&concrete_temporal.subject)
        .map_err(TransferSettlementRefusal::Subject)?;
    let temporal = claim_key.temporal.as_ref().ok_or(super::KeyWireError)?;
    if temporal.item_kind != super::TemporalItemKind::Formula {
        return Err(TransferSettlementRefusal::Binding("abstract item kind"));
    }
    let abstract_subject =
        serde_json::from_str(&temporal.subject).map_err(TransferSettlementRefusal::Subject)?;
    let identities = [refinement_key.to_wire()?, claim_key.to_wire()?];
    let mut selected_node = None;
    for candidate in graph.checked().temporal_clauses() {
        subjects.poll()?;
        if candidate.identity() == clause.node() && candidate.claim() == clause.origin() {
            selected_node = Some(candidate);
            break;
        }
    }
    let node = selected_node.ok_or(super::KeyWireError)?;
    let mut fairness = Vec::new();
    for constraint in node.clause().fairness() {
        subjects.poll()?;
        fairness.push(super::FairnessKey::of(constraint)?);
    }
    for next in 1..fairness.len() {
        let mut cursor = next;
        while cursor > 0 {
            subjects.poll()?;
            if fairness[cursor] >= fairness[cursor - 1] {
                break;
            }
            fairness.swap(cursor, cursor - 1);
            cursor -= 1;
        }
    }
    if temporal.fairness != fairness {
        return Err(TransferSettlementRefusal::Binding(
            "abstract fairness identity",
        ));
    }
    let (stutter_closure, _) = admit_record(
        package,
        read,
        claim_premise,
        &abstract_subject,
        abstract_binding,
        &subjects.bounds,
    )?;
    let (_, subject) = admit_record(
        package,
        read,
        refinement_premise,
        &subject,
        concrete_binding,
        &subjects.bounds,
    )?;
    let facts = TransferFacts::from_package(package, refinement, clause, subject, identities)?;
    if let Some(refinement) = refinement_record.transfer_context() {
        if refinement.abstract_initial() != Some(abstract_binding.initial.as_slice()) {
            return Err(TransferSettlementRefusal::Binding(
                "abstract initial document references",
            ));
        }
        let mut initial_mismatch = false;
        for document in &abstract_binding.initial {
            subjects.poll()?;
            initial_mismatch |= SubjectDocuments::get(&refinement.documents(), document)
                != abstract_binding.snapshots.get(document).map(Vec::as_slice)
                || SubjectDocuments::get(&refinement.documents(), document).is_none();
            if initial_mismatch {
                break;
            }
        }
        if initial_mismatch {
            return Err(TransferSettlementRefusal::Binding(
                "abstract initial document contents",
            ));
        }
    }
    let mut population_mismatch = declaration.populations().len() != abstract_binding.universes.len();
    for row in declaration.populations() {
        subjects.poll()?;
        let mut concrete = None;
        for universe in &concrete_binding.universes {
            subjects.poll()?;
            if &universe.population == row.concrete_population() {
                concrete = Some(universe);
                break;
            }
        }
        let mut abstract_universe = None;
        for universe in &abstract_binding.universes {
            subjects.poll()?;
            if &universe.population == row.abstract_population() {
                abstract_universe = Some(universe);
                break;
            }
        }
        population_mismatch |= !matches!((concrete, abstract_universe), (Some(concrete), Some(abstract_universe)) if concrete.keys == abstract_universe.keys);
        if population_mismatch {
            break;
        }
    }
    if population_mismatch {
            return Err(TransferSettlementRefusal::Binding("refinement population mapping"));
        }
    let settled = TransferSettlement::from_settled_facts(
        &facts,
        stutter_closure,
        [
            (
                facts.refinement_identity.clone(),
                refinement_record.value(),
            ),
            (
                facts.abstract_claim_identity.clone(),
                claim_record.value(),
            ),
        ],
    );
    settle_transfer_facts(&settled, policy).map_err(TransferSettlementRefusal::Key)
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

#[implements(
    "FR-1030-AC-3",
    "FR-1030-AC-13",
    "FSpec-FR-820-AC-3",
    "FSpec-FR-820-AC-4"
)]
fn admit_record(
    package: &CheckedPackage,
    read: Option<&fsl_package::AdmittedPackageRead<'_>>,
    premise: TransferPremise<'_>,
    subject: &Value,
    binding: &SubjectBinding<'_>,
    bounds: &filament_exact::Bounds,
) -> Result<(bool, Value), TransferSettlementRefusal> {
    let (key, record) = premise.parts();
    let temporal = key.temporal.as_ref().ok_or(super::KeyWireError)?;
    let selected_subject = selected_subject(package, binding, bounds)?;
    if subject != &selected_subject {
        return Err(TransferSettlementRefusal::Binding(
            "original subject selection",
        ));
    }
    if premise.is_supplied() {
        return Ok((temporal.stutter_closure, selected_subject));
    }
    match record.transfer_context() {
        Some(context) => {
            if context.kind != filament_checked::model::capability::Capability::TemporalSatisfaction
                || context.contract.is_some()
            {
                return Err(TransferSettlementRefusal::Binding("temporal premise kind"));
            }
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
            if !record.matches_original() {
                return Err(TransferSettlementRefusal::Binding(
                    "proof verdict and certification",
                ));
            }
            if context.stutter_closure() != temporal.stutter_closure {
                return Err(TransferSettlementRefusal::Binding(
                    "stutter-closure selection",
                ));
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
            let selectors = context.universe_selectors()
                .iter()
                .map(|document| {
                    json!({"authority": document.authority, "identity": document.identity})
                })
                .collect::<Vec<_>>();
            let original_subject = json!({
                "initial_states": initial, "universes": selectors, "proof_bounds": [],
            });
            if subject != &original_subject {
                return Err(TransferSettlementRefusal::Binding(
                    "original subject selection",
                ));
            }
            if binding.initial.iter().any(|document| {
                SubjectDocuments::get(&context.documents(), document)
                    != binding.snapshots.get(document).map(Vec::as_slice)
            }) {
                return Err(TransferSettlementRefusal::Binding(
                    "initial document contents",
                ));
            }
            if context
                .universe_selectors()
                .iter()
                .any(|selector| SubjectDocuments::get(&context.documents(), selector).is_none())
            {
                return Err(TransferSettlementRefusal::Binding(
                    "universe document provision",
                ));
            }
            let universes = bind_universes(
                context.universe_selectors().iter().cloned(),
                context.documents(),
                package.checker_record().source_packages(),
            )
            .map_err(TransferSettlementRefusal::Universe)?;
            if universes != context.universes() {
                return Err(TransferSettlementRefusal::Binding(
                    "admitted population universes",
                ));
            }
            if universes != binding.universes {
                return Err(TransferSettlementRefusal::Binding(
                    "selected population universes",
                ));
            }
            Ok((context.stutter_closure(), original_subject))
        }
        None if matches!(
            record.value(),
            TransferPremiseValue::Other(_)
        ) =>
        {
            Ok((temporal.stutter_closure, selected_subject))
        }
        None => Err(TransferSettlementRefusal::Binding(
            "checked premise custody",
        )),
    }
}

/// Normalize the selected concrete input once for either premise origin.
#[implements("FR-1030-AC-3", "FR-1030-AC-13", "FSpec-FR-820-AC-3")]
fn selected_subject(
    package: &CheckedPackage,
    binding: &SubjectBinding<'_>,
    bounds: &filament_exact::Bounds,
) -> Result<Value, TransferSettlementRefusal> {
    bounds
        .poll()
        .map_err(TransferSettlementRefusal::Stopped)?;
    if binding.initial.is_empty()
        || binding
            .initial
            .iter()
            .chain(&binding.universe_selectors)
            .any(|document| !binding.snapshots.contains_key(document))
    {
        return Err(TransferSettlementRefusal::Binding(
            "selected subject provision",
        ));
    }
    let universes = bind_universes(
        binding.universe_selectors.iter().cloned(),
        SubjectDocuments::from_provision(binding.snapshots),
        package.checker_record().source_packages(),
    )?;
    if universes != binding.universes {
        return Err(TransferSettlementRefusal::Binding(
            "selected population universes",
        ));
    }
    let documents = |references: &[fsl_semantics::model::observation::DocumentRef]| {
        let mut values = Vec::with_capacity(references.len());
        for document in references {
            bounds
                .poll()
                .map_err(TransferSettlementRefusal::Stopped)?;
            values.push(json!({"authority":document.authority,"identity":document.identity}));
        }
        Ok::<_, TransferSettlementRefusal>(values)
    };
    Ok(
        json!({"initial_states":documents(&binding.initial)?,"universes":documents(&binding.universe_selectors)?,"proof_bounds":[]}),
    )
}

#[implements("FSpec-FR-820-AC-1")]
fn transfer_decision(
    request: &TransferSettlement,
) -> Result<(PlannerValue, Option<PlannerCause>, Option<Certification>), super::KeyWireError> {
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
    for (slot, (_, value)) in [0_u64, 1].into_iter().zip(&request.premises) {
        if let TransferPremiseValue::Other(result) = value {
            return Ok((
                PlannerValue::Inconclusive,
                Some(PlannerCause::Inconclusive(
                    InconclusiveCause::PremiseUnproved {
                        premise: slot,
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

#[implements("FSpec-FR-820-AC-1")]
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
        "refinement": node_value(&request.refinement)?,
        "clause": node_value(&request.clause)?,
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
