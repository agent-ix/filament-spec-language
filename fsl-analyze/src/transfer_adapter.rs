// SPDX-License-Identifier: AGPL-3.0-or-later
//! The semantic adapter for native refinement transfer (ADR-043).

use filament_exact::ValueType;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_foundation::Code;
use fsl_replay::planner::{
    read_premise_item, read_result_entry, EntryOrigin, ItemKey, TransferFacts,
    TransferPremiseValue, TransferSettlement,
};
use fsl_replay::planner::{strength_implies, PlannerValue, StepArm, StepForStep, StepRow};
use fsl_replay::{Certification, CertificationPolicy, ItemLabel};
use fsl_semantics::check::{
    AbstractSide, CheckedRefinement, StepClass, StepTarget, TemporalClauseNode, TemporalProfile,
};
use ix_trace_rs::implements;
use serde_json::Value;

use crate::analyze::document::{
    analyze_document, AnalyzeDocumentError, AnalyzeRun, DocumentSelection, ItemSelection,
    ResolvedItem, SubjectSelection,
};
use crate::analyze::{AnalyzeLimits, Engines, SourceProvision, SubjectBinding};

/// Checked declarations selected for one refinement transfer.
pub struct SelectedTransfer<'g> {
    /// The selected checked refinement.
    pub refinement: &'g CheckedRefinement,
    /// Selected temporal clauses, in request order.
    pub clauses: Vec<&'g TemporalClauseNode>,
}

/// A refused checked refinement-transfer selection.
pub struct TransferSelectionRefusal {
    /// The selection stage.
    pub stage: &'static str,
    /// The request member at fault.
    pub member: String,
    /// Stable refusal cause.
    pub cause: &'static str,
    /// Catalogued diagnostic code.
    pub code: Code,
    /// Human-readable refusal message.
    pub message: String,
    /// Structured refusal details.
    pub details: serde_json::Map<String, Value>,
}

fn selection_refusal(
    member: impl Into<String>,
    cause: &'static str,
    code: Code,
    message: impl Into<String>,
) -> TransferSelectionRefusal {
    TransferSelectionRefusal {
        stage: "select",
        member: member.into(),
        cause,
        code,
        message: message.into(),
        details: serde_json::Map::new(),
    }
}

/// Resolve the models, refinement, and temporal claims for a transfer request.
#[implements("FR-1031-AC-2", "FR-1031-AC-3", "FR-1031-AC-5")]
pub fn select_transfer<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    abstract_model: &str,
    concrete_model: &str,
    refinement_name: &str,
    clause_names: &[String],
) -> Result<SelectedTransfer<'g>, TransferSelectionRefusal> {
    for (side, model) in [("abstract", abstract_model), ("concrete", concrete_model)] {
        if graph.model_package_identity(model).is_none() {
            return Err(selection_refusal(
                format!("/refinement_transfer/{side}/model"),
                "missing-name",
                Code::MissingDeclaration,
                format!("no declaration named {model}"),
            ));
        }
    }
    let refinement = graph
        .refinements()
        .iter()
        .find(|refinement| refinement.name() == refinement_name)
        .ok_or_else(|| {
            selection_refusal(
                "/refinement_transfer/refinement",
                "missing-name",
                Code::MissingDeclaration,
                format!("no declaration named {refinement_name}"),
            )
        })?;
    let named = clause_names
        .iter()
        .enumerate()
        .map(|(index, name)| {
            let pointer = format!("/refinement_transfer/clauses/{index}");
            match graph
                .temporal_clauses()
                .iter()
                .find(|node| node.clause().name() == name)
            {
                Some(node) => Ok(Some(node)),
                None if declaration_kind(graph, name).is_some() => Ok(None),
                None => Err(selection_refusal(
                    pointer,
                    "missing-name",
                    Code::MissingDeclaration,
                    format!("no declaration named {name}"),
                )),
            }
        })
        .collect::<Result<Vec<_>, TransferSelectionRefusal>>()?;
    let declared_abstract = match refinement.abstract_side() {
        AbstractSide::Model => refinement.abstract_model().to_owned(),
        AbstractSide::Protocol { clause, .. } => {
            format!("{}::{clause}", refinement.abstract_model())
        }
    };
    for (side, selected, declared) in [
        ("abstract", abstract_model, declared_abstract.as_str()),
        ("concrete", concrete_model, refinement.concrete_model()),
    ] {
        if selected != declared {
            let member = format!("/refinement_transfer/{side}/model");
            let mut refusal = selection_refusal(
                member,
                "invalid-value",
                Code::InvalidRuntimeInput,
                format!("selected model is {selected}, but refinement declares {declared}"),
            );
            refusal.details = serde_json::Map::from_iter([
                ("declared".to_owned(), serde_json::json!(declared)),
                ("given".to_owned(), serde_json::json!(selected)),
            ]);
            return Err(refusal);
        }
    }
    let mut clauses = Vec::with_capacity(named.len());
    for (index, (name, node)) in clause_names.iter().zip(named).enumerate() {
        let pointer = format!("/refinement_transfer/clauses/{index}");
        let Some(node) = node else {
            let kind = declaration_kind(graph, name).unwrap_or("declaration");
            return Err(selection_refusal(
                pointer,
                "type-mismatch",
                Code::IllTyped,
                format!("{kind} is not an infinite-trace temporal clause"),
            ));
        };
        let profile = node.clause().profile();
        if profile != TemporalProfile::InfiniteTrace {
            return Err(selection_refusal(
                pointer,
                "type-mismatch",
                Code::IllTyped,
                format!(
                    "temporal clause with profile {} is not an infinite-trace clause",
                    profile.identity()
                ),
            ));
        }
        clauses.push(node);
    }
    let abstract_package = &refinement.abstract_model_selection().identity;
    for (index, node) in clauses.iter().enumerate() {
        let over_abstract = matches!(
            &node.clause().over().1,
            ValueType::Reference(object) if object.original().package() == abstract_package
        );
        if !over_abstract {
            return Err(selection_refusal(
                format!("/refinement_transfer/clauses/{index}"),
                "invalid-value",
                Code::InvalidRuntimeInput,
                format!(
                    "clause {} is not over the abstract model {abstract_package}",
                    node.clause().name()
                ),
            ));
        }
    }
    Ok(SelectedTransfer {
        refinement,
        clauses,
    })
}

fn declaration_kind(graph: &fsl_semantics::CheckedGraph, name: &str) -> Option<&'static str> {
    if graph.state_clause(name).is_some() {
        Some("state clause")
    } else if graph.protocol(name).is_some() {
        Some("protocol clause")
    } else if graph
        .hyper_clauses()
        .iter()
        .any(|clause| clause.name() == name)
        || graph
            .finite_hyper_clauses()
            .iter()
            .any(|clause| clause.name() == name)
    {
        Some("hyper clause")
    } else {
        graph
            .temporal_clauses()
            .iter()
            .any(|node| node.clause().name() == name)
            .then_some("temporal clause")
    }
}

/// A missing or repeated initial snapshot reference while forming a transfer subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransferSubjectRefusal {
    /// The request member to report.
    pub member: String,
    /// Why the selected snapshot cannot form a subject.
    pub reason: &'static str,
}

/// Build one abstract or concrete transfer subject from the request's observation keys.
#[implements("FR-1031-AC-1")]
pub fn transfer_subject(
    initial: &[String],
    references: &std::collections::BTreeMap<String, DocumentSelection>,
    side: &str,
) -> Result<SubjectSelection, TransferSubjectRefusal> {
    let initial_states = initial
        .iter()
        .enumerate()
        .map(|(index, key)| {
            references
                .get(key)
                .cloned()
                .ok_or_else(|| TransferSubjectRefusal {
                    member: format!("/refinement_transfer/{side}/initial/{index}"),
                    reason: "initial snapshot key is absent from observations",
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(SubjectSelection {
        universes: initial_states.clone(),
        initial_states,
        proof_bounds: Vec::new(),
        protocol: None,
        memory: Vec::new(),
    })
}

/// Encode a transfer subject using the analyze document's wire fields.
pub fn transfer_subject_wire(subject: &SubjectSelection) -> Value {
    serde_json::json!({
        "initial_states": subject.initial_states.iter().map(transfer_selection_wire).collect::<Vec<_>>(),
        "universes": subject.universes.iter().map(transfer_selection_wire).collect::<Vec<_>>(),
        "proof_bounds": subject.proof_bounds,
    })
}

/// Encode a selected observation reference using the analyze document's wire fields.
pub fn transfer_selection_wire(selection: &DocumentSelection) -> Value {
    serde_json::json!({
        "authority": selection.authority,
        "identity": selection.identity,
    })
}

/// Read item selections built for the checked transfer request.
pub fn read_transfer_selections(items: Value) -> Result<Vec<ItemSelection>, serde_json::Error> {
    serde_json::from_value(items)
}

/// Settle the native analyze items used as premises for one refinement transfer.
#[implements("FR-531-AC-69")]
pub fn analyze_transfer_items(
    checked: &fsl_replay::spine::CheckedUnit,
    package: &fsl_package::CheckedPackage,
    binding: SubjectBinding<'_>,
    items: Vec<ResolvedItem>,
    engines: &Engines,
    limits: AnalyzeLimits,
    certification: CertificationPolicy,
    negotiate: &dyn crate::analyze::document::Negotiate,
    cancel: &filament_exact::Cancel,
) -> Result<Option<Vec<Value>>, AnalyzeDocumentError> {
    let mut provision = SourceProvision::default();
    for source in std::iter::once(checked.source()).chain(checked.libraries()) {
        provision.insert(source.reference(), source.text().as_bytes().to_vec());
    }
    let analyzed = analyze_document(
        AnalyzeRun {
            source_observation: None,
            selections: &[],
            package,
            binding,
            provision,
            items,
            engines,
            limits,
            certification,
            invocation: None,
        },
        negotiate,
        cancel,
    )?;
    Ok(analyzed.0.get("items").and_then(Value::as_array).cloned())
}

/// Build and settle one transfer from checked declarations and admitted premises.
#[implements("FR-1030-AC-1", "FR-1030-AC-2")]
pub fn settle_clause(
    package: &str,
    refinement_node: &filament_exact::NodeKey,
    refinement: &CheckedRefinement,
    clause: &TemporalClauseNode,
    subject: Value,
    refinement_identity: Value,
    claim_identity: Value,
    step_for_step: StepForStep,
    stutter_closure: bool,
    refinement_value: TransferPremiseValue,
    claim_value: TransferPremiseValue,
    budget: fsl_replay::planner::Budget,
    certification: CertificationPolicy,
) -> Result<fsl_replay::planner::SettledTransfer, fsl_replay::planner::KeyWireError> {
    let unimplied = clause
        .clause()
        .fairness()
        .iter()
        .find(|needed| !fairness_implies(refinement, needed))
        .cloned();
    let facts = TransferFacts {
        package: package.to_owned(),
        refinement: refinement_node.clone(),
        clause: clause.identity(),
        subject,
        refinement_identity,
        abstract_claim_identity: claim_identity,
        step_for_step,
        fragment_operator: clause.clause().position_counting_operator(),
        fairness_implied: unimplied.is_none(),
        unimplied_constraint: unimplied,
        liveness: matches!(
            clause.clause().property_form(),
            Some(filament_semantic_value::fairness::PropertyForm::Liveness)
        ),
    };
    let settlement = TransferSettlement::from_settled_facts(
        &facts,
        stutter_closure,
        [
            (facts.refinement_identity.clone(), refinement_value),
            (facts.abstract_claim_identity.clone(), claim_value),
        ],
    );
    fsl_replay::planner::settle_transfer(&settlement, budget, certification)
}

/// A supplied transfer premise and its selected slot value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SuppliedPremise {
    /// The settled result value used by the transfer planner.
    pub value: fsl_replay::planner::TransferPremiseValue,
    /// Whether the supplied item was checked over stutter closure.
    pub stutter_closure: bool,
}

/// A refusal while admitting a caller supplied transfer premise.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{message}")]
pub struct SuppliedPremiseRefusal {
    /// The member path to report.
    pub member: String,
    /// The FR-272 code.
    pub code: &'static str,
    /// The FR-272 cause.
    pub cause: &'static str,
    /// The reader's diagnostic message.
    pub message: String,
}

/// Read the result value from a settled analyze record.
#[implements("FSpec-FR-1030-AC-3")]
pub fn analyze_record_value(
    value: &Value,
) -> Result<fsl_replay::planner::TransferPremiseValue, ()> {
    let label: ItemLabel = value
        .pointer("/record/result")
        .cloned()
        .and_then(|result| serde_json::from_value(result).ok())
        .ok_or(())?;
    if label != ItemLabel::Proved {
        return Ok(fsl_replay::planner::TransferPremiseValue::Other(label));
    }
    let certification = value
        .pointer("/record/certification")
        .cloned()
        .and_then(|certification| serde_json::from_value(certification).ok())
        .unwrap_or(Certification::Uncertified);
    Ok(fsl_replay::planner::TransferPremiseValue::Proved(
        certification,
    ))
}

/// Admit a supplied transfer premise against its selected result slot.
#[implements("FSpec-FR-1030-AC-3")]
pub fn admit_supplied_premise(
    value: &Value,
    expected_key: &ItemKey,
    expected_wire: &Value,
    pointer: &str,
) -> Result<SuppliedPremise, SuppliedPremiseRefusal> {
    let refused = |member: String, message: &str| SuppliedPremiseRefusal {
        member,
        code: "invalid_runtime_input",
        cause: "invalid-value",
        message: message.to_owned(),
    };
    let request = value.get("request").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its request item",
        )
    })?;
    let item = read_premise_item(request).map_err(|fault| SuppliedPremiseRefusal {
        member: format!("{pointer}/request{}", fault.pointer),
        code: fault.cause.code(),
        cause: fault.cause.as_str(),
        message: fault.to_string(),
    })?;
    let stutter_closure = item
        .key
        .temporal
        .as_ref()
        .is_some_and(|temporal| temporal.stutter_closure);
    let slot_key = |mut key: ItemKey| {
        if let Some(temporal) = key.temporal.as_mut() {
            temporal.stutter_closure = false;
        }
        key
    };
    if slot_key(item.key) != slot_key(expected_key.clone()) {
        return Err(refused(
            pointer.to_owned(),
            "premise item identity does not match its slot",
        ));
    }
    if request.pointer("/temporal/subject") != expected_wire.pointer("/temporal/subject") {
        return Err(refused(
            pointer.to_owned(),
            "premise item subject does not match the selected subject",
        ));
    }
    let result = value.get("result").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its result entry",
        )
    })?;
    let entry = read_result_entry(result, 0, EntryOrigin::FirstParty)
        .map_err(|fault| SuppliedPremiseRefusal {
            member: format!("{pointer}/result{}", fault.pointer),
            code: fault.cause.code(),
            cause: fault.cause.as_str(),
            message: fault.to_string(),
        })?
        .read_from_bytes();
    Ok(SuppliedPremise {
        value: fsl_replay::planner::TransferPremiseValue::of(entry.record.value()),
        stutter_closure,
    })
}

/// FSpec FR-1030-AC-2: explain the first checked-refinement row that prevents
/// step-for-step correspondence, after accounting for dense time.
#[implements("FR-1030-AC-2")]
pub fn step_for_step_fact(refinement: &CheckedRefinement, dense: bool) -> StepForStep {
    step_for_step_value(refinement.is_step_for_step(dense), dense, || {
        let row = refinement.steps().iter().find(|row| {
            !matches!(&row.class, StepClass::Operation(_))
                || !matches!(&row.target, StepTarget::Abstract { .. })
        })?;
        let operation = row.concrete_operation().map(|(ty, name)| {
            let node = ty.original().node();
            format!(
                "{}::{}::{name}",
                refinement.concrete_model(),
                node.rsplit('/').next().unwrap_or(node)
            )
        });
        let arm = match &row.target {
            StepTarget::Stutter => StepArm::Stutter,
            StepTarget::Any => StepArm::Any,
            StepTarget::Node { .. } => StepArm::Node,
            StepTarget::Abstract { .. } => StepArm::Abstract,
        };
        Some(StepRow { operation, arm })
    })
}

fn step_for_step_value(
    holds: bool,
    dense: bool,
    row: impl FnOnce() -> Option<StepRow>,
) -> StepForStep {
    if holds {
        return StepForStep::Holds;
    }
    if dense {
        return StepForStep::Dense;
    }
    match row() {
        Some(row) => StepForStep::Row(row),
        None => StepForStep::Unexplained,
    }
}

/// Whether the refinement's abstract operation fairness implies `needed`.
pub fn fairness_implies(refinement: &CheckedRefinement, needed: &FairnessConstraint) -> bool {
    refinement.abstract_operation_fairness().any(|supplied| {
        supplied.operation() == needed.operation()
            && strength_implies(
                (supplied.kind(), supplied.granularity()),
                (needed.kind(), needed.granularity()),
            )
    })
}

/// FR-1030-AC-1: a transfer succeeds only when every clause is proved.
#[implements("FR-1030-AC-1")]
pub fn exit_code(mut values: impl Iterator<Item = PlannerValue>) -> u8 {
    if values.all(|value| value == PlannerValue::Proved) {
        0
    } else {
        22
    }
}

#[cfg(test)]
mod tests {
    use fsl_replay::planner::{PlannerValue, StepArm, StepForStep, StepRow};
    use ix_trace_rs::trace;

    use super::{exit_code, step_for_step_value, transfer_subject};

    #[trace("TC-2920", "FR-1030-AC-2")]
    #[test]
    fn dense_time_takes_precedence_without_reading_step_rows() {
        assert_eq!(
            step_for_step_value(false, true, || panic!("no row is read")),
            StepForStep::Dense
        );
    }

    #[trace("TC-2920", "FR-1030-AC-2")]
    #[test]
    fn a_failed_fact_names_only_the_first_supplied_row() {
        let row = StepRow {
            operation: Some("Third::Counter::inc".to_owned()),
            arm: StepArm::Any,
        };
        assert_eq!(
            step_for_step_value(false, false, || Some(row.clone())),
            StepForStep::Row(row)
        );
        assert_eq!(
            step_for_step_value(false, false, || None),
            StepForStep::Unexplained
        );
        assert_eq!(
            step_for_step_value(true, false, || panic!("no row is read")),
            StepForStep::Holds
        );
    }

    #[trace("TC-2920", "FR-1030-AC-1")]
    #[test]
    fn transfer_succeeds_only_when_every_value_is_proved() {
        assert_eq!(
            exit_code([PlannerValue::Proved, PlannerValue::Proved].into_iter()),
            0
        );
        assert_eq!(
            exit_code([PlannerValue::Proved, PlannerValue::Incomplete].into_iter()),
            22
        );
    }

    #[trace("FR-1031-AC-1")]
    #[test]
    fn transfer_subject_requires_every_initial_key_to_name_an_observation() {
        let refusal = transfer_subject(
            &["absent".to_owned()],
            &std::collections::BTreeMap::new(),
            "abstract",
        )
        .expect_err("an initial key absent from observations is refused");
        assert_eq!(refusal.member, "/refinement_transfer/abstract/initial/0");
        assert_eq!(
            refusal.reason,
            "initial snapshot key is absent from observations"
        );
    }
}
