// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1039, FR-107, FR-109: a state clause a checked package carries, run over
//! the snapshot or invocation its selection names.
//!
//! The package route reads the clause from the package's own nodes: its name
//! from the `claim_names` row, its body from the admitted projection. What it
//! shares with the source route is everything that is not a read of the
//! checked graph: FR-106's admission (`admit_observations`), the evaluator's
//! refusals ([`super::state_clause_failure`]), the outcome conversion
//! ([`super::super::call::convert_outcome_resolving`]) and the report's basis,
//! witness and counterexample ([`super::settle_state_clause_report`]). Only the
//! three derivations that walk the clause body (the named populations it reads,
//! its consequent source events and its separating witness) have a package form
//! here, over the admitted projection.

use std::collections::BTreeMap;

use filament_checked::node::{Connective, NodeKind};
use filament_exact::{Meter, ScalarLimits};
use filament_semantic_value::temporal::StateClauseKind;
use fsl_eval::value::{CheckedPackageEvaluation, ClauseEvaluation, QualifiedName};
use fsl_foundation::source::Source;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::clause_observation::Observation;
use fsl_semantics::model::intake::PackageInput;
use fsl_semantics::model::observation::{
    admit_observations, ClauseFacts, ClauseSelection, ClauseSelectionInput, DocumentRef,
    ModelSelections, ObservationLimits, OperationFacts, Provisions,
};
use ix_trace_rs::implements;

use super::{
    settle_state_clause_report, state_clause_failure, undecided_report, ClauseDisposition,
    ClauseRunReport, ClauseRunUsage, ConsequentEventRefusal, ConsequentSourceEvent,
    ConsequentSourceEvents, ConsequentState, PackageSelectionNotRead, RunBinding, RunRefusal,
    StateClauseSettlement,
};

/// One state clause a checked package carries, run over one selection.
pub struct PackageStateClauseRequest<'a, 'p> {
    /// The package whose nodes carry the clause.
    pub package: &'a fsl_package::BarePackage<'p>,
    /// The package's model-check input: its types, operations, model
    /// selections and clock tables.
    pub input: &'a crate::PackageModelCheckInput<'a>,
    /// The domain packages the package selects.
    pub packages: &'a PackageInput,
    /// The limits admission re-normalizes the domain packages under.
    pub model_limits: ModelNormalizationLimits,
    /// The snapshot documents the selection names.
    pub snapshots: &'a BTreeMap<DocumentRef, Vec<u8>>,
    /// The invocation documents the selection names.
    pub invocations: &'a BTreeMap<DocumentRef, Vec<u8>>,
    /// FR-106's observation limits.
    pub observation_limits: ObservationLimits,
    /// The evaluation meter's accounting limits.
    pub accounting: ScalarLimits,
    /// The selection: the clause's name and the document it reads.
    pub selection: &'a ClauseSelection,
    /// The caller's path for the current snapshot, when retained.
    pub snapshot_path: Option<&'a str>,
    /// Caller-admitted sources, used only to render regions.
    pub sources: &'a [Source],
}

fn not_read(reason: impl Into<String>) -> PackageSelectionNotRead {
    PackageSelectionNotRead::Selection {
        member: "clause.selection",
        reason: reason.into(),
    }
}

/// FR-109 over a state clause the package carries: admit the selection by
/// FR-106, evaluate the clause once under a fresh meter and report as the
/// source route reports.
///
/// # Errors
///
/// [`PackageSelectionNotRead`] when the package's state-clause rows or the
/// clause's node do not read.
#[implements("FR-1039-AC-14", "FR-109-AC-1")]
pub fn run_package_state_clause(
    request: &PackageStateClauseRequest<'_, '_>,
) -> Result<Box<ClauseRunReport>, PackageSelectionNotRead> {
    let selection = request.selection;
    let declarations = request
        .package
        .state_clause_declarations()
        .map_err(|failure| not_read(format!("the state clauses do not read: {failure:?}")))?;
    let Some(declaration) = declarations
        .iter()
        .find(|declaration| declaration.name == selection.name)
    else {
        let mut report = undecided_report(ClauseDisposition::MissingName {
            name: selection.name.clone(),
        });
        report.binding = Some(Box::new(RunBinding::of_admitted_package(
            request.package.package(),
        )));
        return Ok(Box::new(report));
    };
    let clause = request
        .package
        .project_state_clause(&declaration.identity, &declaration.name)
        .map_err(|failure| match &failure {
            fsl_package::BareSelectionFailure::Unsupported(view) => match view.reason() {
                fsl_package::UnsupportedReason::MissingOperationProjection { operation } => {
                    PackageSelectionNotRead::UnsupportedOperation {
                        operation: operation.clone(),
                        reason: view.reason().name(),
                    }
                }
                _ => not_read(format!("the clause does not read: {failure:?}")),
            },
            _ => not_read(format!("the clause does not read: {failure:?}")),
        })?;
    let projection = clause.projection();
    let input = request.input.as_inner();
    let operation = declaration
        .operation
        .as_ref()
        .map(|operation| {
            input
                .operations
                .declared_by(operation.declaring.clone())
                .iter()
                .find(|declared| declared.name() == operation.operation)
                .map(|declared| OperationFacts {
                    declaring: operation.declaring.clone(),
                    declaration: declared.clone(),
                })
                .ok_or_else(|| not_read("the clause's operation is not declared"))
        })
        .transpose()?;
    let facts = ClauseFacts {
        identity: declaration.identity.clone(),
        kind: match declaration.observation {
            Observation::Current if declaration.invariant => StateClauseKind::Invariant,
            Observation::Current => StateClauseKind::Constraint,
            Observation::Pre => StateClauseKind::Precondition,
            Observation::Post => StateClauseKind::Postcondition,
        },
        context: declaration.context.clone(),
        operation,
        operations: input.operations.clone(),
        named_populations: named_reads(projection),
    };
    let mut models = ModelSelections::new(input.model_selections, input.source_packages)
        .with_clock_places(input.timed_models);
    if let Some(table) = input.clock_declarations {
        models = models.with_clock_declaration_table(table);
    }
    let mut report = match admit_observations(
        models,
        input.types,
        &facts,
        request.packages,
        request.model_limits,
        &Provisions {
            snapshots: request.snapshots,
            invocations: request.invocations,
        },
        selection,
        request.observation_limits,
    ) {
        Ok(observations) => {
            let mut meter = Meter::new(request.accounting);
            let qualified = QualifiedName::unqualified(&selection.name)
                .map_err(|_| not_read("the clause name is not one identifier"))?;
            let mut derived = None;
            let mut consequent_source_events = ConsequentSourceEvents::Unavailable;
            let disposition = match request.package.evaluate_clause_with_observation(
                &qualified,
                &observations,
                &mut meter,
                None,
            ) {
                Ok(evaluation) => {
                    consequent_source_events =
                        derive_consequent_source_events(request.package, projection, &evaluation);
                    match crate::witness::derive_package_separating_witness(projection, &evaluation)
                    {
                        Err(fault) => ClauseDisposition::EvaluateFault(fault),
                        Ok(witness) => {
                            derived = witness;
                            let package = request.package;
                            match super::super::call::convert_outcome_resolving(
                                evaluation.evaluation,
                                |location| {
                                    projection
                                        .source_at_location(package, location)
                                        .ok()
                                        .flatten()
                                },
                                request.sources,
                            ) {
                                Ok(outcome) => ClauseDisposition::Evaluate(outcome),
                                Err(refusal) => match *refusal {
                                    RunRefusal::Fault(fault) => {
                                        ClauseDisposition::EvaluateFault(fault)
                                    }
                                    other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                                },
                            }
                        }
                    }
                }
                Err(failure) => state_clause_failure(failure),
            };
            settle_state_clause_report(
                undecided_report(disposition),
                StateClauseSettlement {
                    derived,
                    consequent_source_events,
                    selection,
                    meter: &meter,
                    admission: observations.usage,
                },
            )
        }
        Err(failure) => undecided_report(match &selection.input {
            ClauseSelectionInput::Current { snapshot, .. } => {
                ClauseDisposition::SnapshotAdmission {
                    failure,
                    document: snapshot.clone(),
                    path: request.snapshot_path.map(str::to_owned),
                }
            }
            _ => ClauseDisposition::Admit(failure),
        }),
    };
    report.binding = Some(Box::new(RunBinding::of_admitted_state_clause(
        request.package.package(),
        &declaration.identity,
        &declaration.claim,
    )));
    Ok(Box::new(report))
}

/// FR-391 "Evaluation": each domain-package population the clause body names,
/// by its declaration identity, with the observation it is read at, in body
/// order and once each.
fn named_reads(projection: &fsl_package::ReaderProtocolProjection) -> Vec<(String, Observation)> {
    let pre: Vec<_> = projection.pre_read_locations().into_iter().collect();
    let mut reads: Vec<(String, Observation)> = Vec::new();
    let mut stack = vec![projection.root()];
    while let Some(node) = stack.pop() {
        if let Some(NodeKind::AllInstances { population } | NodeKind::Lookup { population, .. }) =
            projection.kind(node)
        {
            if let Some(NodeKind::NamedPopulation { population, .. }) = projection.kind(*population)
            {
                let observation = if projection
                    .location(node)
                    .is_some_and(|location| pre.contains(location))
                {
                    Observation::Pre
                } else {
                    Observation::Current
                };
                let read = (population.node.clone(), observation);
                if !reads.contains(&read) {
                    reads.push(read);
                }
            }
        }
        stack.extend(projection.children(node).unwrap_or_default().iter().rev());
    }
    reads
}

/// FR-109's consequent source events of the clause, over the admitted
/// projection: one per authored implication, with the state native evaluation
/// observed, as [`super::derive_consequent_source_events`] derives them from
/// the checked body.
fn derive_consequent_source_events(
    package: &fsl_package::BarePackage<'_>,
    projection: &fsl_package::ReaderProtocolProjection,
    evaluation: &ClauseEvaluation,
) -> ConsequentSourceEvents {
    let decision_at = |node: usize| {
        if let Some(location) = projection.location(node) {
            evaluation.decision(location)
        } else {
            projection
                .runtime_position(node)
                .and_then(|position| evaluation.runtime_decision(position))
        }
    };
    let mut events = Vec::new();
    // (node, provably unreached, under a binder)
    let mut pending = vec![(projection.root(), false, false)];
    while let Some((node, unreached, binder)) = pending.pop() {
        let Some(kind) = projection.kind(node) else {
            return ConsequentSourceEvents::Unavailable;
        };
        let decision = decision_at(node);
        // The operand position the node's recorded decision proves skipped.
        let skipped_child = match kind {
            NodeKind::Connective(Connective::Implies | Connective::And, _, _, _) => {
                (decision == Some(false)).then_some(1)
            }
            NodeKind::Connective(Connective::Or, _, _, _) => (decision == Some(true)).then_some(1),
            NodeKind::If { .. } => decision.map(|taken| if taken { 2 } else { 1 }),
            _ => None,
        };
        if !unreached
            && matches!(
                kind,
                NodeKind::Call { .. } | NodeKind::ImportedCall { .. } | NodeKind::Dispatch { .. }
            )
        {
            return ConsequentSourceEvents::Refused(ConsequentEventRefusal::CalledFunction);
        }
        if let NodeKind::Connective(Connective::Implies, _, _, consequent) = kind {
            let state = if unreached {
                ConsequentState::NotReached
            } else if binder {
                return ConsequentSourceEvents::Refused(ConsequentEventRefusal::UnderBinder);
            } else {
                match decision {
                    Some(true) => ConsequentState::Entered,
                    Some(false) => ConsequentState::Skipped,
                    None => {
                        return ConsequentSourceEvents::Refused(
                            ConsequentEventRefusal::DecisionNotRecorded,
                        );
                    }
                }
            };
            let region = |node: usize| {
                projection
                    .location(node)
                    .and_then(|location| projection.source_at_location(package, location).ok())
                    .flatten()
            };
            let (Some(implication), Some(consequent)) = (region(node), region(*consequent)) else {
                return ConsequentSourceEvents::Refused(
                    ConsequentEventRefusal::SourceRegionUnavailable,
                );
            };
            events.push(ConsequentSourceEvent {
                occurrence: None,
                context: None,
                index: events.len(),
                implication,
                consequent,
                state,
            });
        }
        let child_binder = binder
            || matches!(
                kind,
                NodeKind::Query { .. } | NodeKind::Fold { .. } | NodeKind::Seq { .. }
            );
        for (position, child) in projection
            .children(node)
            .unwrap_or_default()
            .iter()
            .copied()
            .enumerate()
            .rev()
        {
            pending.push((
                child,
                unreached || skipped_child == Some(position),
                child_binder,
            ));
        }
    }
    ConsequentSourceEvents::Produced(events)
}

/// FR-867, FR-1039: the refusal a function claim over a package gets before
/// any admission, or `None` when `name` selects a Boolean function (or one
/// whose refusal the call itself reports). A package holds no source, so
/// `NotAPredicate` names the declared result in checker spelling and no
/// source position.
#[implements("FR-1039-AC-15")]
pub fn package_function_claim_refusal(
    package: &fsl_package::BarePackage<'_>,
    name: &str,
) -> Option<Box<ClauseRunReport>> {
    use fsl_package::BareSelectionFailure;
    let bound = |disposition| {
        let mut report = undecided_report(disposition);
        report.binding = Some(Box::new(RunBinding::of_admitted_package(package.package())));
        Box::new(report)
    };
    let not_a_predicate = |actual: String| {
        bound(ClauseDisposition::NotAPredicate {
            name: name.to_owned(),
            actual,
            result_type_locus: None,
        })
    };
    match package.project_function(name) {
        Ok(None) => Some(bound(ClauseDisposition::MissingName {
            name: name.to_owned(),
        })),
        Ok(Some(projection)) => {
            let selected = projection.selected_function()?;
            (!matches!(selected.result_type, filament_exact::ValueType::Boolean))
                .then(|| not_a_predicate(super::checker_type_spelling(selected.result_type)))
        }
        Err(BareSelectionFailure::FunctionResultType { .. }) => {
            Some(not_a_predicate("unknown".to_owned()))
        }
        Err(_) => None,
    }
}

/// FR-109, FR-1039: the report of a function claim a package call ran:
/// the call's outcome as the clause report's disposition, the snapshot's
/// admission usage and the call meter's charges as its usage.
#[implements("FR-1039-AC-15")]
pub fn package_function_claim_report(
    called: super::super::package_call::PackageCallResult,
    admission: fsl_semantics::model::observation::AdmissionUsage,
    package: &filament_contract_model::CheckedPackageV2,
) -> Box<ClauseRunReport> {
    use super::super::call::{CallOutcome, CallValue};
    let disposition = match called.outcome {
        Ok(CallOutcome::Completed(CallValue::Written(form))) => {
            // A canonical package call writes a Boolean as a typed canonical
            // value; a function claim reads it as the Boolean it is.
            let boolean = (form.get("type").and_then(serde_json::Value::as_str) == Some("boolean"))
                .then(|| form.get("value").and_then(serde_json::Value::as_bool))
                .flatten();
            ClauseDisposition::Evaluate(CallOutcome::Completed(match boolean {
                Some(held) => CallValue::Boolean(held),
                None => CallValue::Written(form),
            }))
        }
        Ok(outcome) => ClauseDisposition::Evaluate(outcome),
        Err(refusal) => match *refusal {
            RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
        },
    };
    let mut report = undecided_report(disposition);
    report.usage = ClauseRunUsage::from_evaluation(called.evaluation.as_ref(), admission);
    report.binding = Some(Box::new(RunBinding::of_admitted_package(package)));
    Box::new(report)
}

/// FR-109, FR-1039: the report of a function claim whose snapshot FR-106
/// refused: the source route's `SnapshotAdmission` disposition, naming the
/// document and the caller's path for it.
#[implements("FR-1039-AC-15")]
pub fn package_function_claim_snapshot_refusal(
    failure: fsl_semantics::model::observation::AdmissionFailure,
    document: DocumentRef,
    path: Option<String>,
    package: &filament_contract_model::CheckedPackageV2,
) -> Box<ClauseRunReport> {
    let mut report = undecided_report(ClauseDisposition::SnapshotAdmission {
        failure,
        document,
        path,
    });
    report.binding = Some(Box::new(RunBinding::of_admitted_package(package)));
    Box::new(report)
}
