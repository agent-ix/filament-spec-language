// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1039, FR-107, FR-109: a state clause a checked package carries, run over
//! the snapshot or invocation its selection names.
//!
//! The package route reads the clause from the package's own nodes: its name
//! from the `claim_names` row, its body from the admitted projection. What it
//! shares with the source route is everything that is not a read of the
//! checked graph: FR-106's admission (`admit_observations`), the evaluator's
//! refusals ([`super::state_clause_failure`]), the outcome conversion
//! ([`fsl_replay_spine::spine::call::convert_outcome_resolving`]) and the report's basis,
//! witness and counterexample ([`super::settle_state_clause_report`]). Only the
//! three derivations that walk the clause body (the named populations it reads,
//! its consequent source events and its separating witness) have a package form
//! here, over the admitted projection.

use fsl_replay_spine::replay_model_input::PackageModelCheckInputExt as _;
use std::collections::BTreeMap;

use filament_checked::model::observation::Observation;
use filament_checked::node::{Connective, NodeKind};
use filament_exact::{Meter, ScalarLimits};
use filament_semantic_value::temporal::StateClauseKind;
use fsl_eval::value::{CheckedPackageEvaluation, ClauseEvaluation};
use fsl_foundation::source::Source;
use fsl_foundation::QualifiedName;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_observations, ClauseFacts, ClauseSelection, ClauseSelectionInput, DocumentRef,
    ModelSelections, ObservationLimits, OperationFacts, Provisions,
};
use ix_trace_rs::implements;

use super::{
    settle_state_clause_report, state_clause_failure, undecided_report, ClauseDisposition,
    ClauseRunReport, ClauseRunUsage,
    ConsequentSourceEvents, PackageSelectionNotRead, RunBinding, RunRefusal,
    StateClauseSettlement,
};

/// One state clause a checked package carries, run over one selection.
pub struct PackageStateClauseRequest<'a, 'p> {
    /// The package whose nodes carry the clause.
    pub package: &'a fsl_package::BarePackage<'p>,
    /// The package's model-check input: its types, operations, model
    /// selections and clock tables.
    pub input: &'a fsl_replay_spine::replay_model_input::PackageModelCheckInput<'a>,
    /// The domain packages the package selects.
    pub packages: &'a ModelPackageInput,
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
    /// Cancellation inherited from the owning route.
    pub cancel: &'a filament_exact::Cancel,
}

fn not_read(reason: impl Into<String>) -> PackageSelectionNotRead {
    PackageSelectionNotRead::selection("clause.selection", reason)
}

/// FR-109 over a state clause the package carries: admit the selection by
/// FR-106, evaluate the clause once under a fresh meter and report as the
/// source route reports.
///
/// # Errors
///
/// [`PackageSelectionNotRead`] when the package's state-clause rows or the
/// clause's node do not read.
#[implements("FR-1039-AC-14", "FR-109-AC-1", "FR-276-AC-7")]
pub fn run_package_state_clause(
    request: &PackageStateClauseRequest<'_, '_>,
) -> Result<Box<ClauseRunReport>, PackageSelectionNotRead> {
    let selection = request.selection;
    if let Some(cause) = request.cancel.cause() {
        let mut report = undecided_report(ClauseDisposition::ArgumentRefusal(Box::new(
            RunRefusal::Cancelled(cause),
        )));
        report.binding = Some(Box::new(RunBinding::of_admitted_package(
            request.package.package(),
        )));
        return Ok(Box::new(report));
    }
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
    let mut models = ModelSelections::new(input.model_selections, input.source_packages);
    if let Some(table) = input.clock_declarations {
        models = models.with_clock_declaration_table(table);
    }
    let admission = admit_observations(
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
    );
    let mut report = match (request.cancel.cause(), admission) {
        (Some(cause), _) => undecided_report(
            ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(
                cause,
            ))),
        ),
        (None, Ok(observations)) => {
            let mut meter = Meter::new(request.accounting).with_cancel(request.cancel.clone());
            let qualified = QualifiedName::unqualified(&selection.name)
                .map_err(|_| not_read("the clause name is not one identifier"))?;
            let mut derived = None;
            let mut consequent_source_events = ConsequentSourceEvents::Unavailable;
            let evaluation = request.package.evaluate_clause_with_observation(
                &qualified,
                &observations,
                &mut meter,
                None,
            );
            let disposition = match (request.cancel.tripped(), evaluation) {
                (Some(cause), _) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
                }
                (None, Ok(evaluation)) => {
                    consequent_source_events =
                        derive_consequent_source_events(request.package, projection, &evaluation);
                    match fsl_replay_engine::model_check::derivation::derive_package_separating_witness(
                        projection,
                        &evaluation,
                    ) {
                        Err(fault) => ClauseDisposition::EvaluateFault(fault),
                        Ok(witness) => {
                            derived = witness;
                            let package = request.package;
                            match fsl_replay_spine::spine::call::convert_outcome_resolving(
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
                (None, Err(failure)) => state_clause_failure(failure),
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
        (None, Err(failure)) => undecided_report(match &selection.input {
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
/// observed, by the walk [`super::consequent_events_over`] makes of the
/// checked body.
#[implements("FR-109-AC-11", "FR-109-AC-12", "FR-109-AC-17")]
fn derive_consequent_source_events(
    package: &fsl_package::BarePackage<'_>,
    projection: &fsl_package::ReaderProtocolProjection,
    evaluation: &ClauseEvaluation,
) -> ConsequentSourceEvents {
    super::consequent_events_over(&ProjectionConsequentNodes {
        package,
        projection,
        evaluation,
    })
}

struct ProjectionConsequentNodes<'a, 'p> {
    package: &'a fsl_package::BarePackage<'p>,
    projection: &'a fsl_package::ReaderProtocolProjection,
    evaluation: &'a ClauseEvaluation,
}

impl super::ConsequentNodes for ProjectionConsequentNodes<'_, '_> {
    type Node = usize;

    fn root(&self) -> usize {
        self.projection.root()
    }

    fn shape(&self, node: usize) -> Option<super::ConsequentShape> {
        use super::ConsequentShape as Shape;
        Some(match self.projection.kind(node)? {
            NodeKind::Connective(Connective::Implies, _, _, _) => Shape::Implies,
            NodeKind::Connective(Connective::And, _, _, _) => Shape::And,
            NodeKind::Connective(Connective::Or, _, _, _) => Shape::Or,
            NodeKind::If { .. } => Shape::If,
            NodeKind::Call { .. } | NodeKind::ImportedCall { .. } | NodeKind::Dispatch { .. } => {
                Shape::Call
            }
            NodeKind::Query { .. } | NodeKind::Fold { .. } | NodeKind::Seq { .. } => Shape::Binder,
            _ => Shape::Other,
        })
    }

    fn decision(&self, node: usize) -> Option<bool> {
        if let Some(location) = self.projection.location(node) {
            self.evaluation.decision(location)
        } else {
            self.projection
                .runtime_position(node)
                .and_then(|position| self.evaluation.runtime_decision(position))
        }
    }

    fn children(&self, node: usize) -> Vec<usize> {
        self.projection
            .children(node)
            .unwrap_or_default().to_vec()
    }

    fn implication_regions(
        &self,
        node: usize,
    ) -> Option<(
        fsl_foundation::source::provenance::SourceRegion,
        fsl_foundation::source::provenance::SourceRegion,
    )> {
        let NodeKind::Connective(Connective::Implies, _, _, consequent) =
            self.projection.kind(node)?
        else {
            return None;
        };
        let region = |node: usize| {
            self.projection
                .location(node)
                .and_then(|location| {
                    self.projection
                        .source_at_location(self.package, location)
                        .ok()
                })
                .flatten()
        };
        Some((region(node)?, region(*consequent)?))
    }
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
    called: fsl_replay_spine::spine::package_call::PackageCallResult,
    admission: fsl_semantics::model::observation::AdmissionUsage,
    package: &filament_contract_model::CheckedPackageV2,
) -> Box<ClauseRunReport> {
    use fsl_replay_spine::spine::call::{CallOutcome, CallValue};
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
