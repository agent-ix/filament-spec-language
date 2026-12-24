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
    settle_state_clause_report, undecided_report, ClauseDisposition, ClauseRunReport,
    ClauseRunUsage, ConsequentSourceEvents, PackageSelectionNotRead, RunBinding, RunRefusal,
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
    /// The value limits every value of the run fits.
    pub accounting: filament_exact::ValueLimits,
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

/// Why a clause projection that did not stop does not read.
fn selection_not_read(failure: &fsl_package::BareSelectionFailure) -> PackageSelectionNotRead {
    match failure {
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
    }
}

/// FR-109 over a state clause the package carries: admit the selection by
/// FR-106, evaluate the clause once under the request's value limits and
/// cancel (the run is its own route root) and report as the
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
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, request.cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    if let Some(cause) = request.cancel.cause() {
        let mut report = undecided_report(ClauseDisposition::ArgumentRefusal(Box::new(
            RunRefusal::Cancelled(cause),
        )));
        report.binding = Some(Box::new(RunBinding::of_admitted_package(
            request.package.package(),
        )));
        return Ok(Box::new(report));
    }
    // A read the route's bounds or cancel stopped is the report's
    // disposition, never a selection that does not read.
    let stopped = |ctx: &fsl_eval::context::EvalContext<'_>, stop: filament_exact::Stop| {
        let mut report = undecided_report(super::stopped_disposition(ctx, stop));
        report.binding = Some(Box::new(RunBinding::of_admitted_package(
            request.package.package(),
        )));
        Box::new(report)
    };
    let declarations = match request
        .package
        .state_clause_declarations(ctx.bounds(), ctx.builder())
    {
        Ok(declarations) => declarations,
        Err(failure) => match failure.stop() {
            Some(stop) => return Ok(stopped(&ctx, stop.clone())),
            None => {
                return Err(not_read(format!(
                    "the state clauses do not read: {failure:?}"
                )))
            }
        },
    };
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
    let clause = match request.package.project_state_clause(
        &declaration.identity,
        &declaration.name,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(clause) => clause,
        Err(failure) => match failure.stop() {
            Some(stop) => return Ok(stopped(&ctx, stop.clone())),
            None => return Err(selection_not_read(&failure)),
        },
    };
    let projection = clause.projection();
    let input = request.input.as_inner();
    let declared = declaration
        .operation
        .as_ref()
        .map(|operation| {
            input
                .operations
                .declared_by(operation.declaring.clone())
                .iter()
                .find(|declared| declared.name() == operation.operation)
                .map(|declared| (operation, declared))
                .ok_or_else(|| not_read("the clause's operation is not declared"))
        })
        .transpose()?;
    // The facts own copies of the operation table and declaration, made under
    // the route's bounds; a stop there is the report's disposition.
    let copied = (|| -> Result<_, filament_exact::Stop> {
        let operation = match declared {
            Some((operation, declared)) => Some(OperationFacts {
                declaring: operation.declaring.clone(),
                declaration: declared.checked_copy(ctx.bounds(), ctx.builder())?,
            }),
            None => None,
        };
        Ok((
            operation,
            input.operations.checked_copy(ctx.bounds(), ctx.builder())?,
        ))
    })();
    let (operation, operations) = match copied {
        Ok(copied) => copied,
        Err(stop) => {
            return Ok(stopped(&ctx, stop));
        }
    };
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
        operations,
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
        ctx.bounds(),
        ctx.builder(),
    );
    let mut report = match (request.cancel.cause(), admission) {
        (Some(cause), _) => undecided_report(ClauseDisposition::ArgumentRefusal(Box::new(
            RunRefusal::Cancelled(cause),
        ))),
        (None, Ok(observations)) => {
            let qualified =
                match QualifiedName::unqualified(&selection.name, ctx.bounds(), ctx.builder()) {
                    Ok(qualified) => qualified,
                    Err(fsl_foundation::qualified_name::QualifiedNameError::Stopped(stop)) => {
                        return Ok(stopped(&ctx, stop));
                    }
                    Err(fsl_foundation::qualified_name::QualifiedNameError::Invalid(_)) => {
                        return Err(not_read("the clause name is not one identifier"));
                    }
                };
            let mut derived = None;
            let mut consequent_source_events = ConsequentSourceEvents::Unavailable;
            let evaluation = request.package.evaluate_clause_with_observation(
                &qualified,
                &observations,
                &mut ctx,
                None,
            );
            let disposition = match (request.cancel.tripped(), evaluation) {
                (Some(cause), _) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
                }
                (None, Ok(mut evaluation)) => {
                    let derived_events = derive_consequent_source_events(
                        request.package,
                        projection,
                        &evaluation,
                        &ctx,
                    );
                    match derived_events {
                        Ok(events) => consequent_source_events = events,
                        Err(stop) => {
                            return Ok(stopped(&ctx, stop));
                        }
                    }
                    match fsl_replay_engine::model_check::derivation::derive_package_separating_witness(
                        projection,
                        &mut evaluation,
                    ) {
                        Err(fsl_replay_engine::model_check::derivation::DerivationError::Fault(
                            fault,
                        )) => ClauseDisposition::EvaluateFault(fault),
                        Err(fsl_replay_engine::model_check::derivation::DerivationError::Stopped(
                            stop,
                        )) => super::stopped_disposition(&ctx, stop),
                        Ok(witness) => {
                            derived = witness;
                            let package = request.package;
                            let region_stop = std::cell::RefCell::new(None);
                            let converted = fsl_replay_spine::spine::call::convert_outcome_resolving(
                                evaluation.evaluation,
                                |location| {
                                    match projection.source_at_location(
                                        package,
                                        location,
                                        ctx.bounds(),
                                        ctx.builder(),
                                    ) {
                                        Ok(region) => region,
                                        Err(failure) => {
                                            if let fsl_package::OccurrenceSourceRefusal::Stopped(stop) = failure {
                                                region_stop.borrow_mut().get_or_insert(stop);
                                            }
                                            None
                                        }
                                    }
                                },
                                request.sources,
                                ctx.route(),
                            );
                            // A stop while resolving a locus is the run's
                            // outcome, never a missing locus.
                            match (region_stop.into_inner(), converted) {
                                (Some(stop), _) => super::stopped_disposition(&ctx, stop),
                                (None, Ok(outcome)) => ClauseDisposition::Evaluate(outcome),
                                (None, Err(refusal)) => match *refusal {
                                    RunRefusal::Fault(fault) => {
                                        ClauseDisposition::EvaluateFault(fault)
                                    }
                                    other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                                },
                            }
                        }
                    }
                }
                (None, Err(failure)) => super::state_clause_failure(failure, &ctx),
            };
            settle_state_clause_report(
                undecided_report(disposition),
                StateClauseSettlement {
                    derived,
                    consequent_source_events,
                    selection,
                    admission: observations.usage,
                },
                &ctx,
            )
        }
        (None, Err(failure)) => undecided_report(super::admission_disposition(
            &ctx,
            failure,
            |failure| match &selection.input {
                ClauseSelectionInput::Current { snapshot, .. } => {
                    ClauseDisposition::SnapshotAdmission {
                        failure,
                        document: snapshot.clone(),
                        path: request.snapshot_path.map(str::to_owned),
                    }
                }
                _ => ClauseDisposition::Admit(failure),
            },
        )),
    };
    report.binding = Some(Box::new(RunBinding::of_admitted_state_clause(
        request.package.package(),
        &declaration.identity,
        &declaration.claim,
    )));
    if report.disposition.truth() == Some(false) {
        report.member_reads = refuted_member_reads(projection, request);
    }
    Ok(Box::new(report))
}

/// The members of the selected object that the clause body reads, each with
/// its typed value in the selected snapshot, in body order and once each. A
/// member the snapshot's object does not carry, or an object the selection
/// does not name, contributes nothing.
fn refuted_member_reads(
    projection: &fsl_package::ReaderProtocolProjection,
    request: &PackageStateClauseRequest<'_, '_>,
) -> Vec<(String, serde_json::Value)> {
    let ClauseSelectionInput::Current {
        snapshot,
        self_object: Some(object),
        ..
    } = &request.selection.input
    else {
        return Vec::new();
    };
    let Some(bytes) = request.snapshots.get(snapshot) else {
        return Vec::new();
    };
    let Ok(document) = serde_json::from_slice::<serde_json::Value>(bytes) else {
        return Vec::new();
    };
    let fields = document
        .get("populations")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter(|population| {
            population
                .get("population")
                .and_then(serde_json::Value::as_str)
                == Some(object.population.as_str())
        })
        .filter_map(|population| population.get("objects")?.as_array())
        .flatten()
        .find(|candidate| {
            candidate.get("key").and_then(serde_json::Value::as_str) == Some(object.key.as_str())
        })
        .and_then(|candidate| candidate.get("fields"));
    let Some(fields) = fields else {
        return Vec::new();
    };
    let mut reads: Vec<(String, serde_json::Value)> = Vec::new();
    let mut stack = vec![projection.root()];
    while let Some(node) = stack.pop() {
        if let Some(NodeKind::Attribute { field, .. }) = projection.kind(node) {
            let name = field.name.as_str();
            if !reads.iter().any(|(read, _)| read == name) {
                if let Some(value) = fields.get(name) {
                    reads.push((name.to_owned(), value.clone()));
                }
            }
        }
        stack.extend(projection.children(node).unwrap_or_default().iter().rev());
    }
    reads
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
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<ConsequentSourceEvents, filament_exact::Stop> {
    let nodes = ProjectionConsequentNodes {
        package,
        projection,
        evaluation,
        ctx,
        stop: std::cell::RefCell::new(None),
    };
    let events = super::consequent_events_over(&nodes);
    // A stop met while resolving a region is the walk's outcome, never a
    // missing region.
    match nodes.stop.into_inner() {
        Some(stop) => Err(stop),
        None => Ok(events),
    }
}

struct ProjectionConsequentNodes<'a, 'p> {
    package: &'a fsl_package::BarePackage<'p>,
    projection: &'a fsl_package::ReaderProtocolProjection,
    evaluation: &'a ClauseEvaluation,
    ctx: &'a fsl_eval::context::EvalContext<'a>,
    /// The first stop met while resolving a region.
    stop: std::cell::RefCell<Option<filament_exact::Stop>>,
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
            self.projection.location(node).and_then(|location| {
                match self.projection.source_at_location(
                    self.package,
                    location,
                    self.ctx.bounds(),
                    self.ctx.builder(),
                ) {
                    Ok(region) => region,
                    Err(failure) => {
                        if let fsl_package::OccurrenceSourceRefusal::Stopped(stop) = failure {
                            self.stop.borrow_mut().get_or_insert(stop);
                        }
                        None
                    }
                }
            })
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
    ctx: &fsl_eval::context::EvalContext<'_>,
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
    match package.project_function(name, ctx.bounds(), ctx.builder()) {
        Ok(None) => Some(bound(ClauseDisposition::MissingName {
            name: name.to_owned(),
        })),
        Ok(Some(projection)) => {
            let selected = projection.selected_function()?;
            if matches!(selected.result_type, filament_exact::ValueType::Boolean) {
                return None;
            }
            // A stop while spelling the declared type is the report's
            // disposition, never a missing refusal.
            Some(
                match super::checker_type_spelling(selected.result_type, ctx) {
                    Ok(actual) => not_a_predicate(actual),
                    Err(stop) => bound(super::stopped_disposition(ctx, stop)),
                },
            )
        }
        Err(BareSelectionFailure::FunctionResultType { .. }) => {
            Some(not_a_predicate("unknown".to_owned()))
        }
        // A read the route stopped is the report's disposition.
        Err(failure) => failure
            .stop()
            .map(|stop| bound(super::stopped_disposition(ctx, stop.clone()))),
    }
}

/// FR-109, FR-1039: the report of a function claim a package call ran:
/// the call's outcome as the clause report's disposition, the snapshot's
/// admission usage as its usage.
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
    report.usage = ClauseRunUsage::from_admission(admission);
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
