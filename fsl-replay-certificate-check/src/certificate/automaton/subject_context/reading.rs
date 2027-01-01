// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned retained-clause lookup before temporal instancing.

use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSimulationRequest;
use fsl_foundation::diagnostic::StageFailure;
use fsl_package_base::{
    AnalysisEmission, EmissionGraph, EmissionIdentityKind, EmitRefusal, PackageProvision,
    TemporalClockSelection,
};
use fsl_package_read::source_read::resolve_clause_root;
use fsl_package_read::{AdmittedPackages, ClauseRootUnresolved};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

use crate::certificate::package_binding::bind_package_provision;
use crate::certificate::subject::{OwnClause, SubjectPackage};
use fsl_replay_base::model_check::identity::ClauseRootRefusal;

/// Resolve the original checked occurrence's raw `over` member, preserving
/// the held-read, pending-reference and emission/read admission paths.
#[implements("FR-621-AC-31", "FR-338-AC-4", "FR-338-AC-5")]
#[implements("FR-338-AC-27")]
#[implements("FR-337-AC-5")]
pub(crate) fn over_for_run(
    simulation: &ModelSimulationRequest<'_>,
    package: &SubjectPackage<'_>,
    clause: &OwnClause<'_>,
    claim: &OccurrenceKey,
    selections: &[TemporalClockSelection],
    exec: &EvalContext<'_>,
    provision: Option<&PackageProvision>,
) -> Result<(Option<NodeKey>, Vec<Option<NodeKey>>), ClauseRootRefusal> {
    let package = match package {
        SubjectPackage::Source { package, .. } => package,
        SubjectPackage::Package(owner) => {
            super::super::super::clock_selection::validate_package_clock(
                owner,
                clause.clause(),
                claim,
                selections,
                exec,
            )?;
            return root_reading(owner.package().package(), claim, exec);
        }
    };
    let OwnClause::Source(node) = clause else {
        return Err(ClauseRootRefusal::Undeclared {
            name: clause.clause().name().to_owned(),
        });
    };
    let facts = package
        .checker_record()
        .temporal_clause_facts_of(node)
        .ok_or_else(|| ClauseRootRefusal::Undeclared {
            name: clause.clause().name().to_owned(),
        })?;
    fsl_package_read::source_read::validate_temporal_clock_selection(
        package,
        node,
        claim,
        selections,
        exec.bounds(),
        exec.builder(),
    )??;
    if has_reference_literal(package.checker_record(), node) {
        return Ok((
            Some(node.over().clone()),
            facts
                .capture_parameters()
                .iter()
                .cloned()
                .map(Some)
                .collect(),
        ));
    }
    if let Some(held) = simulation.input.source_read.and_then(|read| {
        read.read_for(
            package,
            simulation.packages,
            selections,
            simulation.limits.emit,
        )
    }) {
        let root = held.clause_root(claim, exec.bounds())??;
        return Ok((root.over().cloned(), root.captures().to_vec()));
    }
    let provision = provision.ok_or(ClauseRootRefusal::MissingProvision)?;
    exec.bounds().poll()?;
    let emission = match &provision.emission {
        AnalysisEmission::Complete(emission) => emission,
        AnalysisEmission::GraphOnly { graph, .. } => {
            let identity = EmissionGraph::identity(graph, EmissionIdentityKind::Temporal, claim)
                .map_err(|error| ClauseRootRefusal::Package(error.to_string()))?
                .ok_or_else(|| ClauseRootUnresolved {
                    root: claim.clone(),
                })?;
            return Ok((
                Some(fsl_package_read::source_read::retained_temporal_over(
                    package,
                    node,
                    claim,
                    identity,
                    selections,
                    exec.bounds(),
                    exec.builder(),
                )??),
                facts
                    .capture_parameters()
                    .iter()
                    .cloned()
                    .map(Some)
                    .collect(),
            ));
        }
        AnalysisEmission::Refused(EmitRefusal::Cancelled { cause }) => {
            return Err(ClauseRootRefusal::Stopped(
                filament_exact::Stop::Cancelled { cause: *cause },
            ));
        }
        AnalysisEmission::Refused(other) => {
            return Err(ClauseRootRefusal::emission(other));
        }
    };
    let emitted = emission.package();
    let artifact_identity =
        bind_package_provision(package, emitted).map_err(ClauseRootRefusal::Provision)?;
    let library = LibraryName::new(emitted.name())
        .map_err(|error| ClauseRootRefusal::Package(format!("{error:?}")))?;
    let mut admitted = AdmittedPackages::default();
    fsl_package_read::read_import_view(
        emitted,
        artifact_identity,
        library.clone(),
        simulation.packages,
        &mut admitted,
        simulation.limits.emit.read_limits(),
        &provision.closure,
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|error| match error {
        fsl_package_read::ImportViewRefusal::Read { refusal, .. } => match *refusal {
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
                ClauseRootRefusal::Limit(limit)
            }
            StageFailure::Cancelled(cause) => ClauseRootRefusal::Cancelled(cause),
            StageFailure::Stopped(stop) => ClauseRootRefusal::Stopped(stop),
            other => ClauseRootRefusal::Package(format!("{other:?}")),
        },
        other => ClauseRootRefusal::Package(format!("{other:?}")),
    })?;
    let admitted = admitted
        .package(&library)
        .ok_or_else(|| ClauseRootRefusal::Package("the read recorded no package".to_owned()))?;
    root_reading(admitted, claim, exec)
}

/// The resolved root's `over` member and capture parameters.
fn root_reading(
    package: &filament_contract_model::CheckedPackageV2,
    claim: &OccurrenceKey,
    exec: &EvalContext<'_>,
) -> Result<(Option<NodeKey>, Vec<Option<NodeKey>>), ClauseRootRefusal> {
    let root = resolve_clause_root(package, claim, exec.bounds(), exec.builder())??;
    Ok((root.over().cloned(), root.captures().to_vec()))
}

fn node_has_reference_literal(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    root: filament_checked::CheckedNode<'_>,
) -> bool {
    let mut visited = std::collections::BTreeSet::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if let filament_checked::NodeKind::Call { function, .. } = node.kind() {
            if visited.insert(*function) {
                if let Some(function) = graph.checked().functions().function_state(*function) {
                    pending.push(function.body());
                }
            }
        }
        if matches!(
            node.kind(),
            filament_checked::NodeKind::ReferenceLiteral { .. }
        ) {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

pub(crate) fn has_reference_literal(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> bool {
    let clause = node.clause();
    let formula = clause.formula();
    (0..formula.nodes().len()).any(|index| {
        let Some(atom) = formula.node_id(index) else {
            return false;
        };
        node.conditions()
            .get(&atom.index())
            .map(|(body, slots)| (body.root(), *slots))
            .is_some_and(|(root, _)| node_has_reference_literal(graph, root))
            || node
                .aggregates()
                .get(&atom.index())
                .map(|aggregate| aggregate.read())
                .is_some_and(|conditions| {
                    [conditions.value, conditions.filter, conditions.predicate]
                        .into_iter()
                        .flatten()
                        .chain([conditions.threshold])
                        .any(|(root, _)| node_has_reference_literal(graph, root))
                })
    }) || node
        .guard()
        .is_some_and(|(root, _)| node_has_reference_literal(graph, root.root()))
        || (0..clause.captures().len()).any(|index| {
            node.captures()
                .get(index)
                .map(|(body, slots)| (body.root(), *slots))
                .is_some_and(|(root, _)| node_has_reference_literal(graph, root))
        })
}
