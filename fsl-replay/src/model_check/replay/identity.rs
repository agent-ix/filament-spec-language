// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own reading of a replayed clause's, state-graph claim's and
//! hyper clause's identity from the admitted package (FR-1051-AC-2).
//!
//! The producer and settling code resolve identities through
//! `model_check::identity`. The replay checkers read the checked occurrence
//! here, with their own emission read-back and root lookups over the trusted
//! `fsl_package` readers, so a defect in the producer's resolution cannot
//! make a forged envelope agree with itself.

use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::diagnostic::StageFailure;
use fsl_package::{
    emit_checked_for_analysis_with_cancel, read_import_view, resolve_clause_root,
    resolve_hyper_root, resolve_state_graph_root, AdmittedPackages, AnalysisEmission,
    CheckedPackage, CheckedPackageV2, ClauseRootUnresolved, EmissionGraph, EmissionIdentityKind,
    EmitRefusal, ImportViewRefusal, TemporalClockSelection, V2ReadLimits,
};
use fsl_semantics::check::{CheckedHyperClause, CheckedStateGraphClaim};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

use crate::model_check::identity::ClauseRootRefusal;

/// The checked `claim` occurrence of the package-form `clause` in the
/// admitted package of the package route, read from the package's own bytes:
/// the one `temporal_clause_names` row that names the clause gives its node
/// and claim occurrence, and the I2 lookup resolves that root.
///
/// # Errors
///
/// [`ClauseRootRefusal::Undeclared`] when no single name row names the
/// clause; as the I2 lookup when it does not find the clause's root.
pub(crate) fn admitted_clause_occurrence(
    package: &fsl_package::BarePackage<'_>,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
) -> Result<OccurrenceKey, ClauseRootRefusal> {
    let package = package.package();
    let undeclared = || ClauseRootRefusal::Undeclared {
        name: clause.name().to_owned(),
    };
    let mut rows = package
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .filter(|row| &*row.name == clause.name());
    let row = rows.next().ok_or_else(undeclared)?;
    if rows.next().is_some() {
        return Err(undeclared());
    }
    let key = fsl_package::checked_views::temporal_subject(package, &row.declaration)
        .ok()
        .and_then(|view| view.declaration_key())
        .ok_or_else(undeclared)?;
    let triple = OccurrenceKey::new(
        key,
        filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence),
    );
    Ok(resolve_clause_root(package, &triple)?.occurrence().clone())
}

/// The state-graph claim's occurrence, read from the package's emitted
/// `filament.checked-package/v2` bytes through the I2 state-graph lookup.
///
/// # Errors
///
/// [`ClauseRootRefusal`] when `claim` carries no occurrence, the package does
/// not emit or read back, or the lookup does not find the claim's triple; or
/// `cancel` stopped the emission.
#[implements("FR-621-AC-31")]
pub(crate) fn state_graph_occurrence(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::PackageInput,
    claim: &CheckedStateGraphClaim,
    temporal_clock_selections: &[TemporalClockSelection],
    cancel: &Cancel,
    emit: fsl_package::EmitLimits,
) -> Result<OccurrenceKey, ClauseRootRefusal> {
    let triple = claim
        .occurrence()
        .ok_or_else(|| ClauseRootRefusal::Undeclared {
            name: claim.name().to_owned(),
        })?;
    let read = read_back(
        package,
        domain_packages,
        temporal_clock_selections,
        cancel,
        emit,
    )?;
    match read.lookup(EmissionIdentityKind::StateGraph, triple)? {
        Lookup::Retained => Ok(triple.clone()),
        Lookup::Admitted(package) => {
            let root = resolve_state_graph_root(package, triple)
                .map_err(|fault| ClauseRootRefusal::Package(format!("{fault:?}")))??;
            Ok(root.occurrence().clone())
        }
    }
}

/// The hyper clause's assembled claim occurrence, resolved through the
/// emitted package's I2 reader and the hyper-root lookup.
///
/// # Errors
///
/// [`ClauseRootRefusal`] when the package does not assemble the clause or
/// read back its claim root, or when `cancel` stops emission.
#[implements("FR-621-AC-31")]
pub(crate) fn hyper_occurrence(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::PackageInput,
    clause: &CheckedHyperClause,
    temporal_clock_selections: &[TemporalClockSelection],
    cancel: &Cancel,
    emit: fsl_package::EmitLimits,
) -> Result<OccurrenceKey, ClauseRootRefusal> {
    let undeclared = || ClauseRootRefusal::Undeclared {
        name: clause.name().to_owned(),
    };
    let assembled = package
        .graph()
        .hyper_clauses()
        .iter()
        .find(|candidate| {
            candidate.name() == clause.name()
                && candidate.assembled_occurrence() == clause.assembled_occurrence()
        })
        .ok_or_else(undeclared)?;
    let occurrence = assembled
        .assembled_occurrence()
        .cloned()
        .ok_or_else(undeclared)?;
    // A pending reference literal stays in its checked representation: the
    // checked assembled occurrence is package-owned, not the request's.
    if hyper_clause_has_reference_literal(package.graph(), clause) {
        return Ok(occurrence);
    }
    let read = read_back(
        package,
        domain_packages,
        temporal_clock_selections,
        cancel,
        emit,
    )?;
    match read.lookup(EmissionIdentityKind::Hyper, &occurrence)? {
        Lookup::Retained => Ok(occurrence),
        Lookup::Admitted(package) => {
            let root = resolve_hyper_root(package, &occurrence)
                .map_err(|fault| ClauseRootRefusal::Package(format!("{fault:?}")))?;
            if root.occurrence() != &occurrence {
                return Err(ClauseRootRefusal::Package(
                    "the I2 hyper root changed the checked occurrence".to_owned(),
                ));
            }
            Ok(occurrence)
        }
    }
}

/// The strict read a root lookup runs on.
enum Read {
    /// This lookup's own read-back, with the library name it is recorded under.
    Own(AdmittedPackages, LibraryName),
    /// Final emitted declaration identity only, never an admitted view.
    Retained(Box<EmissionGraph>),
}

enum Lookup<'a> {
    Admitted(&'a CheckedPackageV2),
    Retained,
}

impl Read {
    fn lookup(
        &self,
        kind: EmissionIdentityKind,
        occurrence: &OccurrenceKey,
    ) -> Result<Lookup<'_>, ClauseRootRefusal> {
        match self {
            Self::Own(admitted, library) => admitted
                .package(library)
                .map(Lookup::Admitted)
                .ok_or_else(|| {
                    ClauseRootRefusal::Package("the read recorded no package".to_owned())
                }),
            Self::Retained(graph) => {
                graph
                    .identity(kind, occurrence)
                    .map_err(|refusal| ClauseRootRefusal::Package(refusal.to_string()))?
                    .ok_or_else(|| ClauseRootUnresolved {
                        root: occurrence.clone(),
                    })?;
                Ok(Lookup::Retained)
            }
        }
    }
}

/// `package` emitted under `cancel` and read back through the I2 reader.
#[implements("FR-621-AC-31")]
fn read_back(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::PackageInput,
    temporal_clock_selections: &[TemporalClockSelection],
    cancel: &Cancel,
    emit: fsl_package::EmitLimits,
) -> Result<Read, ClauseRootRefusal> {
    let emission = match emit_checked_for_analysis_with_cancel(
        package,
        temporal_clock_selections,
        cancel,
        emit,
    ) {
        AnalysisEmission::Complete(emission) => emission,
        AnalysisEmission::GraphOnly { graph, .. } => return Ok(Read::Retained(Box::new(graph))),
        AnalysisEmission::Refused(EmitRefusal::Cancelled { cause }) => {
            return Err(ClauseRootRefusal::Cancelled(cause))
        }
        AnalysisEmission::Refused(other) => {
            return Err(ClauseRootRefusal::Package(other.to_string()))
        }
    };
    let library = LibraryName::new(emission.package().name())
        .map_err(|refusal| ClauseRootRefusal::Package(format!("{refusal:?}")))?;
    let mut admitted = AdmittedPackages::default();
    read_import_view(
        package,
        &emission,
        library.clone(),
        domain_packages,
        &mut admitted,
        // The root lookup reads nodes and joins no native identity, so it asks
        // for no native storage; every other I2 bound is the caller's.
        V2ReadLimits {
            storage: 0,
            ..emit.read_limits()
        },
        emit,
    )
    .map_err(|refusal| match refusal {
        ImportViewRefusal::Read { refusal, .. } => match *refusal {
            StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
                ClauseRootRefusal::Limit(limit)
            }
            other => ClauseRootRefusal::Package(format!("{other:?}")),
        },
        other => ClauseRootRefusal::Package(format!("{other:?}")),
    })?;
    Ok(Read::Own(admitted, library))
}

fn node_has_reference_literal(
    graph: &fsl_semantics::CheckedGraph,
    root: fsl_semantics::check::CheckedNode<'_>,
) -> bool {
    let mut visited_functions = std::collections::BTreeSet::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if let filament_checked::NodeKind::Call { function, .. } = node.kind() {
            if visited_functions.insert(*function) {
                if let Some(function) = graph.function_state(*function) {
                    pending.push(function.body);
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

fn hyper_clause_has_reference_literal(
    graph: &fsl_semantics::CheckedGraph,
    clause: &CheckedHyperClause,
) -> bool {
    (0..clause.body().nodes().len()).any(|index| {
        clause
            .body()
            .node_id(index)
            .and_then(|atom| clause.condition(atom))
            .is_some_and(|(root, _)| node_has_reference_literal(graph, root))
    })
}
