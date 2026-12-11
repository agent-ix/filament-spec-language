// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own reading of a replayed clause's, state-graph claim's and
//! hyper clause's identity from the admitted package (FR-1051-AC-2).
//!
//! The producer and settling code resolve identities through
//! `model_check::identity`. The replay checkers read the checked occurrence
//! here, with their own emission read-back and root lookups over the trusted
//! `fsl_package` readers, so a defect in the producer's resolution cannot
//! make a forged envelope agree with itself.

use filament_checked::model::hyper::CheckedHyperClause;
use filament_checked::model::state_graph::CheckedStateGraphClaim;
use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::diagnostic::StageFailure;
use fsl_package::{
    read_import_view, resolve_clause_root, resolve_hyper_root, resolve_state_graph_root,
    AdmittedPackages, AnalysisEmission, CheckedPackage, CheckedPackageV2, ClauseRootUnresolved,
    EmissionGraph, EmissionIdentityKind, EmitRefusal, ImportViewRefusal, TemporalClockSelection,
    V2ReadLimits,
};
use fsl_semantics_library::library::LibraryName;
use ix_trace_rs::implements;

use crate::model_check::identity::ClauseRootRefusal;

/// `package` emitted for analysis under `cancel`. A package linked from a
/// prepared source owner refuses the bare emission, so it is emitted as an
/// independent caller-owned operation under the replay's own limits and
/// cancellation, as the provider emits it.
#[implements("FR-621-AC-31")]
pub(crate) fn emit_owned_for_analysis(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    emit: fsl_package_base::EmitLimits,
) -> AnalysisEmission {
    if !package.has_original_source_operation() {
        return fsl_package::emit(
            package,
            &fsl_package::EmitRequest {
                temporal_selections: Some(selections),
                cancel: Some(cancel),
                ..fsl_package::EmitRequest::new(emit)
            }
            .analysis(),
        );
    }
    let mut owner = fsl_package::UseEmissionBudget::new(emit, cancel);
    // Bind the result so the operation's borrow of `owner` ends before `owner` drops.
    let emission = match package.source_emission_operation(&mut owner) {
        Ok(mut operation) => operation.emit(
            &fsl_package::EmitRequest {
                temporal_selections: Some(selections),
                ..fsl_package::EmitRequest::new(emit)
            }
            .analysis(),
        ),
        Err(refusal) => AnalysisEmission::Refused(refusal),
    };
    emission
}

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

/// Whether the package's emitted `filament.checked-package/v2` bytes carry the
/// state-graph claim at `expected`, the occurrence the replayed envelope
/// names: the checked claim holds that occurrence, and the I2 state-graph
/// lookup of `expected` finds a root at it. The occurrence under test is the
/// request's, looked up in the package; it is not read from the claim and
/// handed back.
///
/// # Errors
///
/// [`ClauseRootRefusal`] when `claim` carries no occurrence, the package does
/// not emit or read back, or the lookup does not find `expected`; or `cancel`
/// stopped the emission.
#[implements("FR-621-AC-31")]
pub(crate) fn confirms_state_graph(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    claim: &CheckedStateGraphClaim,
    expected: &OccurrenceKey,
    temporal_clock_selections: &[TemporalClockSelection],
    cancel: &Cancel,
    emit: fsl_package_base::EmitLimits,
) -> Result<bool, ClauseRootRefusal> {
    claim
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
    match read.lookup(EmissionIdentityKind::StateGraph, expected)? {
        Lookup::Retained => Ok(true),
        Lookup::Admitted(admitted) => {
            let root = resolve_state_graph_root(admitted, expected)
                .map_err(|fault| ClauseRootRefusal::Package(format!("{fault:?}")))??;
            Ok(root.occurrence() == expected)
        }
    }
}

/// Whether the package's emitted bytes carry the hyper clause at `expected`:
/// the package assembles the clause at that occurrence, and the I2 hyper-root
/// lookup of `expected` finds a root at it.
///
/// # Errors
///
/// [`ClauseRootRefusal`] when the package does not assemble the clause or read
/// back its claim root, or when `cancel` stops emission.
#[implements("FR-621-AC-31")]
pub(crate) fn confirms_hyper(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    clause: &CheckedHyperClause,
    expected: &OccurrenceKey,
    temporal_clock_selections: &[TemporalClockSelection],
    cancel: &Cancel,
    emit: fsl_package_base::EmitLimits,
) -> Result<bool, ClauseRootRefusal> {
    let undeclared = || ClauseRootRefusal::Undeclared {
        name: clause.name().to_owned(),
    };
    let assembled = package
        .checked()
        .hyper_clauses()
        .iter()
        .find(|candidate| {
            candidate.name() == clause.name() && candidate.occurrence() == clause.occurrence()
        })
        .ok_or_else(undeclared)?;
    // A pending reference literal stays in its checked representation, which
    // the I2 read-back cannot carry: the assembled occurrence is compared as
    // the package holds it.
    if hyper_clause_has_reference_literal(package.checker_record(), clause) {
        return Ok(assembled.occurrence() == Some(expected));
    }
    let read = read_back(
        package,
        domain_packages,
        temporal_clock_selections,
        cancel,
        emit,
    )?;
    match read.lookup(EmissionIdentityKind::Hyper, expected)? {
        Lookup::Retained => Ok(true),
        Lookup::Admitted(admitted) => {
            let root = resolve_hyper_root(admitted, expected)
                .map_err(|fault| ClauseRootRefusal::Package(format!("{fault:?}")))?;
            Ok(root.occurrence() == expected)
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
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    temporal_clock_selections: &[TemporalClockSelection],
    cancel: &Cancel,
    emit: fsl_package_base::EmitLimits,
) -> Result<Read, ClauseRootRefusal> {
    let emission = match emit_owned_for_analysis(package, temporal_clock_selections, cancel, emit) {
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
    graph: &fsl_semantics::check::SourceCheckedGraph,
    root: filament_checked::CheckedNode<'_>,
) -> bool {
    let mut visited_functions = std::collections::BTreeSet::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if let filament_checked::NodeKind::Call { function, .. } = node.kind() {
            if visited_functions.insert(*function) {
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

fn hyper_clause_has_reference_literal(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    clause: &CheckedHyperClause,
) -> bool {
    (0..clause.formula().nodes().len()).any(|index| {
        clause
            .formula()
            .node_id(index)
            .and_then(|atom| clause.condition(atom))
            .is_some_and(|condition| node_has_reference_literal(graph, condition.body().root()))
    })
}
