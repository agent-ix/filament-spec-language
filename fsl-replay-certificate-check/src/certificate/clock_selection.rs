// SPDX-License-Identifier: AGPL-3.0-or-later
//! Item-scoped clock binding, independent of package emission acquisition.

use filament_checked::model::temporal::{CheckedTemporalClause, TemporalProfile};
use filament_contract_model::{CheckedOccurrenceRole, CheckedPackageV2, TemporalClauseName};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package_base::TemporalClockSelection;
use ix_trace_rs::implements;

use super::subject::{CheckedSubject, SettlementClockSelection, SubjectPackage};
use crate::execute::ReplayRefusal;
use crate::model_check::replay::stop_refusal;
use crate::trace_refusal::ModelTraceRefusal;
use fsl_eval::context::EvalContext;
use fsl_replay_base::model_check::identity::ClauseRootRefusal;
use fsl_replay_base::model_check::item::CheckItem;

fn unresolved(claim: &OccurrenceKey) -> fsl_package_read::ClauseRootUnresolved {
    fsl_package_read::ClauseRootUnresolved {
        root: claim.clone(),
    }
}

fn refused(claim: &OccurrenceKey) -> ReplayRefusal {
    ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::ClockSelection(Box::new(
        unresolved(claim),
    ))))
}

/// Whether the selected source clause uses the existing native literal route.
/// Package clauses and unlisted source claims never select this capability.
#[implements("FR-1051-AC-43")]
pub fn requires_checked_source_replay(subject: &CheckedSubject<'_>, claim: &OccurrenceKey) -> bool {
    let SubjectPackage::Source { package, .. } = subject.package else {
        return false;
    };
    package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.identity() == claim.node() && node.claim() == claim.origin())
        .is_some_and(|node| {
            super::automaton::subject_context::has_reference_literal(package.checker_record(), node)
        })
}

/// Admit closure stutter only for the selected untimed liveness declaration.
///
/// # Errors
/// Preserves package clause reconstruction denials and refuses another reading.
#[implements("FR-1051-AC-43")]
pub fn validate_stutter_reading(
    subject: &CheckedSubject<'_>,
    item: CheckItem<'_>,
    timed: bool,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let mismatch = || {
        ReplayRefusal::Request(fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch)
    };
    let CheckItem::Clause { claim } = item else {
        return Err(mismatch());
    };
    if timed {
        return Err(mismatch());
    }
    let liveness = Some(filament_semantic_value::fairness::PropertyForm::Liveness);
    match subject.package {
        SubjectPackage::Source { package, .. } => {
            let node = package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|node| node.identity() == claim.node() && node.claim() == claim.origin())
                .ok_or_else(mismatch)?;
            if node.clause().property_form() == liveness {
                Ok(())
            } else {
                Err(mismatch())
            }
        }
        SubjectPackage::Package(owner) => {
            let (clause, _) = owner
                .temporal_clause_with_source(
                    claim,
                    filament_semantic_value::checking::CheckingLimits::default().nodes(),
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|error| ReplayRefusal::NativeClause(Box::new(error)))?;
            if clause.property_form() == liveness {
                Ok(())
            } else {
                Err(mismatch())
            }
        }
    }
}

/// Bind a retained graph declaration to its original checked source and clock.
///
/// # Errors
/// Preserves the graph's original emission refusal or unresolved declaration.
#[implements("FR-1051-AC-43")]
pub fn validate_retained_declaration(
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    graph: &fsl_package_base::EmissionGraph,
    rows: &[TemporalClockSelection],
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let SubjectPackage::Source { package, .. } = subject.package else {
        return Err(refused(claim));
    };
    let node = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.identity() == claim.node() && node.claim() == claim.origin())
        .ok_or_else(|| refused(claim))?;
    let identity = graph
        .identity(fsl_package_base::EmissionIdentityKind::Temporal, claim)
        .map_err(|refusal| {
            ReplayRefusal::Provision(Box::new(
                fsl_package_read::ImportViewRefusal::RootEmission {
                    refusal: Box::new(refusal.clone()),
                },
            ))
        })?
        .ok_or_else(|| refused(claim))?;
    fsl_package_read::source_read::retained_temporal_over(
        package,
        node,
        claim,
        identity,
        rows,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|stop| stop_refusal(ctx, stop))?
    .map(|_| ())
    .map_err(|error| {
        ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::ClockSelection(Box::new(error))))
    })
}

/// Validate the original selected reading against the repeated native request.
/// Package-wide acquisition rows are deliberately not an input here.
///
/// # Errors
/// Preserves a required declaration's unresolved clock identity.
#[implements("FR-1051-AC-43")]
pub fn validate_settlement_clocks(
    subject: &CheckedSubject<'_>,
    item: CheckItem<'_>,
    native: &[TemporalClockSelection],
    selected: &SettlementClockSelection,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let rows = match selected {
        SettlementClockSelection::RetainedNative => &[][..],
        SettlementClockSelection::Configured(rows) => rows.as_slice(),
    };
    let CheckItem::Clause { claim } = item else {
        return if rows == native {
            Ok(())
        } else {
            Err(ReplayRefusal::Request(
                fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
            ))
        };
    };
    match subject.package {
        SubjectPackage::Source { package, .. } => {
            let node = package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|node| {
                    OccurrenceKey::new(node.identity().clone(), node.claim().clone()) == *claim
                })
                .ok_or_else(|| refused(claim))?;
            let record = package.checker_record();
            let facts = record
                .temporal_clause_facts_of(node)
                .ok_or_else(|| refused(claim))?;
            let region = record
                .checked()
                .occurrences()
                .resolve(node.identity(), node.claim())
                .and_then(|location| record.region(location))
                .ok_or_else(|| refused(claim))?;
            let owns = |row: &&TemporalClockSelection| {
                &row.source == region.source() && row.declaration_span == facts.span()
            };
            if rows.iter().any(|row| !owns(&row)) || !native.iter().filter(owns).eq(rows.iter()) {
                return Err(refused(claim));
            }
            fsl_package_read::source_read::validate_temporal_clock_selection(
                package,
                node,
                claim,
                rows,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|stop| stop_refusal(ctx, stop))?
            .map_err(|error| {
                ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::ClockSelection(Box::new(
                    error,
                ))))
            })
        }
        SubjectPackage::Package(owner) => {
            if native != rows {
                return Err(refused(claim));
            }
            let declaration = prepare_package_clock_declaration(owner, claim, ctx)?;
            package_clock_binding(
                owner.package().package(),
                declaration,
                claim,
                rows,
                matches!(selected, SettlementClockSelection::RetainedNative),
            )
            .map(|_| ())
            .map_err(|error| {
                ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::ClockSelection(Box::new(
                    error,
                ))))
            })
        }
    }
}

#[implements("FR-1051-AC-43", "FR-752-AC-26")]
fn prepare_package_clock_declaration<'p>(
    owner: &PackageModelInput<'p>,
    claim: &OccurrenceKey,
    ctx: &EvalContext<'_>,
) -> Result<&'p TemporalClauseName, ReplayRefusal> {
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire() {
        return Err(refused(claim));
    }
    let package = owner.package();
    for row in package
        .package()
        .temporal_clause_names()
        .unwrap_or_default()
    {
        let key = owner
            .prepare_node_key(package, &row.declaration, ctx.bounds(), ctx.builder())
            .map_err(|failure| ReplayRefusal::NativeClausePreparation(Box::new(failure)))?;
        if key == *claim.node() && row.occurrence == claim.origin().ordinal() {
            return Ok(row);
        }
    }
    Err(refused(claim))
}

/// A package root is useful only with the same occurrence's admitted clock.
#[implements("FR-1051-AC-43")]
pub(crate) fn validate_package_clock(
    owner: &PackageModelInput<'_>,
    clause: &CheckedTemporalClause,
    claim: &OccurrenceKey,
    selections: &[TemporalClockSelection],
    ctx: &EvalContext<'_>,
) -> Result<(), ClauseRootRefusal> {
    let package = owner.package();
    let fail = || unresolved(claim);
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire() {
        return Err(fail().into());
    }
    let node = match package.temporal_clause_node(claim.node(), ctx.bounds(), ctx.builder()) {
        Ok(node) => node,
        Err(fsl_package_read::BareClauseRefusal::Stopped(stop)) => {
            return Err(ClauseRootRefusal::Stopped(stop))
        }
        Err(_) => return Err(fail().into()),
    };
    let admitted = package.package();
    let declaration = admitted
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .find(|row| row.declaration == *node && row.occurrence == claim.origin().ordinal())
        .ok_or_else(fail)?;
    let profile = package_clock_binding(admitted, declaration, claim, selections, false)?;
    if profile != clause.profile() {
        return Err(unresolved(claim).into());
    }
    Ok(())
}

/// Authenticate the selected reading from admitted metadata. Formula admission
/// remains with the original clause reader and its original limits.
#[implements("FR-1051-AC-43")]
fn package_clock_binding(
    admitted: &CheckedPackageV2,
    declaration: &TemporalClauseName,
    claim: &OccurrenceKey,
    selections: &[TemporalClockSelection],
    retained: bool,
) -> Result<TemporalProfile, fsl_package_read::ClauseRootUnresolved> {
    let fail = || unresolved(claim);
    // Strict admission joins this naming row to the exact Claim occurrence
    // and checks the whole declaration region against its source.
    let filament_contract_model::CheckedTerm::Application { operation, .. } =
        admitted.term(&declaration.declaration).ok_or_else(fail)?
    else {
        return Err(fail());
    };
    let operation = operation.read().map_err(|_| fail())?;
    let profile = operation
        .laws
        .iter()
        .find(|law| law.role == filament_contract_model::LawRole::TemporalProfile)
        .and_then(|law| {
            admitted.lock().profile_selections.iter().find(|selection| {
                selection.role == filament_contract_model::CheckedSelectionRole::TemporalProfile
                    && selection.definition == law.definition
            })
        })
        .ok_or_else(fail)?;
    let kind = fsl_semantics::check::temporal_profile_from_identity(&profile.definition.identity)
        .ok_or_else(fail)?;
    let binding = admitted
        .temporal_bindings()
        .unwrap_or_default()
        .iter()
        .find(|row| {
            row.declaration == declaration.declaration && row.occurrence == declaration.occurrence
        });
    let needs_clock = match kind {
        TemporalProfile::InfiniteTrace => false,
        // Strict admission authenticates coverage: a timed trace has a row;
        // a model/hybrid subject takes model time and forbids a row.
        TemporalProfile::Timed => binding.is_some(),
        TemporalProfile::EventPositionFalseExtension
        | TemporalProfile::FixedSampleFalseExtension
        | TemporalProfile::TimestampedEventFiniteWindow => true,
    };
    if retained && !selections.is_empty() {
        return Err(fail());
    }
    if !needs_clock {
        return if binding.is_none() && selections.is_empty() {
            Ok(kind)
        } else {
            Err(fail())
        };
    }
    if !retained && (selections.len() != 1 || selections[0].trace.is_some()) {
        return Err(fail());
    }
    let binding = binding.ok_or_else(fail)?;
    let region = &declaration.declaration_region;
    // The label fixes the native interpretation; each row below binds
    // the complete selected definition, including its authority.
    if Some(fsl_package_base::clock_kind(&binding.clock))
        != fsl_package_base::profile_clock_kind(kind)
        || fsl_package_base::clock_configuration_invalid_field(&binding.clock).is_some()
        || profile.definition.identity.as_ref() != kind.identity()
        || selections.iter().any(|row| {
            row.clock != binding.clock
                || row.definition != profile.definition
                || row.source.authority() != region.source.authority.as_ref()
                || row.source.identity() != region.source.identity.as_ref()
                || u64::try_from(row.declaration_span.start).ok() != Some(region.start)
                || u64::try_from(row.declaration_span.end).ok() != Some(region.end)
        })
    {
        return Err(fail());
    }
    Ok(kind)
}
