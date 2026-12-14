// SPDX-License-Identifier: AGPL-3.0-or-later
//! Item-scoped clock binding, independent of package emission acquisition.

use filament_checked::model::temporal::{CheckedTemporalClause, TemporalProfile};
use ix_trace_rs::implements;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_base::TemporalClockSelection;
use fsl_package_read::analysis_view::AnalysisView;

use super::subject::{CheckedSubject, SettlementClockSelection, SubjectPackage};
use crate::execute::ReplayRefusal;
use crate::trace_refusal::ModelTraceRefusal;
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
    fsl_package_read::source_read::retained_temporal_over(package, node, claim, identity, rows)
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
                package, node, claim, rows,
            )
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
            let (clause, _) = owner
                .temporal_clause_with_source(
                    claim,
                    filament_semantic_value::checking::CheckingLimits::default().nodes(),
                )
                .map_err(|error| ReplayRefusal::NativeClause(Box::new(error)))?;
            validate_package_clock(owner, &clause, claim, rows).map_err(|error| {
                ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::ClockSelection(Box::new(
                    error,
                ))))
            })
        }
    }
}

/// A package root is useful only with the same occurrence's admitted clock.
#[implements("FR-1051-AC-43")]
pub(crate) fn validate_package_clock(
    owner: &fsl_eval::simulation::model::PackageModelInput<'_>,
    clause: &CheckedTemporalClause,
    claim: &OccurrenceKey,
    selections: &[TemporalClockSelection],
) -> Result<(), fsl_package_read::ClauseRootUnresolved> {
    let fail = || unresolved(claim);
    let package = owner.package();
    let node = package
        .temporal_clause_node(claim.node())
        .map_err(|_| fail())?;
    let view = package.temporal_subject(node).map_err(|_| fail())?;
    let occurrence = view
        .occurrences()
        .iter()
        .find(|row| {
            row.role.as_wire() == claim.origin().role().as_str()
                && row.ordinal == claim.origin().ordinal()
        })
        .ok_or_else(fail)?;
    let needs_clock = match clause.profile() {
        TemporalProfile::InfiniteTrace => false,
        TemporalProfile::Timed => {
            !matches!(clause.over().1, filament_exact::ValueType::Reference(_))
        }
        TemporalProfile::EventPositionFalseExtension
        | TemporalProfile::FixedSampleFalseExtension
        | TemporalProfile::TimestampedEventFiniteWindow => true,
    };
    if needs_clock {
        if selections.len() != 1 || selections[0].trace.is_some() {
            return Err(fail());
        }
        let binding = view.clock_of(occurrence).ok_or_else(fail)?;
        let source = package
            .package()
            .source_map()
            .iter()
            .find(|entry| {
                entry.node_id == *view.declaration()
                    && entry.role.as_wire() == claim.origin().role().as_str()
                    && entry.ordinal == claim.origin().ordinal()
            })
            .ok_or_else(fail)?;
        if Some(fsl_package_base::clock_kind(&binding.clock))
            != fsl_package_base::profile_clock_kind(clause.profile())
            || fsl_package_base::clock_configuration_invalid_field(&binding.clock).is_some()
            || view.profile().definition.authority.as_ref() != "agent-ix"
            || view.profile().definition.identity.as_ref() != clause.profile().identity()
            || selections.iter().any(|row| {
                row.clock != binding.clock
                    || row.definition != view.profile().definition
                    || !source.regions.iter().any(|region| {
                        row.source.authority() == region.source.authority.as_ref()
                            && row.source.identity() == region.source.identity.as_ref()
                            && u64::try_from(row.declaration_span.start).ok() == Some(region.start)
                            && u64::try_from(row.declaration_span.end).ok() == Some(region.end)
                    })
            })
        {
            return Err(fail());
        }
    }
    Ok(())
}
