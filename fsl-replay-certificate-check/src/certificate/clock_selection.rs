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
use crate::trace_refusal::ModelTraceRefusal;
use fsl_replay_base::model_check::item::CheckItem;

#[cfg(test)]
mod modes;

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
            let declaration = prepare_package_clock_declaration(owner, claim)?;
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
) -> Result<&'p TemporalClauseName, ReplayRefusal> {
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire() {
        return Err(refused(claim));
    }
    let package = owner.package();
    for row in package.package().temporal_clause_names().unwrap_or_default() {
        let key = owner
            .prepare_node_key(package, &row.declaration)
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
) -> Result<(), fsl_package_read::ClauseRootUnresolved> {
    let package = owner.package();
    let fail = || unresolved(claim);
    if claim.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire() {
        return Err(fail());
    }
    let node = package
        .temporal_clause_node(claim.node())
        .map_err(|_| fail())?;
    let admitted = package.package();
    let declaration = admitted
        .temporal_clause_names()
        .unwrap_or_default()
        .iter()
        .find(|row| row.declaration == *node && row.occurrence == claim.origin().ordinal())
        .ok_or_else(fail)?;
    let profile = package_clock_binding(admitted, declaration, claim, selections, false)?;
    if profile != clause.profile() {
        return Err(unresolved(claim));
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
    let binding = admitted.temporal_bindings().unwrap_or_default().iter().find(|row| {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refinement_cas::World;
    use filament_exact::{Cancel, Origin, Role};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package_base::{EmitLimits, V2ReadLimits};
    use fsl_package_read::analysis_view::AnalysisView;
    use fsl_package_read::bare::{BarePackage, BareSupply};
    use fsl_package_write::EmitRequest;
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::sync::{Arc, Mutex};

    #[test]
    #[trace("FR-1051-AC-43")]
    fn package_clock_preflight_binds_distinct_authorities_of_the_same_profile_kind() {
        let world = World::new(
            "profile boundary = \"filament.temporal.event-position.false-extension/v1\";\n\
             temporal ClockA using boundary over (c: Impl::Counter) clock \"model-steps\" on origin {\n\
               always[0, 1] (holds(c.value >= 0) and holds(c.value >= 0))\n\
             }\n\
             temporal ClockB using boundary over (c: Impl::Counter) clock \"model-steps\" on origin {\n\
               always[0, 1] holds(c.value >= -1)\n\
             }",
        );
        let source_rows: Vec<_> = world
            .package()
            .checked()
            .temporal_clauses()
            .iter()
            .map(|node| {
                let facts = world
                    .package()
                    .checker_record()
                    .temporal_clause_facts_of(node)
                    .expect("the source declaration span");
                fsl_package_write::temporal_clock_selection(
                    world.package().checker_record().source().clone(),
                    facts.span(),
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: "events".into(),
                    },
                )
            })
            .collect();
        assert_eq!(source_rows.len(), 2);
        let mut request = EmitRequest::new(EmitLimits::fixture());
        request.temporal_selections = Some(&source_rows);
        let emission =
            fsl_package_write::emit(world.package(), &request).expect("the configured source");
        let original: serde_json::Value =
            serde_json::from_slice(emission.package().bytes()).expect("the emitted package");
        let original_admitted =
            fsl_package_read::internal::package_admission::admit_checked_package(
                emission.package().bytes(),
                world.package_provision(),
                V2ReadLimits::fixture(),
            )
            .expect("the original package's node-held and document-held identities");
        let positions = ["ClockA", "ClockB"].map(|name| {
            let named = original_admitted
                .temporal_clause_names()
                .unwrap()
                .iter()
                .find(|row| row.name.as_ref() == name)
                .unwrap();
            let key = original_admitted
                .structural_key(&named.declaration)
                .expect("the declared document-held identity resolves");
            (0..original_admitted.graph().node_count())
                .find(|at| original_admitted.structural_key_at(*at) == Some(key))
                .expect("the exact graph position of that structural identity")
        });
        let authorities = ["clock-owner-a", "clock-owner-b"];
        for reversed in [false, true] {
            let mut wire = original.clone();
            let selections = wire["lock"]["profile_selections"]
                .as_array_mut()
                .expect("the selected definitions");
            let at = selections
                .iter()
                .position(|row| {
                    row["role"] == "temporal_profile"
                        && row["definition"]["identity"].as_str()
                            == Some(source_rows[0].definition.identity.as_ref())
                })
                .expect("the original bounded profile");
            selections[at]["definition"]["authority"] = json!(authorities[0]);
            let mut second = selections[at].clone();
            second["definition"]["authority"] = json!(authorities[1]);
            selections.insert(at + 1, second);
            if reversed {
                selections.swap(at, at + 1);
            }
            for (index, position) in positions.into_iter().enumerate() {
                let node = &mut wire["semantic_graph"]["nodes"][position];
                assert_eq!(node["semantic_form"], "temporal_clause");
                assert_eq!(
                    node["body"]["operation"]["laws"][0]["role"],
                    "temporal_profile"
                );
                node["body"]["operation"]["laws"][0]["definition"]["authority"] =
                    json!(authorities[index]);
            }
            let bytes = serde_json::to_vec(&wire).unwrap();
            let limits = V2ReadLimits::fixture();
            let admitted = fsl_package_read::internal::package_admission::admit_checked_package(
                &bytes,
                world.package_provision(),
                limits,
            )
            .expect("both exact same-kind selections are legitimate package input");
            let mut budget = limits.native_join_budget();
            // These unchanged model/object/field identities come from the
            // shared owner; no source-body equality is asserted for the wire variant.
            let identities = fsl_package_read::identity_rows(&emission, &admitted, &mut budget)
                .expect("the unchanged model identities");
            let bare = BarePackage::new(&admitted)
                .with_supply(
                    BareSupply {
                        identities: &identities,
                        equality: None,
                    },
                    &mut budget,
                )
                .expect("the original identity supply");
            let cancel = Cancel::new();
            let input = PackageModelInput::of_with_native_budget(
                &bare,
                world.package_provision(),
                fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
                &cancel,
                Some(&mut budget),
            )
            .expect("the package's native model forms")
            .with_reference_budget(
                Arc::new(Mutex::new(budget)),
                IdentityLimits {
                    input_bytes: 1_000_000,
                },
            );
            for (index, name) in ["ClockA", "ClockB"].into_iter().enumerate() {
                let named = admitted
                    .temporal_clause_names()
                    .unwrap()
                    .iter()
                    .find(|row| row.name.as_ref() == name)
                    .unwrap();
                let claim = OccurrenceKey::new(
                    bare.node_key(&named.declaration).unwrap(),
                    Origin::new(Role::new("claim"), named.occurrence),
                );
                let clause = input
                    .temporal_run_clause(&claim, 100_000)
                    .expect("the actual package clause and profile");
                if name == "ClockA" {
                    let view = bare.temporal_subject(&named.declaration).unwrap();
                    let uses = view.formula_graph();
                    assert!(
                        uses.iter().enumerate().any(|(at, node)| {
                            uses[..at].iter().any(|prior| prior.node == node.node)
                        }),
                        "the admitted formula genuinely shares one native node"
                    );
                    // The native formula reader retains its own typed stop;
                    // the binding below needs only admitted metadata rows.
                    assert!(matches!(
                        fsl_package_read::checked_views::temporal_subject_within(
                            &admitted,
                            &named.declaration,
                            1,
                        ),
                        Err(fsl_package_read::checked_views::ViewRefusal::FormulaTooLarge)
                    ));
                }
                let mut selected = source_rows[index].clone();
                selected.definition.authority = authorities[index].into();
                let simulation = world.concrete_request(crate::refinement_cas::UNLIMITED);
                let subject = CheckedSubject {
                    package: SubjectPackage::Package(&input),
                    binding: super::super::subject::SubjectBinding {
                        packages: simulation.packages,
                        snapshots: simulation.snapshots,
                        initial: simulation.initial,
                        universe_selectors: Vec::new(),
                        universes: simulation.universes,
                    },
                    limits: simulation.limits,
                    proof_bounds: Vec::new(),
                    reference_budget: None,
                };
                validate_settlement_clocks(&subject, CheckItem::Clause { claim: &claim }, &[],
                    &SettlementClockSelection::RetainedNative)
                    .expect("the top-level gate authenticates the actual retained bounded clock without a formula read");
                assert!(
                    validate_settlement_clocks(
                        &subject,
                        CheckItem::Clause { claim: &claim },
                        &[],
                        &SettlementClockSelection::Configured(Vec::new())
                    )
                    .is_err(),
                    "an explicitly empty configured clock is not the retained-native selector"
                );
                assert!(
                    validate_settlement_clocks(
                        &subject,
                        CheckItem::Clause { claim: &claim },
                        std::slice::from_ref(&selected),
                        &SettlementClockSelection::RetainedNative
                    )
                    .is_err(),
                    "retained-native cannot accept repeated external clock rows"
                );
                validate_settlement_clocks(&subject, CheckItem::Clause { claim: &claim },
                    std::slice::from_ref(&selected), &SettlementClockSelection::Configured(vec![selected.clone()]))
                    .expect("the top-level configured gate retains the exact full profile authority and region");
                if let Err(error) =
                    validate_package_clock(&input, &clause, &claim, std::slice::from_ref(&selected))
                {
                    let view = bare.temporal_subject(&named.declaration).unwrap();
                    let clocks: Vec<_> = view
                        .occurrences()
                        .iter()
                        .map(|occurrence| view.clock_of(occurrence))
                        .collect();
                    let regions: Vec<_> = admitted
                        .source_map()
                        .iter()
                        .filter(|entry| {
                            bare.node_key(&entry.node_id).as_ref() == Some(claim.node())
                        })
                        .map(|entry| (&entry.role, entry.ordinal, &entry.regions))
                        .collect();
                    panic!("each clause keeps its exact full definition: {error:?}; selected={selected:?}; profile={:?}; clocks={clocks:?}; declaration={:?}; regions={regions:?}", view.profile(), named.declaration_region);
                }
                for wrong in [authorities[1 - index], "not-selected"] {
                    let mut different = selected.clone();
                    different.definition.authority = wrong.into();
                    assert!(
                        validate_settlement_clocks(
                            &subject,
                            CheckItem::Clause { claim: &claim },
                            std::slice::from_ref(&different),
                            &SettlementClockSelection::Configured(vec![different.clone()]),
                        )
                        .is_err(),
                        "the top-level configured entry refuses a foreign full authority"
                    );
                    let refused = validate_package_clock(
                        &input,
                        &clause,
                        &claim,
                        std::slice::from_ref(&different),
                    )
                    .expect_err("the actual package-root gate refuses another definition");
                    assert_eq!(refused.root, claim);
                }
                let mut wrong_region = selected.clone();
                wrong_region.declaration_span.start += 1;
                assert!(
                    validate_settlement_clocks(
                        &subject,
                        CheckItem::Clause { claim: &claim },
                        std::slice::from_ref(&wrong_region),
                        &SettlementClockSelection::Configured(vec![wrong_region.clone()]),
                    )
                    .is_err(),
                    "the top-level entry refuses another declaration region"
                );
                let refused = validate_package_clock(
                    &input,
                    &clause,
                    &claim,
                    std::slice::from_ref(&wrong_region),
                )
                .expect_err("another declaration region cannot supply the selected clock");
                assert_eq!(refused.root, claim);
            }
        }
    }
}
