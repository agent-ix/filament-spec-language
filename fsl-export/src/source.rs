// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer mapping of an admitted source compilation.

use crate::evidence::{InitialSnapshot, ReplayDerivation};
use crate::{
    map_package, package_clauses, ClauseFact, EffectiveLimits, MapSelection, Mapped,
    PopulationBound, Result,
};
use filament_contract_model::CheckedPackageV2;
use fsl_eval::context::EvalContext;
use fsl_replay::spine::CheckedUnit;
use ix_trace_rs::implements;
use serde_json::Value;

/// Map a checked source compilation after the edge has admitted its emitted
/// checked package and dependent model documents.
/// `source` holds its text, authority and identity, in that order.
#[implements("FR-1015-AC-7", "FR-1015-AC-8", "FSpec-FR-121-AC-1")]
pub fn map_compiled_package(
    checked: &CheckedUnit,
    admitted: &CheckedPackageV2,
    exec: &EvalContext<'_>,
    source: (&str, &str, &str),
    models: &[Vec<u8>],
    initial: Option<&Value>,
    selection: &MapSelection<'_>,
    limits: &EffectiveLimits,
) -> Result<Mapped> {
    let (source_text, source_authority, source_identity) = source;
    let graph = checked.package().checker_record();
    let clauses = graph
        .checked()
        .state_clauses()
        .iter()
        .map(|clause| {
            ClauseFact::new(
                clause.name().to_owned(),
                (clause.kind() == filament_semantic_value::temporal::StateClauseKind::Invariant)
                    .then(|| clause.identity().clone()),
                "state/state_clause",
                !clause.population_bounds().is_empty(),
                clause
                    .population_bounds()
                    .iter()
                    .map(|bound| {
                        PopulationBound::new(
                            bound.label.clone(),
                            bound.population.node.clone(),
                            bound.maximum,
                            population_bound_region(
                                source_text,
                                source_authority,
                                source_identity,
                                &bound.label,
                            ),
                        )
                    })
                    .collect(),
            )
        })
        .chain(graph.checked().temporal_clauses().iter().map(|node| {
            ClauseFact::new(
                node.clause().name().to_owned(),
                Some(node.identity().clone()),
                "temporal/temporal_clause",
                false,
                Vec::new(),
            )
        }))
        .chain(graph.hybrid_claim_sites().iter().map(|site| {
            ClauseFact::new(
                site.name.clone(),
                Some(site.identity.clone()),
                "temporal/temporal_clause",
                false,
                Vec::new(),
            )
        }))
        // Hyperproperty claims come from the admitted package's name rows,
        // as on the package route, so both routes classify them alike.
        .chain(
            package_clauses(admitted, exec)?
                .into_iter()
                .filter(ClauseFact::is_hyperproperty),
        )
        .collect::<Vec<_>>();
    map_package(
        admitted,
        exec,
        source_identity,
        &clauses,
        models,
        initial,
        selection,
        limits,
    )
}

/// Finish producer mapping for one compiled source export and retain the
/// checked inputs needed if an evidence request re-derives this export.
#[implements("FR-1015-AC-7", "FR-1015-AC-8", "FR-1022-AC-7")]
#[allow(clippy::too_many_arguments)]
pub fn produce_compiled_source_export(
    cancel: filament_exact::Cancel,
    accounting: filament_exact::ValueLimits,
    checked: CheckedUnit,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    initial: Option<InitialSnapshot>,
    spine_limits: fsl_replay::spine::SpineLimits,
    package_identity: String,
    admitted: &CheckedPackageV2,
    source_text: &str,
    source_authority: &str,
    models: &[Vec<u8>],
    selection: &MapSelection<'_>,
    limits: &EffectiveLimits,
) -> Result<(Mapped, ReplayDerivation)> {
    let bounds = fsl_replay_spine::route::route_bounds(accounting, &cancel);
    let exec = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits::default(),
    );
    let mapped = map_compiled_package(
        &checked,
        admitted,
        &exec,
        (source_text, source_authority, &package_identity),
        models,
        initial.as_ref().map(InitialSnapshot::document),
        selection,
        limits,
    )?;
    let derivation = ReplayDerivation::new(
        cancel,
        accounting,
        checked,
        packages,
        initial,
        spine_limits,
        package_identity,
    );
    Ok((mapped, derivation))
}

/// Recover a checked bound's authored token span for the emitted `fsl:` map.
#[implements("FR-1035-AC-4")]
fn population_bound_region(
    source: &str,
    authority: &str,
    identity: &str,
    label: &str,
) -> Option<String> {
    let declaration = format!("bound {label} on ");
    let (line_start, line) = source
        .split_inclusive('\n')
        .scan(0usize, |offset, line| {
            let start = *offset;
            *offset += line.len();
            Some((start, line))
        })
        .find(|(_, line)| line.trim_start().starts_with(&declaration))?;
    let start = line_start.checked_add(line.find('[')?)?;
    let end = line_start.checked_add(line.find(']')?)?.checked_add(1)?;
    Some(format!("{authority}/{identity}:{start}-{end}"))
}
