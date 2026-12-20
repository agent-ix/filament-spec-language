// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preflight the bounded populations even for walks skipped by Boolean evaluation.

use crate::context::EvalContext;
use crate::value::stop::refused;
use filament_checked::key::DeclarationKey;
use filament_checked::node::AuthoredBound;
use filament_eval::{Evaluation, FamilyOutcome};
use filament_exact::{BoundViolation, CardinalityBound, CollectionKind, Outcome, Refusal};
use filament_semantic_value::catalog::InternalFault;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{AdmittedObservations, Observation};
use ix_trace_rs::implements;
use std::borrow::Borrow;

/// The result of checking a clause's bounds before expression evaluation.
pub(super) enum Preflight<'a> {
    Passed(CheckedBounds<'a>),
    Refused(Refusal),
}

/// Report a bound refusal before any diagnostic occurrence has been entered.
pub(super) fn diagnostic_refusal(
    refusal: Refusal,
) -> fsl_foundation::diagnostic::DiagnosticEvaluation<super::evaluate::ReferenceOrigins> {
    fsl_foundation::diagnostic::DiagnosticEvaluation::Stopped {
        cause: fsl_foundation::budget::DiagnosticStop::KernelRefused(refusal),
        location: None,
        locus: None,
    }
}

/// Keep the admitted receiver and trail on a refusal before the clause body.
pub(super) fn clause_refusal(
    ctx: &EvalContext<'_>,
    refusal: Refusal,
    trail: super::s6a::separation::Trail,
    receiver_path: Option<super::s6a::separation::RuntimeValuePath>,
) -> super::ClauseEvaluation {
    super::ClauseEvaluation::new(
        Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Stopped(refused(refusal))),
            location: None,
            losses: Vec::new(),
            stop: Some(Box::new(ctx.stop_record(None))),
            peak_live_occurrences: 0,
        },
        trail,
        receiver_path,
    )
}

/// The bounds that passed for every observation of this clause invocation.
pub(super) struct CheckedBounds<'a>(Bounds<'a>);

enum Bounds<'a> {
    Authored(&'a [AuthoredBound]),
    Projected(&'a ReaderProtocolProjection),
}

impl CheckedBounds<'_> {
    /// Whether this walk's bound was covered by the clause's preflight.
    pub(super) fn covers(
        &self,
        bound: (&DeclarationKey, u64),
        reader_point: Option<(&ReaderProtocolProjection, usize)>,
    ) -> bool {
        match self.0 {
            Bounds::Authored(bounds) => bounds
                .iter()
                .any(|checked| &checked.population == bound.0 && checked.maximum <= bound.1),
            Bounds::Projected(checked) => reader_point.is_some_and(|(projection, index)| {
                std::ptr::eq(checked, projection)
                    && projection.population_bound(index) == Some(bound)
            }),
        }
    }
}

/// Check the bounds held by an admitted reader projection.
#[implements("FR-380-AC-7", "FR-940-AC-86")]
pub(super) fn projected<'a, O: Borrow<Observation>>(
    clause: &'a fsl_package_read::BareStateClause,
    observations: &AdmittedObservations<O>,
) -> Result<Preflight<'a>, InternalFault> {
    let projection = clause.projection();
    let refusal = if let Some(bounds) = clause.population_bounds() {
        first_refusal(
            bounds.iter().map(|(key, maximum)| (key, *maximum)),
            environments(observations),
            bound_refusal,
        )?
    } else {
        first_refusal(
            (0..projection.nodes.len()).filter_map(|i| projection.population_bound(i)),
            environments(observations),
            bound_refusal,
        )?
    };
    Ok(complete_preflight(refusal, Bounds::Projected(projection)))
}

/// Check the bounds held by a checked source clause.
#[implements("FR-380-AC-7", "FR-940-AC-86")]
pub(super) fn authored<'a, O: Borrow<Observation>>(
    bounds: &'a [AuthoredBound],
    observations: &AdmittedObservations<O>,
) -> Result<Preflight<'a>, InternalFault> {
    let refusal = first_refusal(
        bounds
            .iter()
            .map(|bound| (&bound.population, bound.maximum)),
        environments(observations),
        bound_refusal,
    )?;
    Ok(complete_preflight(refusal, Bounds::Authored(bounds)))
}

fn complete_preflight(refusal: Option<Refusal>, bounds: Bounds<'_>) -> Preflight<'_> {
    match refusal {
        Some(refusal) => Preflight::Refused(refusal),
        None => Preflight::Passed(CheckedBounds(bounds)),
    }
}

fn environments<O: Borrow<Observation>>(
    observations: &AdmittedObservations<O>,
) -> impl Iterator<Item = &ObjectEnvironment> + Clone {
    [&observations.current, &observations.pre, &observations.post]
        .into_iter()
        .flatten()
        .map(|instant| &instant.borrow().environment)
}

#[implements("FR-380-AC-7", "FR-940-AC-86")]
fn first_refusal<'a, 'o>(
    links: impl Iterator<Item = (&'a DeclarationKey, u64)> + Clone,
    instants: impl Iterator<Item = &'o ObjectEnvironment> + Clone,
    mut check: impl FnMut(
        &ObjectEnvironment,
        &PopulationKey,
        u64,
    ) -> Result<Option<Refusal>, InternalFault>,
) -> Result<Option<Refusal>, InternalFault> {
    // Find the next declaration without allocating before clause evaluation.
    // When a projection has several links, the least maximum covers them all.
    let mut previous = None;
    while let Some((population, maximum)) = links
        .clone()
        .filter(|(key, _)| previous.is_none_or(|previous| previous < *key))
        .min()
    {
        let key = PopulationKey::from_declaration(population);
        for objects in instants.clone() {
            if let Some(refusal) = check(objects, &key, maximum)? {
                return Ok(Some(refusal));
            }
        }
        previous = Some(population);
    }
    Ok(None)
}

/// Check one admitted population in one observation against its inclusive maximum.
#[implements("FR-380-AC-7")]
pub(super) fn bound_refusal(
    objects: &ObjectEnvironment,
    population: &PopulationKey,
    maximum: u64,
) -> Result<Option<Refusal>, InternalFault> {
    let Some(count) = objects
        .population_size(population)
        .filter(|count| *count > maximum)
    else {
        return Ok(None);
    };
    excessive_count(maximum, count).map(Some)
}

fn excessive_count(maximum: u64, count: u64) -> Result<Refusal, InternalFault> {
    let maximum = CardinalityBound::new(0, maximum)
        .map_err(|_| InternalFault::new("S6a", "authored-population-bound-invalid"))?;
    Ok(Refusal::CardinalityOutOfBound {
        violation: BoundViolation::AboveMaximum,
        kind: CollectionKind::Set,
        bound: maximum,
        count,
    })
}

/// Check one temporal observation in the checked clause's carried bound order.
#[implements("FSpec-FR-370-AC-23")]
pub(crate) fn temporal_population_refusal<'a>(
    mut bounds: impl Iterator<Item = (&'a str, &'a str, u64)>,
    count_for: &dyn Fn(&str, &str) -> Option<u64>,
) -> Result<Option<Refusal>, InternalFault> {
    bounds
        .find_map(|(model, population, maximum)| {
            let count = count_for(model, population)?;
            (count > maximum).then_some((maximum, count))
        })
        .map(|(maximum, count)| excessive_count(maximum, count))
        .transpose()
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::declaration::TypeEnvironment;
    use filament_semantic_value::object_closure::ObjectClosure;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[test]
    #[trace("FR-380-AC-7", "FR-940-AC-86")]
    fn passing_population_links_are_checked_once_in_declaration_and_instant_order() {
        let orders = DeclarationKey {
            package: "test/model".to_owned(),
            node: "orders".to_owned(),
        };
        let people = DeclarationKey {
            package: "test/model".to_owned(),
            node: "people".to_owned(),
        };
        let make_instant = || {
            ObjectEnvironment::new(
                crate::value::expression::native_allocation_tests::fixture_closure(
                    &TypeEnvironment::default(),
                    [],
                    &[],
                )
                .unwrap(),
            )
            .with_population_sizes(BTreeMap::from([
                (PopulationKey::from_declaration(&orders), 2),
                (PopulationKey::from_declaration(&people), 4),
            ]))
        };
        let instants = [make_instant(), make_instant(), make_instant()];
        let links = [(&people, 4), (&orders, 2), (&orders, 2)];
        let mut checks = Vec::new();
        let outcome = first_refusal(
            links.into_iter(),
            instants.iter(),
            |objects, key, maximum| {
                let instant = instants
                    .iter()
                    .position(|candidate| std::ptr::eq(candidate, objects))
                    .unwrap();
                checks.push((key.as_str().to_owned(), instant, maximum));
                bound_refusal(objects, key, maximum)
            },
        )
        .unwrap();
        assert!(outcome.is_none());
        assert_eq!(
            checks
                .iter()
                .map(|(key, instant, maximum)| (key.as_str(), *instant, *maximum))
                .collect::<Vec<_>>(),
            [
                ("orders", 0, 2),
                ("orders", 1, 2),
                ("orders", 2, 2),
                ("people", 0, 4),
                ("people", 1, 4),
                ("people", 2, 4),
            ]
        );
    }
}
