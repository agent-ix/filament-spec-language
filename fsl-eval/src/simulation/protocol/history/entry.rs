// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed-observation joint native instances and actual activation starts.

use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{self, Completion, Configuration};
use super::native::{Native, Stop};
use super::producer::{ProducerIndex, Producers, Site};
use super::start::{self, Roots};
use crate::simulation::model::CandidateCount;
use crate::simulation::protocol::identity::ThreadPath;
use crate::simulation::protocol::roles::free_instance_ordinal_using;

/// The actual selected over value is already admitted by the enclosing native
/// preparation. Every guard, ordered capture, dependency and joint extension
/// here shares its one expansion counter and the original request owner.
///
/// At fixed O the original trigger products stay rooted while all actual
/// live instances share one frontier. Their native controls, queues, roles,
/// registrations and frozen captures remain independent; runtime ordinals
/// come from the original least-free allocator and are never representatives.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
#[implements("FR-226-AC-9", "FR-226-AC-11")]
pub(super) fn run(
    native: &Native<'_, '_, '_>,
    over: ProducerIndex,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Completion {
    let mut warnings = Vec::new();
    let stop = run_into(native, over, producers, candidates, &mut warnings).err();
    Completion { warnings, stop }
}

/// Only absence in BOTH original endpoint owners proves this empty relation.
/// Compensation templates carry attempted endpoints independently of attempts.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn has_endpoints(program: &crate::simulation::protocol::program::Program<'_>) -> bool {
    !program.attempts.is_empty() || !program.templates.is_empty()
}

/// Extend the same request-owned output in place. Independent original OVER
/// invocations retain separate configurations, while every admitted warning
/// remains in its existing output slot if a later invocation stops.
#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn run_into(
    native: &Native<'_, '_, '_>,
    over: ProducerIndex,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
    warnings: &mut Vec<super::native::Warning>,
) -> Result<(), driver::Stop> {
    if !has_endpoints(native.program()) {
        return Ok(());
    }
    let mut roots = Vec::new();
    let generated = match &native.program.activation {
        None => push_root(
            &mut roots,
            Roots {
                over,
                trigger: None,
            },
            native,
        ),
        Some(activation) => super::range::visit(
            native,
            &activation.record_type,
            producers,
            candidates,
            |value, origins, producers, _counter| {
                let trigger = producers.promote_choice(
                    Site::Activation,
                    value,
                    origins,
                    &[Binding::Produced(over)],
                )?;
                push_root(
                    &mut roots,
                    Roots {
                        over,
                        trigger: Some(trigger),
                    },
                    native,
                )
            },
        ),
    };
    generated.map_err(driver::Stop::Native)?;
    // The original domain visitor releases its unique counter loan before
    // guards/captures and dependencies extend that SAME expansion.
    let mut seeds = Vec::new();
    let generated = if native.program.activation.is_some() {
        Configuration::empty(native.owner)
            .map_err(Stop::Projection)
            .and_then(|empty| push(&mut seeds, empty, native))
    } else {
        roots
            .iter()
            .copied()
            .try_for_each(|roots| seed(native, roots, producers, candidates, &mut seeds))
    };
    generated.map_err(driver::Stop::Native)?;
    driver::run_into(
        native,
        seeds,
        producers,
        candidates,
        native.owner,
        if native.program.activation.is_some() {
            &roots
        } else {
            &[]
        },
        warnings,
    )
}

#[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
fn seed(
    native: &Native<'_, '_, '_>,
    roots: Roots,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
    seeds: &mut Vec<Configuration>,
) -> Result<(), Stop> {
    if let Some(started) = start::program(native, roots, producers, candidates)? {
        push(
            seeds,
            started.into_configuration(initial_path(native)?, native.program, native.owner)?,
            native,
        )?;
    }
    Ok(())
}

fn push(
    seeds: &mut Vec<Configuration>,
    configuration: Configuration,
    native: &Native<'_, '_, '_>,
) -> Result<(), Stop> {
    native
        .owner
        .retain(256 + 8)
        .map_err(ProjectionStop::Owned)?;
    seeds
        .try_reserve_exact(1)
        .map_err(|_| driver::allocation::<Configuration>(seeds.len().saturating_add(1)))?;
    seeds.push(configuration);
    Ok(())
}

fn push_root(roots: &mut Vec<Roots>, root: Roots, native: &Native<'_, '_, '_>) -> Result<(), Stop> {
    native
        .owner
        .retain(256 + 2 * 8)
        .map_err(ProjectionStop::Owned)?;
    roots
        .try_reserve_exact(1)
        .map_err(|_| driver::allocation::<Roots>(roots.len().saturating_add(1)))?;
    roots.push(root);
    Ok(())
}

#[implements("FR-226-AC-9", "FR-226-AC-13")]
fn initial_path(native: &Native<'_, '_, '_>) -> Result<ThreadPath, Stop> {
    // The original on-origin instance starts in the actual empty live pool;
    // later on-each starts allocate against the real joint lifecycle map.
    let occupied: &[u64] = &[];
    let ordinal = free_instance_ordinal_using(|candidate| -> Result<bool, Stop> {
        driver::work(native.owner, occupied.len().saturating_add(1))?;
        Ok(occupied.contains(&candidate))
    })?;
    Ok(ThreadPath::root(ordinal))
}
