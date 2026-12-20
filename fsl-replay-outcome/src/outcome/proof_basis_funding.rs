// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical owned proof-basis projection under the originating output owner.
//!
//! QSL-3899 assigns this funding policy directly. No existing criterion has
//! been mapped to it; FR-331-AC-87 instead specifies a semantic-incomplete
//! diagnostic and is not a resource-funding criterion.

use fsl_replay_base::result::CauseCodecError;
use fsl_replay_base::proof_result::solver_basis::SolverMethod;
use super::*;
use fsl_replay_base::model_check::outcome::AppliedReduction;
use fsl_replay_base::proof_result::{ExactBound, ExactEntry, ExactOrBounds};
use fsl_replay_base::result::terminal_data::ExactRational;
use filament_exact::ObjectReference;
use fsl_eval::simulation::{SampleProvenance, SymmetryClass};
use fsl_foundation::budget::OutputAdmission;
use std::sync::Arc;

#[cfg(test)]
mod tests;

#[derive(Debug)]
pub(super) enum FundedBasis {
    Native(ProofBasis),
    BoundedSolver {
        method: SolverMethod,
        horizon: fsl_replay_base::proof_result::solver_basis::SolverHorizon,
        jumps: u64,
        exhaustive: Vec<fsl_replay_base::proof_result::solver_basis::BoundDimension>,
    },
}

impl Serialize for FundedBasis {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Native(basis) => basis.serialize(serializer),
            Self::BoundedSolver {
                method,
                horizon,
                jumps,
                exhaustive,
            } => fsl_replay_base::proof_result::serialize_bounded_solver(
                *method, horizon, *jumps, exhaustive, serializer,
            ),
        }
    }
}

/// The originating output owner a copy admits its work and bytes against;
/// a context-free projection has none. Exact values are copied under the
/// fixed serde context, the one context output writers without a route
/// context use.
pub(super) struct Admission<'o>(Option<&'o mut OutputAdmission>);

fn work(owner: &mut Admission<'_>, count: usize) -> Result<(), CauseCodecError> {
    let Some(owner) = owner.0.as_deref_mut() else {
        return Ok(());
    };
    owner
        .admit_work(
            u64::try_from(count).map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?,
        )
        .map_err(CauseCodecError::OutputAdmission)
}

fn storage(owner: &mut Admission<'_>, bytes: usize) -> Result<(), CauseCodecError> {
    let Some(owner) = owner.0.as_deref_mut() else {
        return Ok(());
    };
    owner
        .admit_output_materialization(bytes)
        .map_err(CauseCodecError::OutputAdmission)
}

fn text(source: &str, owner: &mut Admission<'_>) -> Result<String, CauseCodecError> {
    work(
        owner,
        source
            .len()
            .checked_add(1)
            .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?,
    )?;
    storage(owner, source.len())?;
    let mut copied = String::new();
    copied.try_reserve_exact(source.len()).map_err(|_| {
        CauseCodecError::ProofBasisAllocation {
            requested: source.len(),
        }
    })?;
    copied.push_str(source);
    Ok(copied)
}

fn vector<T, U>(
    source: &[T],
    owner: &mut Admission<'_>,
    mut copy: impl FnMut(&T, &mut Admission<'_>) -> Result<U, CauseCodecError>,
) -> Result<Vec<U>, CauseCodecError> {
    work(owner, source.len())?;
    let bytes = std::alloc::Layout::array::<U>(source.len())
        .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?
        .size();
    storage(owner, bytes)?;
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(source.len())
        .map_err(|_| CauseCodecError::ProofBasisAllocation { requested: bytes })?;
    for value in source {
        copied.push(copy(value, owner)?);
    }
    Ok(copied)
}

fn exact(
    source: &ExactRational,
    owner: &mut Admission<'_>,
) -> Result<ExactRational, CauseCodecError> {
    work(owner, 1)?;
    let value = source.value();
    let part_bytes = |bits: u64| usize::try_from(bits.div_ceil(8)).ok();
    let bytes = part_bytes(value.numerator().magnitude_bits())
        .zip(part_bytes(value.denominator().magnitude_bits()))
        .and_then(|(numerator, denominator)| numerator.checked_add(denominator))
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    // The copied magnitudes, admitted before the copy allocates them.
    storage(owner, bytes)?;
    let (bounds, serde_storage) = fsl_replay_base::shared_wire::serde_context();
    let copied = value
        .checked_copy(bounds, serde_storage)
        .map_err(CauseCodecError::Stopped)?;
    ExactRational::new(copied, bounds, serde_storage).map_err(CauseCodecError::Stopped)
}

fn bound(
    source: &ExactBound,
    owner: &mut Admission<'_>,
) -> Result<ExactBound, CauseCodecError> {
    work(owner, 1)?;
    match source {
        ExactBound::Finite(value) => exact(value, owner).map(ExactBound::Finite),
        ExactBound::Infinity => Ok(ExactBound::Infinity),
    }
}

fn reference(
    source: &ObjectReference,
    owner: &mut Admission<'_>,
) -> Result<ObjectReference, CauseCodecError> {
    work(owner, 1)?;
    Ok(source.clone())
}

fn entry(
    source: &ExactEntry,
    owner: &mut Admission<'_>,
) -> Result<ExactEntry, CauseCodecError> {
    work(owner, 1)?;
    let value = match &source.value {
        ExactOrBounds::Exact { value } => ExactOrBounds::Exact {
            value: exact(value, owner)?,
        },
        ExactOrBounds::Bounds { lower, upper } => ExactOrBounds::Bounds {
            lower: exact(lower, owner)?,
            upper: bound(upper, owner)?,
        },
    };
    Ok(ExactEntry {
        initial: source.initial,
        binding: source
            .binding
            .as_ref()
            .map(|value| reference(value, owner))
            .transpose()?,
        instance: source
            .instance
            .as_ref()
            .map(|value| reference(value, owner))
            .transpose()?,
        value,
        extremum: source.extremum,
    })
}

fn symmetry(
    source: &SymmetryClass,
    owner: &mut Admission<'_>,
) -> Result<SymmetryClass, CauseCodecError> {
    work(owner, 1)?;
    Ok(SymmetryClass {
        population: filament_checked::key::DeclarationKey {
            package: text(&source.population.package, owner)?,
            node: text(&source.population.node, owner)?,
        },
        keys: vector(&source.keys, owner, |value, owner| text(value, owner))?,
    })
}

fn reduction(
    source: &AppliedReduction,
    owner: &mut Admission<'_>,
) -> Result<AppliedReduction, CauseCodecError> {
    work(owner, 1)?;
    Ok(match source {
        AppliedReduction::Symmetry {
            groups,
            orbit,
            stabiliser,
        } => AppliedReduction::Symmetry {
            groups: vector(groups, owner, symmetry)?,
            orbit: vector(orbit, owner, |value, owner| text(value, owner))?,
            stabiliser: vector(stabiliser, owner, symmetry)?,
        },
        AppliedReduction::PartialOrder { proviso } => {
            AppliedReduction::PartialOrder { proviso: *proviso }
        }
        AppliedReduction::CopySwap { classes } => AppliedReduction::CopySwap {
            classes: vector(classes, owner, |class, owner| {
                vector(class, owner, |value, owner| text(value, owner))
            })?,
        },
    })
}

fn witness(
    source: &fsl_replay_base::model_check::state_graph::WitnessSource,
    owner: &mut Admission<'_>,
) -> Result<fsl_replay_base::model_check::state_graph::WitnessSource, CauseCodecError> {
    use fsl_replay_base::model_check::state_graph::WitnessSource;
    work(owner, 1)?;
    Ok(match source {
        WitnessSource::Explored => WitnessSource::Explored,
        WitnessSource::Unrolled { depth } => WitnessSource::Unrolled { depth: *depth },
        WitnessSource::Sampled(sample) => WitnessSource::Sampled(SampleProvenance {
            seed: sample.seed,
            trace: sample.trace,
            stopped: sample.stopped,
            sampler: filament_semantic_value::selection::DefinitionRef::new(
                text(sample.sampler.authority(), owner)?,
                text(sample.sampler.identity(), owner)?,
            )
            .expect("the borrowed definition selection was already validated"),
        }),
    })
}

/// Copy only the owned wire projection, admitting each operation beforehand.
/// The original native proof and all its evidence remain borrowed and intact.
pub(super) fn project(
    source: &ProofBasis,
    owner: &mut OutputAdmission,
) -> Result<ProofBasisOutput, CauseCodecError> {
    copy(source, &mut Admission(Some(owner)))
}

/// Copy the owned wire projection of a context-free outcome item: no output
/// owner admits it, and its exact values are copied under the fixed serde
/// context.
pub(super) fn project_unadmitted(source: &ProofBasis) -> Result<ProofBasisOutput, CauseCodecError> {
    copy(source, &mut Admission(None))
}

fn copy(
    source: &ProofBasis,
    owner: &mut Admission<'_>,
) -> Result<ProofBasisOutput, CauseCodecError> {
    work(owner, 1)?;
    storage(
        owner,
        fsl_replay_base::proof_result::shared_storage_bytes::<FundedBasis>(),
    )?;
    let copied = match source {
        ProofBasis::Checks { success_checks } => FundedBasis::Native(ProofBasis::Checks {
            success_checks: *success_checks,
        }),
        ProofBasis::Exhaustive => FundedBasis::Native(ProofBasis::Exhaustive),
        ProofBasis::BoundedComplete { depth } => {
            FundedBasis::Native(ProofBasis::BoundedComplete { depth: *depth })
        }
        ProofBasis::ZoneCertified => FundedBasis::Native(ProofBasis::ZoneCertified),
        ProofBasis::ExactValue {
            value,
            entries,
            reductions,
        } => FundedBasis::Native(ProofBasis::ExactValue {
            value: exact(value, owner)?,
            entries: vector(entries, owner, entry)?,
            reductions: vector(reductions, owner, reduction)?,
        }),
        ProofBasis::ValueBounds {
            lower,
            upper,
            method,
            exploration,
            entries,
            reductions,
        } => FundedBasis::Native(ProofBasis::ValueBounds {
            lower: exact(lower, owner)?,
            upper: bound(upper, owner)?,
            method: *method,
            exploration: *exploration,
            entries: vector(entries, owner, entry)?,
            reductions: vector(reductions, owner, reduction)?,
        }),
        ProofBasis::Inductive { depth } => {
            FundedBasis::Native(ProofBasis::Inductive { depth: *depth })
        }
        ProofBasis::ClosedForm { analysis } => FundedBasis::Native(ProofBasis::ClosedForm {
            analysis: *analysis,
        }),
        ProofBasis::BoundedSolver {
            method,
            horizon,
            jumps,
            exhaustive,
        } => {
            work(owner, 1)?;
            let (bounds, serde_storage) = fsl_replay_base::shared_wire::serde_context();
            let horizon = horizon
                .checked_copy(bounds, serde_storage)
                .map_err(CauseCodecError::Stopped)?;
            if owner.0.is_none() {
                // No output owner funds this copy: keep the native set.
                return Ok(ProofBasisOutput::Funded(Arc::new(FundedBasis::Native(
                    ProofBasis::BoundedSolver {
                        method: *method,
                        horizon,
                        jumps: *jumps,
                        exhaustive: exhaustive.clone(),
                    },
                ))));
            }
            work(owner, exhaustive.len())?;
            let bytes = std::alloc::Layout::array::<
                fsl_replay_base::proof_result::solver_basis::BoundDimension,
            >(exhaustive.len())
            .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?
            .size();
            storage(owner, bytes)?;
            let mut dimensions = Vec::new();
            dimensions
                .try_reserve_exact(exhaustive.len())
                .map_err(|_| CauseCodecError::ProofBasisAllocation { requested: bytes })?;
            dimensions.extend(exhaustive.iter().copied());
            FundedBasis::BoundedSolver {
                method: *method,
                horizon,
                jumps: *jumps,
                exhaustive: dimensions,
            }
        }
        ProofBasis::InductiveSolver { method } => {
            FundedBasis::Native(ProofBasis::InductiveSolver { method: *method })
        }
        ProofBasis::Witness { sources } => FundedBasis::Native(ProofBasis::Witness {
            sources: vector(sources, owner, witness)?,
        }),
        ProofBasis::Reduced { reductions } => FundedBasis::Native(ProofBasis::Reduced {
            reductions: vector(reductions, owner, reduction)?,
        }),
    };
    Ok(ProofBasisOutput::Funded(Arc::new(copied)))
}
