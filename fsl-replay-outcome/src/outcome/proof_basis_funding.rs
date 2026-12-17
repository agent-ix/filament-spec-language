// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical owned proof-basis projection under the originating output owner.
//!
//! QSL-3899 assigns this funding policy directly. No existing criterion has
//! been mapped to it; FR-331-AC-87 instead specifies a semantic-incomplete
//! diagnostic and is not a resource-funding criterion.

use super::*;
use filament_exact::{ObjectReference, ValueFundingRequest};
use fsl_eval::simulation::{SampleProvenance, SymmetryClass};
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::model_check::outcome::AppliedReduction;
use fsl_replay_base::proof_result::solver_basis::SolverMethod;
use fsl_replay_base::proof_result::{ExactBound, ExactEntry, ExactOrBounds};
use fsl_replay_base::result::terminal_data::ExactRational;
use fsl_replay_base::result::CauseCodecError;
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

fn work(owner: &mut OutputAdmission, count: usize) -> Result<(), CauseCodecError> {
    owner
        .admit_work(u64::try_from(count).map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?)
        .map_err(CauseCodecError::OutputAdmission)
}

fn storage(owner: &mut OutputAdmission, bytes: usize) -> Result<(), CauseCodecError> {
    owner
        .admit_value_funding(ValueFundingRequest::InitializePayload {
            retention: filament_exact::ValueRetention::Kept,
            initialized_bytes: bytes,
        })
        .map_err(CauseCodecError::OutputAdmission)?;
    owner
        .admit_value_funding(ValueFundingRequest::Reserve { bytes })
        .map_err(CauseCodecError::OutputAdmission)
}

fn text(source: &str, owner: &mut OutputAdmission) -> Result<String, CauseCodecError> {
    work(
        owner,
        source
            .len()
            .checked_add(1)
            .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?,
    )?;
    storage(owner, source.len())?;
    let mut copied = String::new();
    copied
        .try_reserve_exact(source.len())
        .map_err(|_| CauseCodecError::ProofBasisAllocation {
            requested: source.len(),
        })?;
    copied.push_str(source);
    Ok(copied)
}

fn vector<T, U>(
    source: &[T],
    owner: &mut OutputAdmission,
    mut copy: impl FnMut(&T, &mut OutputAdmission) -> Result<U, CauseCodecError>,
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

fn rational(
    source: &filament_exact::Rational,
    owner: &mut OutputAdmission,
) -> Result<filament_exact::Rational, CauseCodecError> {
    let mut admission = fsl_replay_base::result::identity_admission::IdentityAdmission::new(owner);
    let copied = source.try_clone_with_budget(&mut admission);
    admission.stopped()?;
    copied.map_err(CauseCodecError::ProofBasisIntegerCopy)
}

fn exact(
    source: &ExactRational,
    owner: &mut OutputAdmission,
) -> Result<ExactRational, CauseCodecError> {
    rational(source.value(), owner).map(ExactRational::new)
}

fn bound(source: &ExactBound, owner: &mut OutputAdmission) -> Result<ExactBound, CauseCodecError> {
    work(owner, 1)?;
    match source {
        ExactBound::Finite(value) => exact(value, owner).map(ExactBound::Finite),
        ExactBound::Infinity => Ok(ExactBound::Infinity),
    }
}

fn reference(
    source: &ObjectReference,
    owner: &mut OutputAdmission,
) -> Result<ObjectReference, CauseCodecError> {
    source
        .try_clone_with_funding(&mut |event| owner.admit_value_funding(event))
        .map_err(|failure| match failure {
            filament_exact::ValueFundingError::Policy(failure) => {
                CauseCodecError::OutputAdmission(failure)
            }
            failure => CauseCodecError::ProofBasisIdentityCopy(failure),
        })
}

fn entry(source: &ExactEntry, owner: &mut OutputAdmission) -> Result<ExactEntry, CauseCodecError> {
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
    owner: &mut OutputAdmission,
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
    owner: &mut OutputAdmission,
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
    owner: &mut OutputAdmission,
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
    mut source: &ProofBasis,
    owner: &mut OutputAdmission,
) -> Result<ProofBasisOutput, CauseCodecError> {
    while let ProofBasis::Linked { basis, .. } = source {
        work(owner, 1)?;
        source = basis;
    }
    work(owner, 1)?;
    owner
        .admit_output_materialization(fsl_replay_base::proof_result::shared_storage_bytes::<
            FundedBasis,
        >())
        .map_err(CauseCodecError::OutputAdmission)?;
    let copied = match source {
        ProofBasis::Checks { success_checks } => FundedBasis::Native(ProofBasis::Checks {
            success_checks: *success_checks,
        }),
        ProofBasis::Verus { function, tool } => FundedBasis::Native(ProofBasis::Verus {
            function: vector(function, owner, |part, owner| text(part, owner))?,
            tool: fsl_replay_base::proof_result::VerusProofTool {
                name: text(&tool.name, owner)?,
                version: text(&tool.version, owner)?,
                options: vector(&tool.options, owner, |option, owner| text(option, owner))?,
            },
        }),
        ProofBasis::Linked { .. } => unreachable!("the wire basis is the inner proof"),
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
                horizon: fsl_replay_base::proof_result::solver_basis::SolverHorizon::new(rational(
                    horizon.seconds(),
                    owner,
                )?)
                .expect("the original horizon was nonnegative"),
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
