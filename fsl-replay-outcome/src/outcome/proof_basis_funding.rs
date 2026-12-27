// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical owned proof-basis projection under the originating output owner.
//!
//! QSL-3899 assigns this funding policy directly. No existing criterion has
//! been mapped to it; FR-331-AC-87 instead specifies a semantic-incomplete
//! diagnostic and is not a resource-funding criterion.

use super::*;
use filament_exact::{ObjectReference, StorageLease};
use fsl_eval::simulation::{SampleProvenance, SymmetryClass};
use fsl_foundation::identity_text::WireLimits;
use fsl_replay_base::model_check::outcome::AppliedReduction;
use fsl_replay_base::proof_result::solver_basis::SolverMethod;
use fsl_replay_base::proof_result::RetainedOutput;
use fsl_replay_base::proof_result::{ExactBound, ExactEntry, ExactOrBounds};
use fsl_replay_base::result::terminal_data::ExactRational;
use fsl_replay_base::result::CauseCodecError;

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

struct Admission<'a> {
    wire: &'a WireLimits<'a>,
    held: StorageLease,
}

fn storage(owner: &mut Admission<'_>, bytes: usize) -> Result<(), CauseCodecError> {
    owner.wire.bounds.poll()?;
    let requested = owner
        .held
        .bytes()
        .checked_add(filament_exact::length_amount(bytes))
        .ok_or(CauseCodecError::PathAdmissionSizeOverflow)?;
    owner.held.resize(requested)?;
    Ok(())
}

fn text(source: &str, owner: &mut Admission<'_>) -> Result<String, CauseCodecError> {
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
    owner: &mut Admission<'_>,
    mut copy: impl FnMut(&T, &mut Admission<'_>) -> Result<U, CauseCodecError>,
) -> Result<Vec<U>, CauseCodecError> {
    let bytes = std::alloc::Layout::array::<U>(source.len())
        .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?
        .size();
    storage(owner, bytes)?;
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(source.len())
        .map_err(|_| CauseCodecError::ProofBasisAllocation { requested: bytes })?;
    for value in source {
        owner.wire.bounds.poll()?;
        copied.push(copy(value, owner)?);
    }
    Ok(copied)
}

fn exact(
    source: &ExactRational,
    owner: &mut Admission<'_>,
) -> Result<ExactRational, CauseCodecError> {
    let value = source.value();
    let bounds = owner.wire.bounds;
    let storage = owner.wire.storage;
    let copied = value.checked_copy(bounds, storage)?;
    Ok(ExactRational::new(copied, bounds, storage)?)
}

fn bound(source: &ExactBound, owner: &mut Admission<'_>) -> Result<ExactBound, CauseCodecError> {
    owner.wire.bounds.poll()?;
    match source {
        ExactBound::Finite(value) => exact(value, owner).map(ExactBound::Finite),
        ExactBound::Infinity => Ok(ExactBound::Infinity),
    }
}

fn reference(
    source: &ObjectReference,
    owner: &mut Admission<'_>,
) -> Result<ObjectReference, CauseCodecError> {
    owner.wire.bounds.poll()?;
    Ok(source.clone())
}

fn entry(source: &ExactEntry, owner: &mut Admission<'_>) -> Result<ExactEntry, CauseCodecError> {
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
    owner.wire.bounds.poll()?;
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
    owner.wire.bounds.poll()?;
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

/// Copy the owned wire projection under the originating bounds and storage.
/// The original native proof and all its evidence remain borrowed and intact.
pub(super) fn project(
    source: &ProofBasis,
    wire: &WireLimits<'_>,
) -> Result<ProofBasisOutput, CauseCodecError> {
    project_using(source, wire, false)
}

/// Keep the native inspection view for a context-free outcome item.
pub(super) fn project_native(source: &ProofBasis) -> Result<ProofBasisOutput, CauseCodecError> {
    project_using(source, &writer_wire_limits(), true)
}

fn project_using(
    source: &ProofBasis,
    wire: &WireLimits<'_>,
    keep_native_solver: bool,
) -> Result<ProofBasisOutput, CauseCodecError> {
    let held = RetainedOutput::<FundedBasis>::reserve(wire.bounds, wire.storage)?;
    let mut admission = Admission { wire, held };
    let basis = copy(source, &mut admission, keep_native_solver)?;
    Ok(ProofBasisOutput::Funded(RetainedOutput::from_reserved(
        basis,
        admission.held,
    )))
}

fn copy(
    source: &ProofBasis,
    owner: &mut Admission<'_>,
    keep_native_solver: bool,
) -> Result<FundedBasis, CauseCodecError> {
    Ok(match source {
        ProofBasis::Checks { success_checks } => FundedBasis::Native(ProofBasis::Checks {
            success_checks: *success_checks,
        }),
        ProofBasis::Linked { basis, .. } => return copy(basis, owner, keep_native_solver),
        ProofBasis::Verus { function, tool } => FundedBasis::Native(ProofBasis::Verus {
            function: vector(function, owner, |part, owner| text(part, owner))?,
            tool: fsl_replay_base::proof_result::VerusProofTool {
                name: text(&tool.name, owner)?,
                version: text(&tool.version, owner)?,
                options: vector(&tool.options, owner, |option, owner| text(option, owner))?,
            },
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
            let horizon = horizon.checked_copy(owner.wire.bounds, owner.wire.storage)?;
            let bytes = std::alloc::Layout::array::<
                fsl_replay_base::proof_result::solver_basis::BoundDimension,
            >(exhaustive.len())
            .map_err(|_| CauseCodecError::PathAdmissionSizeOverflow)?
            .size();
            storage(owner, bytes)?;
            if keep_native_solver {
                let mut dimensions = std::collections::BTreeSet::new();
                for dimension in exhaustive {
                    owner.wire.bounds.poll()?;
                    dimensions.insert(*dimension);
                }
                return Ok(FundedBasis::Native(ProofBasis::BoundedSolver {
                    method: *method,
                    horizon,
                    jumps: *jumps,
                    exhaustive: dimensions,
                }));
            }
            let mut dimensions = Vec::new();
            dimensions
                .try_reserve_exact(exhaustive.len())
                .map_err(|_| CauseCodecError::ProofBasisAllocation { requested: bytes })?;
            for dimension in exhaustive {
                owner.wire.bounds.poll()?;
                dimensions.push(*dimension);
            }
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
    })
}
