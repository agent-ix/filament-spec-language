// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-151 conformance/redefinition/subsetting axis checking
//! (`filament.model.conformance.variance/v1`,
//! `filament.model.conformance.multiplicity/v1`,
//! `filament.model.conformance.effect/v1` and
//! `filament.model.conformance.refinement/v1`).
//!
//! Standalone axes use one shared model index and caller-owned meter.
//! Normalization owns structural target resolution for fields and
//! operations; its completed view supplies the qualify/inherit facts that
//! price each type axis. Package checking composes these axes after every
//! genuine source clause has completed, and consumes only that checker's
//! retained facts for exposed writers' refinement obligations.
//!
//! Every axis is exhaustive when its charge admits. An owning work charge
//! precedes each bounded ancestor walk, and any denial withholds the
//! unfinished stage's failures. The operation contract construction is
//! Liskov-correct by its inherited disjunction/conjunction and does not
//! require a separate implication check.
//!
//! [`resolve_redefinition_target`] remains a standalone single-target
//! query. The package path uses normalization's one global phase-four
//! authority for inherited target eligibility and competing redefiners.
#![allow(
    clippy::large_enum_variant,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline"
)]
#![allow(
    clippy::result_large_err,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline for typed model-admission failures"
)]

use crate::model::accounting::{
    NormalizationStage, NormalizationStepLimit, NormalizationSteps, NormalizationVisitFailure,
    StepVisit,
};
use crate::model::domain_package::{
    unaliased, DomainPackageRecord, Multiplicity, OperationParameterRecord, ValueTypeRef,
};
use crate::model::index::ModelIndex;
use crate::model::normalize::{EffectiveParameterType, ModelRefusal, ModelRefusalCause};
use filament_checked::key::DeclarationKey;
use filament_exact::{Bounds, Presence, Stop, StorageBudget};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

/// One failing conformance axis: `{axis, code, cause, detail}`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AxisFailure {
    /// The axis name, e.g. `"value-type"`, `"parameter-multiplicity"`.
    pub axis: &'static str,
    /// The stable top-level code.
    pub code: Code,
    /// The FR-151-specific cause tag.
    pub cause: ModelRefusalCause,
    /// A human-readable detail naming the offending declarations.
    pub detail: String,
}

/// The substantive result of one conformance check, once every axis charge
/// admitted.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConformanceOutcome {
    /// Every axis passed.
    Compatible,
    /// At least one axis failed; every failure, in axis order (checking is
    /// exhaustive, never stop-at-first, under the limits).
    Refused(Vec<AxisFailure>),
}

/// The outcome of one conformance check attempt, mirroring
/// [`crate::model::normalize::NormalizeOutcome`]'s three-way shape.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConformanceCheckOutcome {
    /// Every axis charge was admitted; see the substantive [`ConformanceOutcome`].
    Completed(ConformanceOutcome),
    /// A real defect, such as a dangling member reference, refused the check.
    Refused(ModelRefusal),
    /// An owning meter charge or a per-walk ancestor edge was denied.
    Incomplete(NormalizationStepLimit),
    /// The caller's bounds or storage stopped the check; no axis verdict.
    Stopped(Stop),
}

impl From<NormalizationVisitFailure> for ConformanceCheckOutcome {
    fn from(failure: NormalizationVisitFailure) -> Self {
        match failure {
            NormalizationVisitFailure::Limit(limit) => Self::Incomplete(limit),
            NormalizationVisitFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// The outcome of resolving which inherited member a redefining member's
/// own inline `redefines` property (`model-complete.md`:162) actually
/// targets.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RedefinitionTargetOutcome {
    /// A valid inherited target.
    Resolved(DeclarationKey),
    /// `redefining`'s own `redefines` names no genuinely inherited member:
    /// either it names a member declared directly on `redefining`'s own
    /// owner rather than a proper ancestor, or the owner does not actually
    /// specialize the named target's declaring type.
    Refused {
        /// FR-151's cause tag.
        cause: ModelRefusalCause,
        /// `redefining`'s own `(redefining key, stated target)` pair —
        /// `None` when `redefining` declares no `redefines` at all. Its
        /// inline `redefines` property (`model-complete.md`:162) is
        /// singular, so this is at most one candidate.
        candidate: Option<(DeclarationKey, DeclarationKey)>,
    },
}

/// `filament.model.conformance.multiplicity/v1`: does `from` conform to `to`?
/// `[l1,u1] = to`, `[l2,u2] = from`: conforms exactly when `l1 <= l2` and
/// `u2 <= u1` (`None` is unbounded, greater than every finite value), and
/// `ordered`/`unique` are equal.
pub(super) fn multiplicity_conforms(from: &Multiplicity, to: &Multiplicity) -> bool {
    if from.ordered != to.ordered || from.unique != to.unique {
        return false;
    }
    if from.lower < to.lower {
        return false;
    }
    match (from.upper, to.upper) {
        (Some(u2), Some(u1)) => u2 <= u1,
        (None, Some(_)) => false,
        (Some(_), None) => true,
        (None, None) => true,
    }
}

fn charge_axis(meter: &mut NormalizationSteps) -> Result<(), NormalizationVisitFailure> {
    meter.visit(StepVisit::new(NormalizationStage::ConformanceAxis))
}

/// Refinement follows a field pair's multiplicity axis exactly once.
pub fn charge_refinement_axis(
    meter: &mut NormalizationSteps,
) -> Result<(), NormalizationVisitFailure> {
    charge_axis(meter)
}

fn charge_type_axis(
    index: &ModelIndex,
    value_type: &crate::model::domain_package::ValueTypeRef,
    meter: &mut NormalizationSteps,
) -> Result<(), NormalizationVisitFailure> {
    meter.visit(
        StepVisit::new(NormalizationStage::ConformanceAxis)
            .steps(index.type_fact_count(value_type)),
    )
}

/// The type a parameter's `typeRef` and presence give (FSpec FR-322 step 4),
/// as whether it is `Option<X>`, and `X`. Presence `optional` and a single
/// option value type over `X` are one type (FSpec FR-154 "Presence and
/// option"). Multiplicity is judged on its own axis.
#[implements("FSpec-FR-151-AC-21")]
fn parameter_type<'a>(
    index: &'a ModelIndex,
    parameter: &'a OperationParameterRecord,
) -> (bool, &'a ValueTypeRef) {
    if parameter.presence == Presence::Optional {
        return (true, &parameter.value_type);
    }
    let single = parameter.multiplicity.lower == 1 && parameter.multiplicity.upper == Some(1);
    let option = unaliased(&parameter.value_type, |key| index.record(key))
        .filter(|(_, sequences)| single && *sequences == 0)
        .and_then(|(value_type, _)| value_type.as_package())
        .and_then(|key| match index.record(key) {
            Some(DomainPackageRecord::OptionType(option)) => Some(&option.inner),
            _ => None,
        });
    match option {
        Some(inner) => (true, inner),
        None => (false, &parameter.value_type),
    }
}

pub(crate) fn missing_member(cause: ModelRefusalCause, identity: &str, role: &str) -> ModelRefusal {
    ModelRefusal {
        code: Code::DanglingReference,
        cause,
        detail: format!("{role} {identity} is not a declared member of the domain package"),
    }
}

/// Checks a field redefinition's `value-type` and `multiplicity` axes
/// (`filament.model.conformance.variance/v1`, `.../multiplicity/v1`).
pub fn check_field_redefinition(
    index: &ModelIndex,
    redefining_key: &DeclarationKey,
    redefined_key: &DeclarationKey,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> ConformanceCheckOutcome {
    field_redefinition(index, redefining_key, redefined_key, meter, bounds, storage).unwrap_or_else(ConformanceCheckOutcome::Stopped)
}

/// [`check_field_redefinition`], with the caller's kernel stop as `Err`.
fn field_redefinition(
    index: &ModelIndex,
    redefining_key: &DeclarationKey,
    redefined_key: &DeclarationKey,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ConformanceCheckOutcome, Stop> {
    let Some(redefining) = index.field(redefining_key) else {
        return Ok(ConformanceCheckOutcome::Refused(missing_member(
            ModelRefusalCause::UnknownRedefining {
                member: redefining_key.clone(),
            },
            &redefining_key.node,
            "redefining field",
        )));
    };
    let Some(redefined) = index.field(redefined_key) else {
        return Ok(ConformanceCheckOutcome::Refused(missing_member(
            ModelRefusalCause::UnknownRedefined {
                member: redefined_key.clone(),
            },
            &redefined_key.node,
            "redefined field",
        )));
    };

    let mut failures = Vec::new();

    if let Err(incomplete) = charge_type_axis(index, &redefining.value_type, meter) {
        return Ok(incomplete.into());
    }
    match index.value_conformance_walk(
        &redefining.value_type,
        &redefined.value_type,
        meter.limits().ancestor_steps,
    ) {
        Ok(true) => {}
        Ok(false) => failures.push(AxisFailure {
            axis: "value-type",
            code: Code::IllTyped,
            cause: ModelRefusalCause::VarianceResult,
            detail: format!(
                "{} does not conform to {}",
                index.spelling(
                    &redefining.value_type,
                    &super::spelling::MemberSlot::Field(redefining_key.clone()),
                    bounds,
                    storage,
                )?,
                index.spelling(
                    &redefined.value_type,
                    &super::spelling::MemberSlot::Field(redefined_key.clone()),
                    bounds,
                    storage,
                )?
            ),
        }),
        Err(incomplete) => return Ok(ConformanceCheckOutcome::Incomplete(incomplete)),
    }

    if let Err(incomplete) = charge_axis(meter) {
        return Ok(incomplete.into());
    }
    if !multiplicity_conforms(&redefining.multiplicity, &redefined.multiplicity) {
        failures.push(AxisFailure {
            axis: "multiplicity",
            code: Code::IllTyped,
            cause: ModelRefusalCause::MultiplicityNarrowing {
                from: redefining.multiplicity,
                to: redefined.multiplicity,
            },
            detail: format!(
                "{:?} does not conform to {:?}",
                redefining.multiplicity, redefined.multiplicity
            ),
        });
    }

    Ok(if failures.is_empty() {
        ConformanceCheckOutcome::Completed(ConformanceOutcome::Compatible)
    } else {
        ConformanceCheckOutcome::Completed(ConformanceOutcome::Refused(failures))
    })
}

/// Checks a subsetting pair's `subsetting-type` and `multiplicity` axes
/// (same rule as field redefinition, different cause on the type axis).
/// Runtime population-membership checking
/// (`binding.subset-value`/`subsetting-violation`) is FR-153 territory, not
/// this static check.
pub fn check_subsetting(
    index: &ModelIndex,
    subsetting_key: &DeclarationKey,
    subsetted_key: &DeclarationKey,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> ConformanceCheckOutcome {
    subsetting(index, subsetting_key, subsetted_key, meter, bounds, storage).unwrap_or_else(ConformanceCheckOutcome::Stopped)
}

/// [`check_subsetting`], with the caller's kernel stop as `Err`.
fn subsetting(
    index: &ModelIndex,
    subsetting_key: &DeclarationKey,
    subsetted_key: &DeclarationKey,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ConformanceCheckOutcome, Stop> {
    let Some(subsetting) = index.field(subsetting_key) else {
        return Ok(ConformanceCheckOutcome::Refused(missing_member(
            ModelRefusalCause::UnknownSubsetting {
                member: subsetting_key.clone(),
            },
            &subsetting_key.node,
            "subsetting field",
        )));
    };
    let Some(subsetted) = index.field(subsetted_key) else {
        return Ok(ConformanceCheckOutcome::Refused(missing_member(
            ModelRefusalCause::UnknownSubsetted {
                member: subsetted_key.clone(),
            },
            &subsetted_key.node,
            "subsetted field",
        )));
    };

    let mut failures = Vec::new();

    if let Err(incomplete) = charge_type_axis(index, &subsetting.value_type, meter) {
        return Ok(incomplete.into());
    }
    match index.value_conformance_walk(
        &subsetting.value_type,
        &subsetted.value_type,
        meter.limits().ancestor_steps,
    ) {
        Ok(true) => {}
        Ok(false) => failures.push(AxisFailure {
            axis: "subsetting-type",
            code: Code::IllTyped,
            cause: ModelRefusalCause::SubsettingType {
                subsetting: subsetting.value_type.clone(),
                subsetted: subsetted.value_type.clone(),
            },
            detail: format!(
                "{} does not conform to {}",
                index.spelling(
                    &subsetting.value_type,
                    &super::spelling::MemberSlot::Field(subsetting_key.clone()),
                    bounds,
                    storage,
                )?,
                index.spelling(
                    &subsetted.value_type,
                    &super::spelling::MemberSlot::Field(subsetted_key.clone()),
                    bounds,
                    storage,
                )?
            ),
        }),
        Err(incomplete) => return Ok(ConformanceCheckOutcome::Incomplete(incomplete)),
    }

    if let Err(incomplete) = charge_axis(meter) {
        return Ok(incomplete.into());
    }
    if !multiplicity_conforms(&subsetting.multiplicity, &subsetted.multiplicity) {
        failures.push(AxisFailure {
            axis: "multiplicity",
            code: Code::IllTyped,
            cause: ModelRefusalCause::MultiplicityNarrowing {
                from: subsetting.multiplicity,
                to: subsetted.multiplicity,
            },
            detail: format!(
                "{:?} does not conform to {:?}",
                subsetting.multiplicity, subsetted.multiplicity
            ),
        });
    }

    Ok(if failures.is_empty() {
        ConformanceCheckOutcome::Completed(ConformanceOutcome::Compatible)
    } else {
        ConformanceCheckOutcome::Completed(ConformanceOutcome::Refused(failures))
    })
}

/// Checks an operation redefinition's arity, parameter, result and effect
/// axes. The precondition/postcondition axes never refuse (checked by
/// construction, per the module docs) but are still charged.
#[implements(
    "FSpec-FR-151-AC-4",
    "FSpec-FR-151-AC-21",
    "FR-082-AC-1",
    "FR-082-AC-5"
)]
pub fn check_operation_redefinition(
    index: &ModelIndex,
    redefining_key: &DeclarationKey,
    redefined_key: &DeclarationKey,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> ConformanceCheckOutcome {
    operation_redefinition(index, redefining_key, redefined_key, meter, bounds, storage).unwrap_or_else(ConformanceCheckOutcome::Stopped)
}

/// [`check_operation_redefinition`], with the caller's kernel stop as `Err`.
fn operation_redefinition(
    index: &ModelIndex,
    redefining_key: &DeclarationKey,
    redefined_key: &DeclarationKey,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ConformanceCheckOutcome, Stop> {
    let Some(redefining) = index.operation(redefining_key) else {
        return Ok(ConformanceCheckOutcome::Refused(missing_member(
            ModelRefusalCause::UnknownRedefining {
                member: redefining_key.clone(),
            },
            &redefining_key.node,
            "redefining operation",
        )));
    };
    let Some(redefined) = index.operation(redefined_key) else {
        return Ok(ConformanceCheckOutcome::Refused(missing_member(
            ModelRefusalCause::UnknownRedefined {
                member: redefined_key.clone(),
            },
            &redefined_key.node,
            "redefined operation",
        )));
    };

    let mut failures = Vec::new();

    // Arity.
    if let Err(incomplete) = charge_axis(meter) {
        return Ok(incomplete.into());
    }
    let arity_matches = redefining.parameters.len() == redefined.parameters.len();
    if !arity_matches {
        failures.push(AxisFailure {
            axis: "arity",
            code: Code::IllTyped,
            cause: ModelRefusalCause::TypeMismatch,
            detail: format!(
                "expected {} parameters, found {}",
                redefined.parameters.len(),
                redefining.parameters.len()
            ),
        });
    } else {
        for (i, (rp, dp)) in redefining
            .parameters
            .iter()
            .zip(redefined.parameters.iter())
            .enumerate()
        {
            let display_index = i + 1; // parameter 0 is the receiver, never checked here.

            let (declared_optional, declared_inner) = parameter_type(index, dp);
            let (redefining_optional, redefining_inner) = parameter_type(index, rp);
            if let Err(incomplete) = charge_type_axis(index, declared_inner, meter) {
                return Ok(incomplete.into());
            }
            // `Option<X>` and `X` never conform, in either direction.
            let conforms = if declared_optional == redefining_optional {
                index.value_conformance_walk(
                    declared_inner,
                    redefining_inner,
                    meter.limits().ancestor_steps,
                )
            } else {
                Ok(false)
            };
            match conforms {
                Ok(true) => {}
                Ok(false) => failures.push(AxisFailure {
                    axis: "parameter-type",
                    code: Code::IllTyped,
                    cause: ModelRefusalCause::VarianceParameter {
                        index: display_index,
                        declared: EffectiveParameterType {
                            optional: declared_optional,
                            value_type: declared_inner.clone(),
                        },
                        redefined: EffectiveParameterType {
                            optional: redefining_optional,
                            value_type: redefining_inner.clone(),
                        },
                    },
                    detail: {
                        let effective = |optional: bool, spelling: String| {
                            if optional {
                                format!("Option<{spelling}>")
                            } else {
                                spelling
                            }
                        };
                        let expected = index.spelling(
                            declared_inner,
                            &super::spelling::MemberSlot::Parameter {
                                operation: redefined_key.clone(),
                                position: i,
                            },
                            bounds,
                            storage,
                        )?;
                        let actual = index.spelling(
                            redefining_inner,
                            &super::spelling::MemberSlot::Parameter {
                                operation: redefining_key.clone(),
                                position: i,
                            },
                            bounds,
                            storage,
                        )?;
                        format!(
                            "parameter {display_index}: expected {} to conform to {}",
                            effective(declared_optional, expected),
                            effective(redefining_optional, actual)
                        )
                    },
                }),
                Err(incomplete) => return Ok(ConformanceCheckOutcome::Incomplete(incomplete)),
            }

            if let Err(incomplete) = charge_axis(meter) {
                return Ok(incomplete.into());
            }
            if !multiplicity_conforms(&dp.multiplicity, &rp.multiplicity) {
                failures.push(AxisFailure {
                    axis: "parameter-multiplicity",
                    code: Code::IllTyped,
                    cause: ModelRefusalCause::MultiplicityNarrowing {
                        from: dp.multiplicity,
                        to: rp.multiplicity,
                    },
                    detail: format!(
                        "parameter {display_index}: {:?} does not conform to {:?}",
                        dp.multiplicity, rp.multiplicity
                    ),
                });
            }
        }
    }

    // Result type.
    let result_work = match (&redefining.result, &redefined.result) {
        (Some(result), Some(_)) => index.type_fact_count(&result.value_type),
        _ => 1,
    };
    if let Err(incomplete) =
        meter.visit(StepVisit::new(NormalizationStage::ConformanceAxis).steps(result_work))
    {
        return Ok(incomplete.into());
    }
    match (&redefining.result, &redefined.result) {
        (Some(rr), Some(dr)) => {
            match index.value_conformance_walk(
                &rr.value_type,
                &dr.value_type,
                meter.limits().ancestor_steps,
            ) {
                Ok(true) => {}
                Ok(false) => failures.push(AxisFailure {
                    axis: "result-type",
                    code: Code::IllTyped,
                    cause: ModelRefusalCause::VarianceResult,
                    detail: format!(
                        "{} does not conform to {}",
                        index.spelling(
                            &rr.value_type,
                            &super::spelling::MemberSlot::Result(redefining_key.clone()),
                            bounds,
                            storage,
                        )?,
                        index.spelling(
                            &dr.value_type,
                            &super::spelling::MemberSlot::Result(redefined_key.clone()),
                            bounds,
                            storage,
                        )?
                    ),
                }),
                Err(incomplete) => return Ok(ConformanceCheckOutcome::Incomplete(incomplete)),
            }
        }
        (None, None) => {}
        _ => failures.push(AxisFailure {
            axis: "result-type",
            code: Code::IllTyped,
            cause: ModelRefusalCause::VarianceResult,
            detail: "one of the redefining/redefined operations has no result".to_owned(),
        }),
    }

    // Result multiplicity.
    if let Err(incomplete) = charge_axis(meter) {
        return Ok(incomplete.into());
    }
    if let (Some(rr), Some(dr)) = (&redefining.result, &redefined.result) {
        if !multiplicity_conforms(&rr.multiplicity, &dr.multiplicity) {
            failures.push(AxisFailure {
                axis: "result-multiplicity",
                code: Code::IllTyped,
                cause: ModelRefusalCause::MultiplicityNarrowing {
                    from: rr.multiplicity,
                    to: dr.multiplicity,
                },
                detail: format!(
                    "{:?} does not conform to {:?}",
                    rr.multiplicity, dr.multiplicity
                ),
            });
        }
    }

    // Effect. A write is covered when it is granted directly or reaches a
    // granted field through the redefinition chain
    // ([`ModelIndex::redefinition_reaches`]; FSL #171) -- not just one hop, since
    // model-complete.md:56/:64 make a multi-hop chain like `C.x -> B.x ->
    // A.x` legal with no direct `C.x -> A.x` record.
    if let Err(incomplete) = charge_axis(meter) {
        return Ok(incomplete.into());
    }
    // An every-object write must be granted to every object by the redefined
    // effect; a receiver-scoped write is also covered by a receiver-scoped
    // grant.
    let writes = redefining
        .effect
        .modifies
        .iter()
        .map(|write| (write, false))
        .chain(
            redefining
                .effect
                .receiver_modifies
                .iter()
                .map(|write| (write, true)),
        );
    for (write, receiver_only) in writes {
        if let Err(failure) = charge_axis(meter) {
            return Ok(failure.into());
        }
        let covered = index.redefinition_walk(
            write,
            |candidate| {
                redefined.effect.modifies.contains(candidate)
                    || (receiver_only && redefined.effect.receiver_modifies.contains(candidate))
            },
            || meter.visit(StepVisit::new(NormalizationStage::ConformanceAxis)),
        );
        let covered = match covered {
            Ok(covered) => covered,
            Err(NormalizationVisitFailure::Limit(limit)) => {
                return Ok(ConformanceCheckOutcome::Incomplete(limit))
            }
            Err(NormalizationVisitFailure::Stopped(stop)) => {
                return Ok(ConformanceCheckOutcome::Stopped(stop))
            }
        };
        if !covered {
            failures.push(AxisFailure {
                axis: "effect",
                code: Code::IllTyped,
                cause: ModelRefusalCause::EffectEscape {
                    field: write.clone(),
                },
                detail: format!(
                    "write {} is not covered by the redefined effect",
                    write.node
                ),
            });
        }
    }
    for (create, grants) in [
        (&redefining.effect.creates, &redefined.effect.creates),
        (&redefining.effect.deletes, &redefined.effect.deletes),
    ] {
        for entry in create {
            let mut covered = false;
            for grant in grants {
                if let Err(failure) = charge_axis(meter) {
                    return Ok(failure.into());
                }
                let result = index.conformance_walk_counted(
                    entry,
                    grant,
                    meter.limits().ancestor_steps,
                    || meter.visit(StepVisit::new(NormalizationStage::ConformanceAxis)),
                );
                let result = match result {
                    Ok(result) => result,
                    Err(NormalizationVisitFailure::Limit(limit)) => {
                        return Ok(ConformanceCheckOutcome::Incomplete(limit))
                    }
                    Err(NormalizationVisitFailure::Stopped(stop)) => {
                        return Ok(ConformanceCheckOutcome::Stopped(stop))
                    }
                };
                match result {
                    Ok(true) => {
                        covered = true;
                    }
                    Ok(false) => {}
                    Err(incomplete) => return Ok(ConformanceCheckOutcome::Incomplete(incomplete)),
                }
            }
            if !covered {
                failures.push(AxisFailure {
                    axis: "effect",
                    code: Code::IllTyped,
                    cause: ModelRefusalCause::EffectEscape {
                        field: entry.clone(),
                    },
                    detail: format!("{} is not covered by the redefined effect", entry.node),
                });
            }
        }
    }

    // Precondition/postcondition: checked by construction, never refuses.
    if let Err(incomplete) = charge_axis(meter) {
        return Ok(incomplete.into());
    }
    if let Err(incomplete) = charge_axis(meter) {
        return Ok(incomplete.into());
    }

    Ok(if failures.is_empty() {
        ConformanceCheckOutcome::Completed(ConformanceOutcome::Compatible)
    } else {
        ConformanceCheckOutcome::Completed(ConformanceOutcome::Refused(failures))
    })
}

/// Resolves whether `redefining`'s own inline `redefines` property
/// (`model-complete.md`:162) names a genuinely inherited target: a member
/// declared on a proper ancestor of `redefining`'s own owner (read from the
/// index, never a caller-supplied claim), not on that owner itself.
///
/// This covers R07's *first* shape only: one redefining member queried in
/// isolation, whose own stated `redefines` resolves or does not. It cannot
/// see sibling redefiners of the same target (querying `B/z` alone has no
/// visibility into `B/z2`), so it does not — and cannot — detect R07's
/// *second* shape, several distinct members all redefining one shared
/// inherited target (field or operation alike). That contention check runs
/// where the real boundary can see every redefiner at once: `normalize.rs`'s
/// phase 4 (`apply_redefinitions`), not here. This function is currently
/// unwired from `src/`'s pipeline (like its `conformance.rs` siblings); FSL
/// #165 composes it into the real pipeline's `conformance.axis` accounting.
///
/// `max_ancestor_steps` is the caller's `ancestor_steps` ceiling for the one
/// owner-to-target-owner conformance walk this performs, used as given: a
/// target owner `n` generalization steps up is reached at a ceiling of `n`,
/// and one step more refuses `ModelRefusalCause::AncestorSteps`.
pub fn resolve_redefinition_target(
    index: &ModelIndex,
    redefining: &DeclarationKey,
    max_ancestor_steps: u64,
) -> Result<RedefinitionTargetOutcome, ModelRefusal> {
    let own_redefines = index
        .field(redefining)
        .and_then(|field| field.redefines.clone())
        .or_else(|| {
            index
                .operation(redefining)
                .and_then(|operation| operation.redefines.clone())
        });
    let Some(target) = own_redefines else {
        // `redefining` declares no `redefines` property of its own: there is
        // no candidate edge to name, so `redefiners` is empty and `target`
        // falls back to `redefining` itself (L4, #204 round 1) -- this
        // branch carries no test of its own (see this function's own doc:
        // unwired from `src/`'s pipeline, FSL #165), and `candidate: None`
        // right below already tells a caller no target was ever found.
        return Ok(RedefinitionTargetOutcome::Refused {
            cause: ModelRefusalCause::RedefinitionTarget {
                redefiners: Vec::new(),
                target: redefining.clone(),
            },
            candidate: None,
        });
    };

    let owner = index.member_owner(redefining).expect(
        "redefining names a declared field or operation member, indexed by ModelIndex::build under its own owner",
    );
    if let Some(target_owner) = index.member_owner(&target) {
        if target_owner != owner
            && index.conforms(
                owner,
                target_owner,
                max_ancestor_steps,
                fsl_foundation::Setting::ModelAncestorSteps,
            )?
        {
            return Ok(RedefinitionTargetOutcome::Resolved(target));
        }
    }

    Ok(RedefinitionTargetOutcome::Refused {
        cause: ModelRefusalCause::RedefinitionTarget {
            redefiners: vec![redefining.clone()],
            target: target.clone(),
        },
        candidate: Some((redefining.clone(), target)),
    })
}
