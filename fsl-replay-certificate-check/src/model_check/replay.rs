// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-128 (ADR-018 CX-3, DL-5, UE-5, UE-6): `replay_model_trace`, the
//! replay facade's entry for a finite-prefix model counterexample.
//!
//! It recompiles the request's package by FR-098's rules,
//! re-admits the subject from the byte provision and the
//! request's universes, re-executes each step of the prefix through FR-120's
//! `ModelSystem` (a step's post-state key selects its successor among the
//! post-states of its transition identity), and then checks what the
//! counterexample claims of the prefix:
//!
//! - a formula counterexample (CX-3): a finite prefix or, with its
//!   [`Lasso`](crate::Lasso), a loop that closes at its entry state and is
//!   fair under the recompiled clause's fairness set, on which the clause's
//!   formula evaluates false by FR-125 (ADR-018 SM-8 reads the lasso);
//! - a deadlock counterexample (ADR-018 DL-5): no transition identity is
//!   enabled at the last state and no `terminal` declaration intends it;
//! - an undefined-evaluation counterexample of the deadlock-freedom item
//!   (UE-5, UE-6): the first replayed position at which a contract
//!   conjunction or a `terminal when` predicate is undefined, or the state
//!   constraint the payload names (ADR-021 SC-2), is the payload's `where`,
//!   at its locus, with its cause.
//!
//! The envelope's `clause_node` and `occurrence_key` resolve the item
//! before any admission. A payload only a package-level freedom item has
//! refuses `unsupported_construct`/`not-yet-implemented`. Any
//! other identity names an authored clause: the recompiled package's
//! temporal clause node of that `clause_node`, whose `claim` occurrence the
//! envelope's `occurrence_key` must equal, and whose fairness set the
//! payload's must equal; a package with no such node refuses
//! `stale_dependency`/`content-mismatch`. Replay needs no model checker and
//! no solver, and reads no path, environment variable or clock.

use crate::certificate::closure::{admit_capacity_rule, CapacityAdmissionRefusal};
use filament_exact::NodeKey;
use fsl_replay_base::request::ByteProvisionExt as _;
use letters::{replayed_letters, ReplayedLetters};
use std::borrow::Borrow;
use std::collections::BTreeMap;

use crate::certificate::fairness::{check_loop, enablement_constraint};
use crate::certificate::protocol_fairness::{fairness_set, protocol_constraints, FairnessInputs};
use filament_checked::model::temporal::Activation;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_contract_model::CheckedSchedulabilityKind;
use filament_exact::{CancelCause, Stop, ValueType};
use filament_semantic_value::catalog::{Category, InternalFault};
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{Constraint, EdgeLabel, Identity, LassoFairness, LoopStep};
use fsl_eval::model_subject::{ModelInstance, ModelLetters, ModelSubject, ProtocolSubject};
use fsl_eval::simulation::model::{
    ClaimInstances, ClauseLetters, DecisiveObservation, ModelSimState, ModelSimulationRequest,
    ModelSystem, NoClaimInstances, ReferenceBudget, TerminalClass,
};
use fsl_eval::simulation::protocol::{
    live_instance_bound, MemoryModel, ProtocolFairness, ProtocolFairnessError,
    ProtocolLoopProofKind, ProtocolLoopProofTarget, ProtocolRefusal, ProtocolSystem,
    ProtocolTransition, Sc, StepKind, SubjectMemory,
};
use fsl_eval::simulation::{
    ConstraintValue, Cut, Expansion, ExpansionFailure, SubjectSystem, SubjectTransition,
    TransitionSystem,
};
use fsl_eval::temporal::{
    evaluate_open_prefix, evaluate_with_enabledness, CheckedProtocolWalk, ProtocolWalkError,
    ReplayedPosition, TemporalOutcome, TemporalTrace, UndefinedCause,
};
use fsl_foundation::diagnostic::{Code, LimitExceeded};
use fsl_foundation::Setting;
use fsl_package_base::CheckedPackage;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

#[cfg(test)]
mod handoff_supply_tests;
use crate::certificate::package_binding as identity;
mod letters;
mod observations;
pub use observations::{ModelTraceObservation, ModelTraceReplayResult, ModelTraceSettlement};
pub mod global_conformance;
pub mod native_wire;
mod task_product;
mod timed;
mod undefined;
use fsl_replay_base::proof_result::native_prefix_refusal::{
    NativeProtocolPrefixMember, NativeProtocolPrefixRefusal,
};
pub use native_wire::{
    clone_recording_read_json, materialize_recording_read_json,
    materialize_recording_read_json_with_ordinary_items, project_native_protocol_node_text,
    project_native_protocol_output, read_native_protocol_node_key, read_native_protocol_step_owned,
    replay_model_wire, replay_protocol_wire, with_native_protocol_prefix, CheckedItemSource,
    NativeProtocolPrefixView,
};
pub use task_product::replay_task_product_counterexample;

#[cfg(test)]
#[path = "../../../fsl-semantics/tests/support/tc1070.rs"]
#[allow(dead_code, clippy::duplicate_mod)]
mod qsl_2204_tc1070;

pub(super) use self::timed::timed_prefix;

pub use fsl_replay_base::result::wire::fairness::StrongFairnessHint;

use crate::bounds::ReplayLimits;
#[cfg(feature = "test-support")]
use crate::certificate::subject::TimedReplay;
use crate::certificate::subject::{CheckedSubject, ModelTraceSubject, SubjectPackage};
use crate::execute::recompile::request_limits;
use crate::execute::refusal::ReplayRefusal;
use crate::model_check::counterexample::{
    ClosureStutter, CounterexampleKind, Lasso, StepSite, TemporalCounterexample,
    UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use crate::model_check::race_replay::reproduces;
use crate::request::decoder::ReplayRequestWire;
use crate::request::ReplayRequest;
use crate::result::{DisagreementCause, ReplayResultVerdict};
use crate::target::{ModelSubjectTarget, ReplayTarget};
use crate::witness::WitnessEnvelope;
use fsl_replay_base::witness_payload::FamilyPayload;

use fsl_replay_base::model_check::replay::vocabulary;
pub use vocabulary::{
    HandoffSupply, ModelTraceValue, ProtocolTraceEnd, ProtocolTraceRun, ProtocolTraceSubject,
};

pub use crate::trace_refusal::{ClosureRule, DelayBar, ModelTraceRefusal};

/// FSpec FR-364 "Closure stutter", before any step is re-executed: each
/// listed closure step, in wire order, must be in its item's alphabet
/// (`selected`), be the sole step of the loop, belong to a formula
/// counterexample and carry no `delay`. The first step to fail is refused at
/// the pointer of the first rule it breaks.
pub(super) fn check_closure_stutters<T: SubjectTransition>(
    payload: &TemporalCounterexample<T>,
    selected: bool,
) -> Result<(), ReplayRefusal> {
    let sole = payload.closure_loop().is_some();
    for step in &payload.closure_stutters {
        let site = step.site.pointer();
        let broken = if !selected {
            Some((ClosureRule::Alphabet, format!("{site}/transition/type")))
        } else if !(sole && step.site == StepSite::Loop(0)) {
            Some((ClosureRule::Placement, format!("{site}/transition/type")))
        } else if !matches!(payload.kind, CounterexampleKind::Formula) {
            Some((ClosureRule::Kind, format!("{site}/transition/type")))
        } else if step.delay.is_some() {
            Some((ClosureRule::Delay, format!("{site}/delay")))
        } else {
            None
        };
        if let Some((rule, pointer)) = broken {
            return Err(refused(ModelTraceRefusal::ClosureStutter { pointer, rule }));
        }
    }
    Ok(())
}

/// A subject whose alphabet has no `closure-stutter` step refuses a listed
/// one at its `/transition/type` (FSpec FR-364 "Closure stutter").
pub(super) fn refuse_closure_alphabet<T: SubjectTransition>(
    payload: &TemporalCounterexample<T>,
) -> Result<(), ReplayRefusal> {
    check_closure_stutters(payload, false)
}

/// The original replay request and its available domain packages.
pub struct ReplayRequestInput<'packages> {
    /// The original transport request, consumed by this replay entry.
    pub wire: ReplayRequestWire,
    /// The domain packages supplied to the original invocation.
    pub packages: &'packages ModelPackageInput,
}

/// The original resource handle, effective limits and execution context for replay.
pub struct ReplayControls<'ctx, 'b> {
    /// The same optional native reference budget supplied by the caller.
    pub reference_budget: Option<ReferenceBudget>,
    /// The caller's effective replay bounds.
    pub replay_limits: ReplayLimits,
    /// The route's execution context: value bounds, cancellation and storage.
    pub ctx: &'ctx mut EvalContext<'b>,
}

/// The subject and witness envelope that identify one model trace replay.
pub struct ModelTraceEvidence<'a, P: FamilyPayload> {
    /// The model state and universe being replayed.
    pub subject: &'a ModelTraceSubject,
    /// The admitted witness being checked against that subject.
    pub envelope: &'a WitnessEnvelope<P>,
}

/// The selected model subject and witness for a typed model-subject replay.
pub struct ModelSubjectReplayEvidence<'a, P: FamilyPayload> {
    /// The typed model-root selector for this replay.
    pub target: ModelSubjectTarget,
    /// The subject state and universe being replayed.
    pub subject: &'a ModelTraceSubject,
    /// The admitted witness checked against the selected subject.
    pub envelope: &'a WitnessEnvelope<P>,
}

/// The disagreement of a replay that reads `replayed` where a model
/// counterexample refutes its item: the proved verdict is `violation`.
pub(super) fn disagreement(replayed: Category) -> DisagreementCause {
    DisagreementCause::Verdicts {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(replayed),
    }
}

/// The disagreement of a replay that completed no value.
pub(super) fn no_value_cause() -> DisagreementCause {
    DisagreementCause::NoValue {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Incomplete),
    }
}

fn disagrees(replayed: Category) -> ModelTraceObservation {
    ModelTraceObservation::Inconclusive(disagreement(replayed))
}

fn no_value() -> ModelTraceObservation {
    ModelTraceObservation::Inconclusive(no_value_cause())
}

#[implements("FR-110-AC-16", "FR-531-AC-59", "FR-531-AC-60")]
#[doc(hidden)]
pub fn admit_handoff_package(
    supply: HandoffSupply<'_>,
    bytes: &[u8],
    documents: &fsl_semantics::model::intake::ModelPackageInput,
    limits: fsl_package_base::V2ReadLimits,
    bounds: &filament_exact::Bounds,
    join: &filament_exact::StorageBudget,
) -> Result<
    (
        filament_contract_model::CheckedPackageV2,
        Vec<fsl_package_read::dependency_artifact::DependencyArtifact>,
    ),
    ReplayRefusal,
> {
    let definition_catalog = supply.definition_catalog;
    // One storage owner per setting: the strict reads of the handoff run on
    // `i2.read_storage_bytes`, its witness joins on the caller's `join`.
    let (_, read_storage) = limits.read_resources(bounds.cancel());
    admit_handoff_package_with_reader(
        supply,
        bytes,
        documents,
        limits,
        bounds,
        join,
        move |bytes, evidence, limits| {
            fsl_package_read::internal::package_admission::admit_checked_package_with_catalog(
                bytes,
                evidence,
                definition_catalog,
                limits,
                bounds,
                &read_storage,
            )
        },
    )
}

#[implements("FR-531-AC-59", "FR-531-AC-60")]
fn admit_handoff_package_with_reader(
    supply: HandoffSupply<'_>,
    bytes: &[u8],
    documents: &fsl_semantics::model::intake::ModelPackageInput,
    limits: fsl_package_base::V2ReadLimits,
    bounds: &filament_exact::Bounds,
    join: &filament_exact::StorageBudget,
    mut read: impl FnMut(
        &[u8],
        &filament_contract_model::CheckedPackageEvidence,
        fsl_package_base::V2ReadLimits,
    ) -> Result<
        filament_contract_model::CheckedPackageV2,
        fsl_package_read::internal::package_admission::PackageAdmissionRefusal,
    >,
) -> Result<
    (
        filament_contract_model::CheckedPackageV2,
        Vec<fsl_package_read::dependency_artifact::DependencyArtifact>,
    ),
    ReplayRefusal,
> {
    let malformed =
        || ReplayRefusal::PackageRead(crate::execute::refusal::PackageReadRefusal::Malformed);
    let admission_refusal =
        |refusal: fsl_package_read::internal::package_admission::PackageAdmissionRefusal| {
            place_storage_stop(
                admission_replay_refusal(refusal),
                Setting::I2ReadStorageBytes,
            )
        };
    let mut evidence = fsl_package_read::internal::package_admission::checked_package_evidence(
        documents,
        &std::collections::BTreeMap::new(),
    )
    .map_err(admission_refusal)?;
    let mut dependencies = Vec::with_capacity(supply.dependencies.len());
    let mut seen = std::collections::BTreeSet::new();
    for artifact in supply.dependencies {
        bounds.poll().map_err(ReplayRefusal::ValueMaterialization)?;
        if !seen.insert(artifact.identity.as_str()) {
            return Err(malformed());
        }
        let package = read(&artifact.bytes, &evidence, limits).map_err(admission_refusal)?;
        if package.name() != artifact.identity {
            return Err(malformed());
        }
        let identities = fsl_package_read::bare::ReadIdentityRows::read(
            &artifact.identity_bytes,
            &package,
            bounds,
            join,
        )
        .map_err(|refusal| match refusal {
            fsl_package_read::bare::IdentityFileRefusal::Stopped(stop) => {
                handoff_identities_refusal(fsl_package_read::bare::IdentityFileRefusal::Stopped(
                    stop,
                ))
            }
            fsl_package_read::bare::IdentityFileRefusal::Native(error) if error.stop.is_some() => {
                handoff_identities_refusal(fsl_package_read::bare::IdentityFileRefusal::Native(
                    error,
                ))
            }
            fsl_package_read::bare::IdentityFileRefusal::Rows(error) if error.stop().is_some() => {
                handoff_identities_refusal(fsl_package_read::bare::IdentityFileRefusal::Rows(error))
            }
            _ => malformed(),
        })
        .map_err(join_owner_refusal)?;
        let equality = fsl_package_read::equality_file::ReadEqualityRows::read(
            &artifact.equality_bytes,
            &package,
            bounds,
            join,
        )
        .map_err(|refusal| match refusal {
            fsl_package_read::equality_file::EqualityFileRefusal::Stopped(stop) => {
                ReplayRefusal::ValueMaterialization(stop)
            }
            _ => malformed(),
        })
        .map_err(join_owner_refusal)?;
        let package = std::sync::Arc::new(package);
        evidence
            .insert_dependency_package(artifact.identity.as_str(), std::sync::Arc::clone(&package))
            .map_err(|_| malformed())?;
        dependencies.push(
            fsl_package_read::dependency_artifact::DependencyArtifact::from_transport(
                artifact.identity.clone(),
                package,
                std::sync::Arc::clone(&artifact.bytes),
                (std::sync::Arc::clone(&artifact.identity_bytes), identities),
                (std::sync::Arc::clone(&artifact.equality_bytes), equality),
            ),
        );
    }
    let package = read(bytes, &evidence, limits).map_err(admission_refusal)?;
    // An artifact named as the root is refused whether or not a lock
    // selects it: its definitions would stand under the root's node keys.
    if dependencies
        .iter()
        .any(|artifact| artifact.package.name() == package.name())
    {
        return Err(malformed());
    }
    Ok((package, dependencies))
}

/// `refusal` with a storage stop placed on the owner bounded by `setting`: the
/// limit it reached, which names the setting, its bound and the attempted
/// count. Any other refusal is unchanged.
#[implements("FR-255-AC-58")]
pub(crate) fn place_storage_stop(refusal: ReplayRefusal, setting: Setting) -> ReplayRefusal {
    let ReplayRefusal::ValueMaterialization(stop) = &refusal else {
        return refusal;
    };
    match LimitExceeded::of_storage_stop(setting, stop) {
        Some(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(crate::spine::CompileRefusal::Limit(limit)),
            pointer: None,
        },
        None => refusal,
    }
}

/// The refusal of a handoff read or join charged to the replay's
/// `i2.native_join_storage` owner.
pub fn join_owner_refusal(refusal: ReplayRefusal) -> ReplayRefusal {
    place_storage_stop(refusal, Setting::I2NativeJoinStorage)
}

#[implements("FR-110-AC-16", "FR-531-AC-63")]
fn admission_replay_refusal(
    refusal: fsl_package_read::internal::package_admission::PackageAdmissionRefusal,
) -> ReplayRefusal {
    match refusal.reader_failure.as_deref() {
        Some(fsl_package_read::internal::package_admission::PackageAdmissionReaderFailure::Stopped(stop)) => {
            // The kernel stop is carried unchanged; the caller places it.
            return ReplayRefusal::ValueMaterialization(stop.clone());
        }
        Some(fsl_package_read::internal::package_admission::PackageAdmissionReaderFailure::CatalogUnavailable(error)) => {
            return ReplayRefusal::CatalogUnavailable(error.clone());
        }
        Some(
            fsl_package_read::internal::package_admission::PackageAdmissionReaderFailure::Incomplete(_),
        )
        | None => {}
    }
    match refusal.limit {
        Some(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(crate::spine::CompileRefusal::Limit(*limit)),
            pointer: refusal.pointer,
        },
        None => ReplayRefusal::CatalogPackage(refusal),
    }
}

/// FR-531 "Dependency artifact names": a join's refusal of an artifact name is
/// the refusal handoff admission gives that name. A native join refusal goes
/// through [`native_join_refusal`].
#[implements("FR-531-AC-61")]
pub(crate) fn handoff_join_refusal(
    refusal: fsl_package_base::DependencyJoinRefusal,
) -> ReplayRefusal {
    match refusal {
        fsl_package_base::DependencyJoinRefusal::Name { .. } => {
            ReplayRefusal::PackageRead(crate::execute::refusal::PackageReadRefusal::Malformed)
        }
        fsl_package_base::DependencyJoinRefusal::Native(failure) => {
            native_join_refusal(failure, "handoff-supply-joins")
        }
    }
}

/// Preserve a stop from identity-row admission or report its original
/// handoff input invariant.
pub(crate) fn handoff_identities_refusal(
    refusal: fsl_package_read::bare::IdentityFileRefusal,
) -> ReplayRefusal {
    match refusal {
        fsl_package_read::bare::IdentityFileRefusal::Stopped(stop) => {
            ReplayRefusal::ValueMaterialization(stop)
        }
        fsl_package_read::bare::IdentityFileRefusal::Native(error) => native_join_refusal(
            fsl_package_base::NativeJoinFailure::from(error),
            "handoff-identities-admit",
        ),
        fsl_package_read::bare::IdentityFileRefusal::Rows(error) => native_join_refusal(
            fsl_package_base::NativeJoinFailure::Rows(error),
            "handoff-identities-admit",
        ),
        _ => fault("handoff-identities-admit"),
    }
}

pub(super) fn handoff_equality_refusal(
    refusal: fsl_package_read::equality_file::EqualityFileRefusal,
    fault: impl FnOnce(&'static str) -> ReplayRefusal,
) -> ReplayRefusal {
    match refusal {
        fsl_package_read::equality_file::EqualityFileRefusal::Stopped(stop) => {
            ReplayRefusal::ValueMaterialization(stop)
        }
        _ => fault("handoff-equality-admit"),
    }
}

/// Preserve the original stop or admission refusal of a handoff join.
fn native_join_refusal(
    failure: fsl_package_base::NativeJoinFailure,
    invariant: &'static str,
) -> ReplayRefusal {
    if let Some(stop) = failure.stop() {
        return ReplayRefusal::ValueMaterialization(stop.clone());
    }
    match failure.limit() {
        Some(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(crate::spine::CompileRefusal::Limit(limit.clone())),
            pointer: None,
        },
        None => fault(invariant),
    }
}

/// Reconstruct with the current route bounds and the invocation's storage owner.
#[implements("FR-1051-AC-43", "FR-531-AC-69")]
pub(crate) fn package_model_input<'p>(
    bare: &'p fsl_package_read::bare::BarePackage<'p>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    ctx: &EvalContext<'_>,
    reference_budget: Option<&fsl_eval::simulation::model::ReferenceBudget>,
) -> Result<fsl_eval::simulation::model::PackageModelInput<'p>, ReplayRefusal> {
    use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
    use fsl_package_read::BareSelectionFailure;

    let storage = reference_budget.map_or_else(|| ctx.builder(), |(shared, _)| shared.storage());
    PackageModelInput::of_bounded(bare, packages, normalization, ctx.bounds(), storage).map_err(
        |failure| match failure.into_stop() {
            Ok(stop) => ReplayRefusal::Stopped(Box::new(stop)),
            Err(failure) => match failure {
                PendingPackageForm::ImportedUse(failure) => ReplayRefusal::ConsumingUse { failure },
                PendingPackageForm::Model(original) => ReplayRefusal::Admission(original),
                PendingPackageForm::Operations(original) => match &original.errors()[0].cause {
                    fsl_semantics::check::AssemblyCause::TypeLimit(limit) => {
                        // Native type admission reports cancellation as a type limit;
                        // only an observed poll of this original handle distinguishes it.
                        match ctx.bounds().cancel().tripped() {
                            Some(cause) => cancelled(ctx, cause),
                            None => ReplayRefusal::Recompile {
                                refusal: Box::new(crate::spine::CompileRefusal::Limit(
                                    limit.clone(),
                                )),
                                pointer: None,
                            },
                        }
                    }
                    fsl_semantics::check::AssemblyCause::Stopped(stop) => {
                        stop_refusal(ctx, stop.clone())
                    }
                    _ => fault("package-route-input"),
                },
                PendingPackageForm::World(failure) | PendingPackageForm::Reward(failure) => {
                    let BareSelectionFailure::NativeJoin(original) = *failure else {
                        return fault("package-route-input");
                    };
                    match original.limit() {
                        Some(limit) => ReplayRefusal::Recompile {
                            refusal: Box::new(crate::spine::CompileRefusal::Limit(limit.clone())),
                            pointer: None,
                        },
                        None => fault("package-route-input"),
                    }
                }
                PendingPackageForm::Preparation(failure) => match *failure {
                    fsl_package_read::input_preparation::InputPreparationFailure::Stop(stop) => {
                        stop_refusal(ctx, stop)
                    }
                    _ => fault("package-route-input"),
                },
                _ => fault("package-route-input"),
            },
        },
    )
}

#[cfg(test)]
mod host_allocation_admission_tests {
    use crate::execute::refusal::ReplayRefusal;
    use crate::model_check::replay::{
        admission_replay_refusal, admit_handoff_package_with_reader, HandoffSupply,
    };
    use filament_contract_model::{
        CatalogReadError, CheckedPackageIncomplete, CheckedPackageLimit,
    };
    use fsl_foundation::diagnostic::Code;
    use ix_trace_rs::trace;

    /// FR-110-AC-16: model-check package admission preserves an injected
    /// bounded stop as a non-verdict reader outcome.
    #[trace("FR-110-AC-16")]
    #[test]
    fn model_check_admission_does_not_turn_reader_stop_into_package_refusal() {
        let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
        let supply = HandoffSupply {
            dependencies: &[],
            identities: &[],
            equality: None,
            definition_catalog: &definition_catalog,
        };
        let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
        let refusal = admit_handoff_package_with_reader(
            supply,
            b"injected bytes",
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            fsl_package_base::V2ReadLimits::bounded(100),
            fixture.bounds(),
            fixture.storage(),
            move |_bytes, _evidence, _limits| {
                Err(fsl_package_read::internal::package_admission::PackageAdmissionRefusal {
                    limit: None,
                    code: Code::RuntimeInvariant,
                    cause: None,
                    pointer: None,
                    identity: None,
                    reader_failure: Some(Box::new(
                        fsl_package_read::internal::package_admission::PackageAdmissionReaderFailure::Stopped(
                            filament_exact::Stop::Cancelled {
                                cause: filament_exact::CancelCause::Requested,
                            },
                        ),
                    )),
                })
            },
        )
        .expect_err("the injected bounded stop must stop admission");

        assert!(matches!(
            &refusal,
            ReplayRefusal::ValueMaterialization(filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested
            })
        ));
        assert_eq!(refusal.code(), Code::Cancelled);
        assert_eq!(refusal.cause(), Some("cancelled"));
        assert_eq!(refusal.pointer(), None);
    }

    /// The replay adapter keeps catalog skew distinct from reader limits and
    /// carries caller stops through without turning them into package claims.
    #[trace("FR-110-AC-16")]
    #[test]
    fn replay_preserves_all_typed_reader_failure_classes() {
        use fsl_package_read::internal::package_admission::PackageAdmissionReaderFailure as Failure;
        use fsl_package_read::internal::package_admission::PackageAdmissionRefusal;

        let limit = || {
            Some(Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::I2InputBytes,
                0,
                1,
            )))
        };
        let make = |reader_failure, code, cause, limit| PackageAdmissionRefusal {
            limit,
            code,
            cause,
            pointer: None,
            identity: None,
            reader_failure: Some(Box::new(reader_failure)),
        };
        let cases = [
            (
                "catalog unavailable",
                make(
                    Failure::CatalogUnavailable(CatalogReadError::new(
                        "operations[0].kind",
                        "injected catalog failure",
                    )),
                    Code::RuntimeInvariant,
                    None,
                    None,
                ),
                0,
            ),
            (
                "reader incomplete",
                make(
                    Failure::Incomplete(CheckedPackageIncomplete {
                        limit_kind: CheckedPackageLimit::Bytes,
                        limit: 1,
                        consumed: 1,
                        path: None,
                    }),
                    Code::ResourceExhausted,
                    None,
                    limit(),
                ),
                1,
            ),
            (
                "bounded stop",
                make(
                    Failure::Stopped(filament_exact::Stop::Cancelled {
                        cause: filament_exact::CancelCause::Requested,
                    }),
                    Code::RuntimeInvariant,
                    None,
                    None,
                ),
                2,
            ),
        ];

        for (kind, refusal, expected) in cases {
            let mapped = admission_replay_refusal(refusal);
            match expected {
                0 => {
                    assert!(
                        matches!(mapped, ReplayRefusal::CatalogUnavailable(_)),
                        "{kind}"
                    );
                    assert_eq!(mapped.code(), Code::RuntimeInvariant, "{kind}");
                    assert_eq!(
                        mapped.cause(),
                        Some("operation-catalog-unavailable"),
                        "{kind}"
                    );
                }
                1 => assert!(matches!(mapped, ReplayRefusal::Recompile { .. }), "{kind}"),
                _ => assert!(
                    matches!(mapped, ReplayRefusal::ValueMaterialization(_)),
                    "{kind}"
                ),
            }
        }
    }
}

/// FR-850, FR-940: `replay_model_trace` over the package route. The replay
/// reads the request's package bytes and the handoff `supply`, never a source
/// provision: the strict reader admits the bytes against the request's domain
/// packages, the supply is attached to the `BarePackage`, the model system is
/// built from its model-check input and the envelope's clause is its package
/// form, read by its `clause_node` (FR-128). An untimed authored clause and a
/// package-level freedom item over a model subject are replayed, and so is an
/// `invariant` state clause from its package row (FR-951). Authored timed
/// clauses use the same timed replay as the source route.
///
/// # Errors
///
/// [`ReplayRefusal`] as `replay_model_trace` refuses, and a fault when the
/// bytes or supply the analysis admitted do not admit again.
#[implements(
    "FR-1051-AC-4",
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13"
)]
#[implements("FR-128-AC-20")]
#[implements("FR-1051-AC-20")]
pub fn replay_model_trace_from_package<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    request_input: ReplayRequestInput<'_>,
    supply: HandoffSupply<'_>,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    controls: ReplayControls<'_, '_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    replay_model_trace_from_package_with_target(
        ReplayRequestInput { wire, packages },
        None,
        supply,
        subject,
        envelope,
        ReplayControls {
            reference_budget,
            replay_limits,
            ctx,
        },
    )
}

/// Replay an admitted model-derived item through its original typed selector.
#[implements("FR-071-AC-34", "FR-128-AC-19")]
pub fn replay_model_subject_from_package<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    request_input: ReplayRequestInput<'_>,
    target: ModelSubjectTarget,
    supply: HandoffSupply<'_>,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    controls: ReplayControls<'_, '_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    poll_cancel(ctx)?;
    validate_model_subject_target(&target, envelope, ctx)?;
    replay_model_trace_from_package_with_target(
        ReplayRequestInput { wire, packages },
        Some(target),
        supply,
        subject,
        envelope,
        ReplayControls {
            reference_budget,
            replay_limits,
            ctx,
        },
    )
}

#[implements("FR-940-AC-6", "FR-850-AC-2")]
#[implements("FR-1051-AC-43")]
#[implements("FR-1039-AC-20")]
fn replay_model_trace_from_package_with_target<
    P: FamilyPayload + Borrow<TemporalCounterexample>,
>(
    request_input: ReplayRequestInput<'_>,
    model_subject_target: Option<ModelSubjectTarget>,
    supply: HandoffSupply<'_>,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    controls: ReplayControls<'_, '_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    poll_cancel(ctx)?;
    let result = (|| {
        let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("FR-850", cause));
        let request = match model_subject_target {
            Some(target) => {
                crate::request::decoder::decode_model_subject(wire, target, replay_limits, true)?
            }
            None => crate::request::decoder::decode_package_route(wire, replay_limits)?,
        };
        let limits = request_limits(
            request.stage_limits(),
            *ctx.bounds().limits(),
            replay_limits,
        )?;
        request.check_external_package_bytes(
            supply
                .dependencies
                .iter()
                .map(|artifact| artifact.bytes.len()),
        )?;
        // The request's own `i2.*` stage limits bound this read (FR-255).
        let read_limits = limits.spine.imports;
        // One join allowance for the root and every dependency.
        let join = read_limits.native_join_owner();
        let (admitted, dependencies) = admit_handoff_package(
            supply,
            request.package().bytes(),
            packages,
            read_limits,
            ctx.bounds(),
            &join,
        )?;
        let identities = fsl_package_read::bare::ReadIdentityRows::read(
            supply.identities,
            &admitted,
            ctx.bounds(),
            &join,
        )
        .map_err(handoff_identities_refusal)
        .map_err(join_owner_refusal)?;
        let equality = supply
            .equality
            .map(|bytes| {
                fsl_package_read::equality_file::ReadEqualityRows::read(
                    bytes,
                    &admitted,
                    ctx.bounds(),
                    &join,
                )
            })
            .transpose()
            .map_err(|refusal| join_owner_refusal(handoff_equality_refusal(refusal, fault)))?;
        let bare = fsl_package_read::bare::BarePackage::new(&admitted)
            .with_dependency_artifacts(&dependencies, ctx.bounds(), &join)
            .and_then(|package| {
                package
                    .with_supply(
                        fsl_package_read::bare::BareSupply {
                            identities: &identities,
                            equality: equality.as_ref(),
                        },
                        ctx.bounds(),
                        &join,
                    )
                    .map_err(fsl_package_base::DependencyJoinRefusal::from)
            })
            .map_err(handoff_join_refusal)
            .map_err(join_owner_refusal)?;
        if let Some(target) = request.model_subject_target() {
            let selections = fsl_package_read::analysis_view::AnalysisView::model_selections(&bare);
            let mut selected = false;
            for selection in &selections {
                if model_root(selection, ctx)? == *target.model_root() {
                    selected = true;
                    break;
                }
            }
            if !selected {
                return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                    clause_node: target.model_root().clone(),
                }));
            }
            let read = fsl_eval::simulation::model::selected_model_identities(
                &selections,
                &subject.universes,
            );
            validate_model_subject_selection(target, &read)?;
        }
        refuse_model_alphabet_for_a_task_item(names_package_task_product_item(
            &bare,
            envelope.occurrence_key(),
            ctx,
        )?)?;
        // A timed model-class clause is read only under the original ledger that
        // admitted the package: the caller's own ledger when it supplies one,
        // else the one this replay admitted the package under.
        let mut input = package_model_input(
            &bare,
            packages,
            limits.spine.model,
            ctx,
            reference_budget.as_ref(),
        )?;
        input = match reference_budget {
            Some((budget, identity)) => input.with_reference_budget(budget, identity),
            None => input.with_reference_budget(
                std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                    ctx.bounds(),
                    ctx.builder(),
                )),
                limits.spine.assembly.identity,
            ),
        };
        let payload: &TemporalCounterexample = envelope.family_payload().borrow();
        let (for_deadlock, for_race) = derived_items(payload);
        let for_time_lock = matches!(payload.kind, CounterexampleKind::TimeLock);
        let invariant_row = input
            .state_clauses()
            .iter()
            .find(|entry| entry.invariant && entry.identity == *envelope.clause_node());
        if subject.timed.is_some()
            && (invariant_row.is_some()
                || for_deadlock
                || for_race
                || (for_time_lock && request.model_subject_target().is_none()))
        {
            return Err(fault("package-route-replays-no-timed-reading-yet"));
        }
        let documents = request.byte_provision().snapshots();
        let admission = ModelSimulationRequest {
            input: input.input(),
            packages,
            snapshots: &documents,
            initial: subject.initial.clone(),
            universes: subject.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: limits.spine.model,
                observation: limits.observation,
                expansion: subject.expansion,
                emit: limits.spine.package.emit(),
            },
        };
        if let Some(entry) = invariant_row {
            let system = ModelSystem::new(admission, ctx)
                .map_err(ReplayRefusal::Admission)?
                .with_identity_limits(limits.spine.assembly.identity);
            poll_cancel(ctx)?;
            // FR-128, FR-951: an `invariant` state clause is read from the
            // package's own clause row by its `claim_names` occurrence.
            let expected = OccurrenceKey::new(entry.identity.clone(), entry.claim.clone());
            if expected != *envelope.occurrence_key() {
                return Err(refused(ModelTraceRefusal::ItemIdentity {
                    clause_node: envelope.clause_node().clone(),
                    occurrence_key: Box::new(envelope.occurrence_key().clone()),
                    expected_node: entry.identity.clone(),
                    expected_key: Box::new(expected),
                }));
            }
            let settlement = invariant(&system, payload, &entry.name, ctx)?;
            return Ok(ModelTraceReplayResult {
                settlement,
                hints: Vec::new(),
                terminals: input.input().terminal_keys(),
            });
        }
        let system = if for_deadlock {
            ModelSystem::new_over_read_identities(admission, ctx)
        } else {
            ModelSystem::new(admission, ctx)
        }
        .map_err(ReplayRefusal::Admission)?
        .with_identity_limits(limits.spine.assembly.identity);
        poll_cancel(ctx)?;
        if for_deadlock || for_race || for_time_lock {
            // A package-level freedom item over a model subject is anchored at
            // the `model_root` node of a model selection the package records, with
            // the `generated` occurrence 0, as [`resolve_item`] anchors it.
            let anchored = fsl_package_read::analysis_view::AnalysisView::model_selections(&bare)
                .iter()
                .map(|selection| model_root(selection, ctx))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .any(|root| root == *envelope.clause_node());
            if !anchored {
                return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                    clause_node: envelope.clause_node().clone(),
                }));
            }
            let expected = OccurrenceKey::new(
                envelope.clause_node().clone(),
                occurrence_origin("generated", 0, ctx)?,
            );
            if expected != *envelope.occurrence_key() {
                return Err(refused(ModelTraceRefusal::ItemIdentity {
                    clause_node: envelope.clause_node().clone(),
                    occurrence_key: Box::new(envelope.occurrence_key().clone()),
                    expected_node: envelope.clause_node().clone(),
                    expected_key: Box::new(expected),
                }));
            }
            let (settlement, hints) = match &subject.timed {
                Some(reading) if for_time_lock => timed::settle_package_time_lock(
                    &system,
                    envelope.clause_node().package(),
                    reading,
                    payload,
                    ctx,
                )?,
                _ => settle(&system, payload, None, false, ctx)?,
            };
            return Ok(ModelTraceReplayResult {
                settlement,
                hints,
                terminals: input.input().terminal_keys(),
            });
        }
        let position_limit = filament_semantic_value::checking::CheckingLimits::default().nodes();
        let timed = subject.timed.is_some()
            || match bare.temporal_clause_profile(
                envelope.clause_node(),
                ctx.bounds(),
                ctx.builder(),
            ) {
                Ok(profile) => profile == filament_checked::model::temporal::TemporalProfile::Timed,
                Err(fsl_package_read::BareClauseRefusal::Stopped(stop)) => {
                    return Err(stop_refusal(ctx, stop));
                }
                Err(_) => false,
            };
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let clause = if timed {
            input.temporal_clause_with_source(
                envelope.occurrence_key(),
                position_limit,
                bounds,
                storage,
            )
        } else {
            input.temporal_run_clause_with_source(
                envelope.occurrence_key(),
                position_limit,
                bounds,
                storage,
            )
        };
        let (native_clause, _facts) = clause
            .map_err(|refusal| pending_clause_refusal(refusal, envelope.clause_node(), ctx))?;
        let occurrence = identity::admitted_clause_occurrence(&bare, &native_clause, &*ctx)
            .map_err(|refusal| match refusal {
                fsl_replay_base::model_check::identity::ClauseRootRefusal::Stopped(stop) => {
                    stop_refusal(ctx, stop)
                }
                _ => fault("package-clause-identity"),
            })?;
        let expected =
            OccurrenceKey::new(envelope.clause_node().clone(), occurrence.origin().clone());
        if expected != *envelope.occurrence_key() {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: envelope.clause_node().clone(),
                occurrence_key: Box::new(envelope.occurrence_key().clone()),
                expected_node: envelope.clause_node().clone(),
                expected_key: Box::new(expected),
            }));
        }
        admit_replay_fairness(&payload.fairness, native_clause.fairness())?;
        let letters = own_clause_letters(&system, &native_clause, envelope.occurrence_key(), ctx)?;
        let formula = Some(FormulaReplay {
            clause: &native_clause,
            letters: &letters,
        });
        let original = match &subject.timed {
            Some(reading) => timed::settle(
                &timed::timed_subject(&system, &reading.model, reading.max_clocks, ctx)?,
                payload,
                formula,
                &reading.exploration,
                ctx,
            ),
            None => settle(&system, payload, formula, subject.stutter_closure, ctx),
        }
        .map(|(settlement, hints)| ModelTraceReplayResult {
            settlement,
            hints,
            terminals: input.input().terminal_keys(),
        });
        finish_own_letters(Some(&letters), original)
    })();
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceObservation::Stopped { .. }) {
                poll_cancel(ctx)?;
            }
            Ok(result)
        }
        Err(error) => Err(original_cancellation(ctx, error)),
    }
}

/// Inputs retained from the same decoded trace request.
pub struct TraceInput<'a, 'b, P: FamilyPayload> {
    compilation: (ReplayRequest, crate::limits::CallerLimits),
    packages: &'a ModelPackageInput,
    subject: &'a ModelTraceSubject,
    envelope: &'a WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    typed_target: bool,
    ctx: &'a mut EvalContext<'b>,
}

impl<P: FamilyPayload> AsRef<(ReplayRequest, crate::limits::CallerLimits)>
    for TraceInput<'_, '_, P>
{
    fn as_ref(&self) -> &(ReplayRequest, crate::limits::CallerLimits) {
        &self.compilation
    }
}

/// Validate the target before recompiling the source request.
#[implements("FR-071-AC-34", "FR-128-AC-19", "FR-128-AC-20")]
pub fn preflight_model_trace<'a, 'b, P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &'a ModelPackageInput,
    model_target: Option<ModelSubjectTarget>,
    evidence: ModelTraceEvidence<'a, P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    ctx: &'a mut EvalContext<'b>,
) -> Result<TraceInput<'a, 'b, P>, ReplayRefusal> {
    poll_cancel(ctx)?;
    if let Some(target) = &model_target {
        validate_model_subject_target(target, evidence.envelope, ctx)?;
    }
    let typed_target = model_target.is_some();
    let request = decode_trace_request(wire, model_target, replay_limits)
        .map_err(|error| original_cancellation(ctx, error))?;
    let limits = request_limits(
        request.stage_limits(),
        *ctx.bounds().limits(),
        replay_limits,
    )?;
    Ok(TraceInput {
        compilation: (request, limits),
        packages,
        subject: evidence.subject,
        envelope: evidence.envelope,
        reference_budget,
        typed_target,
        ctx,
    })
}

/// Check the model trace against the selected checked package.
///
/// An untyped witness cannot be promoted to a typed model root after admission.
///
/// ```compile_fail,E0616
/// # use ix_trace_rs::trace;
/// use fsl_replay_certificate_check::model_check::replay::{TraceInput, check_model_trace};
/// use fsl_package_base::CheckedPackage;
/// use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
/// #[trace("FR-071-AC-34")]
/// fn force_typed_target<'a>(
///     mut input: TraceInput<'a, '_, TemporalCounterexample>,
///     package: &fsl_replay_certificate_check::execute::recompile::Recompiled,
/// ) {
///     input.typed_target = true;
///     let _ = check_model_trace(input, package);
/// }
/// ```
#[implements(
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13",
    "FR-128-AC-20"
)]
#[implements("FR-1051-AC-4", "FR-1051-AC-20")]
#[implements("FR-1051-AC-43")]
pub fn check_model_trace<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    input: TraceInput<'_, '_, P>,
    compiled: &crate::execute::recompile::Recompiled,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let package = compiled.package_for(&input.compilation.0)?;
    let TraceInput {
        subject,
        envelope,
        reference_budget,
        typed_target,
        ctx,
        compilation,
        packages,
        ..
    } = input;
    let payload: &TemporalCounterexample = envelope.family_payload().borrow();
    let result = replay_on(
        &compilation,
        package,
        packages,
        reference_budget,
        typed_target.then_some(subject),
        ctx,
        |package, simulation, ctx| {
            refuse_model_alphabet_for_a_task_item(names_task_product_item(
                package.0,
                envelope.occurrence_key(),
                ctx,
            )?)?;
            if let Some(clause) = resolve_invariant(envelope, package.0)? {
                let system = ModelSystem::new(simulation(subject), ctx)
                    .map_err(ReplayRefusal::Admission)?
                    .with_identity_limits(compilation.1.spine.assembly.identity);
                poll_cancel(ctx)?;
                let settlement = invariant(&system, payload, clause.name(), ctx);
                return settlement.map(|settlement| ModelTraceReplayResult {
                    settlement,
                    hints: Vec::new(),
                    terminals: package.0.checked().terminal_keys(),
                });
            }
            let clause = resolve_item(
                envelope.clause_node(),
                envelope.occurrence_key(),
                payload,
                package.0,
                DerivedAnchors::Model,
                |clause| admit_replay_fairness(&payload.fairness, clause.fairness()),
                ctx,
            )?;
            let system = if resolved_deadlock(payload, clause.is_none()) {
                ModelSystem::new_over_read_identities(simulation(subject), ctx)
            } else {
                ModelSystem::new(simulation(subject), ctx)
            }
            .map_err(ReplayRefusal::Admission)?
            .with_identity_limits(compilation.1.spine.assembly.identity);
            poll_cancel(ctx)?;
            let evaluator_clause = clause;
            let letters = clause
                .map(|clause| own_clause_letters(&system, clause, envelope.occurrence_key(), ctx))
                .transpose()?;
            let formula = evaluator_clause
                .as_ref()
                .zip(letters.as_ref())
                .map(|(clause, letters)| FormulaReplay { clause, letters });
            let original = match &subject.timed {
                Some(reading) => {
                    let timed =
                        if typed_target && matches!(payload.kind, CounterexampleKind::TimeLock) {
                            timed::timed_subject_in_package(
                                &system,
                                &reading.model,
                                envelope.clause_node().package(),
                                reading.max_clocks,
                                ctx,
                            )?
                        } else {
                            timed::timed_subject(&system, &reading.model, reading.max_clocks, ctx)?
                        };
                    timed::settle(&timed, payload, formula, &reading.exploration, ctx)
                }
                None => settle(&system, payload, formula, subject.stutter_closure, ctx),
            }
            .map(|(settlement, hints)| ModelTraceReplayResult {
                settlement,
                hints,
                terminals: package.0.checked().terminal_keys(),
            });
            finish_own_letters(letters.as_ref(), original)
        },
    );
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceObservation::Stopped { .. }) {
                poll_cancel(ctx)?;
            }
            Ok(result)
        }
        Err(error) => Err(original_cancellation(ctx, error)),
    }
}

/// Preserve the trace's original cancellation if compilation stopped.
#[implements("FR-128-AC-20")]
pub fn trace_refusal<P: FamilyPayload>(
    input: &TraceInput<'_, '_, P>,
    error: ReplayRefusal,
) -> ReplayRefusal {
    original_cancellation(input.ctx, error)
}

#[implements("FR-128-AC-20")]
fn original_cancellation(ctx: &EvalContext<'_>, error: ReplayRefusal) -> ReplayRefusal {
    if error.code() == Code::Cancelled {
        if let Some(cause) = ctx.bounds().cancel().tripped() {
            return cancelled(ctx, cause);
        }
    }
    error
}

/// The stop record of a cancel or deadline the route's handle observed.
pub(crate) fn cancelled(ctx: &EvalContext<'_>, cause: CancelCause) -> ReplayRefusal {
    match ctx.portable_stop(Stop::Cancelled { cause }, None) {
        Ok(record) => ReplayRefusal::Stopped(record),
        Err(_) => fault("a-cancel-is-a-stop"),
    }
}

#[cfg(test)]
mod cancellation_precedence_tests {
    use super::{original_cancellation, ReplayRefusal};
    use crate::exec_fixture::Root;
    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1051-AC-43", "FR-128-AC-20")]
    fn a_real_native_reader_denial_precedes_a_later_latched_cancellation() {
        for cause in [
            filament_exact::CancelCause::Requested,
            filament_exact::CancelCause::Deadline,
        ] {
            let native = filament_canonical::read(b"{}", 0)
                .expect_err("the real native reader refuses its zero-byte ceiling");
            let cancel = Cancel::new();
            cancel.cancel(cause);
            cancel.poll();
            let root = Root::with_cancel(&cancel);
            let ctx = root.ctx();
            let original = original_cancellation(&ctx, ReplayRefusal::PackageWireRead(native));
            assert!(matches!(original, ReplayRefusal::PackageWireRead(
                filament_canonical::ReadError::Limit(limit)
            ) if limit.kind == filament_canonical::LimitKind::InputBytes
                && limit.bound == 0 && limit.required == 2));
            assert_eq!(cancel.tripped(), Some(cause));
        }
    }
}

/// Check the root and the occurrence before compilation.
#[implements("FR-071-AC-34")]
fn validate_model_subject_target<P: FamilyPayload>(
    target: &ModelSubjectTarget,
    envelope: &WitnessEnvelope<P>,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let root = target.model_root();
    let occurrence = envelope.occurrence_key();
    let identity = envelope.obligation_identity();
    let expected_key = OccurrenceKey::new(root.clone(), occurrence_origin("generated", 0, ctx)?);
    let expected_model =
        fsl_package_base::obligation_identity::ModelIdentity::new(root.package().to_owned());
    if envelope.clause_node() == root
        && occurrence == &expected_key
        && identity.node() == root
        && identity.model() == Some(&expected_model)
        && identity.ordinal() == 0
        && envelope.model_subject_target() == Some(target)
        && matches!(envelope.replay_target(), ReplayTarget::ModelSubject(actual) if actual == target)
        && matches!(envelope.source(), crate::EnvelopeSource::ModelTrace)
    {
        return Ok(());
    }
    Err(refused(ModelTraceRefusal::ItemIdentity {
        clause_node: envelope.clause_node().clone(),
        occurrence_key: Box::new(occurrence.clone()),
        expected_node: root.clone(),
        expected_key: Box::new(expected_key),
    }))
}

/// Ensure the admitted model simulation reads exactly the model named by
/// the typed target. `selected_model_identities` is the same shared selector
/// used by `ModelSystem::new_over_read_identities`.
#[implements("FR-071-AC-34")]
fn validate_model_subject_selection(
    target: &ModelSubjectTarget,
    selected: &[filament_checked::model::domain_package::DomainPackageRef],
) -> Result<(), ReplayRefusal> {
    if selected.len() == 1 && selected[0].identity == target.model_root().package() {
        return Ok(());
    }
    Err(refused(ModelTraceRefusal::UnknownTemporalClause {
        clause_node: target.model_root().clone(),
    }))
}

#[cfg(test)]
mod model_subject_selection_tests {
    use super::{validate_model_subject_selection, ModelTraceSubject};
    use crate::ModelSubjectTarget;
    use filament_checked::{key::DeclarationKey, model::domain_package::DomainPackageRef};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::simulation::model::{
        selected_model_identities, ExpansionLimits, PopulationUniverse,
    };
    use ix_trace_rs::trace;

    fn universe(identity: &str) -> PopulationUniverse {
        PopulationUniverse {
            population: DeclarationKey {
                package: identity.to_owned(),
                node: format!("ix://{identity}/population"),
            },
            keys: Vec::new(),
        }
    }

    fn subject(universes: Vec<PopulationUniverse>) -> ModelTraceSubject {
        ModelTraceSubject {
            initial: Vec::new(),
            universes,
            expansion: ExpansionLimits { max_candidates: 1 },
            timed: None,
            stutter_closure: false,
        }
    }

    #[trace("FR-071-AC-34")]
    #[test]
    fn model_target_requires_the_effective_selection_to_name_its_model() {
        let root = fsl_replay_base::test_support::fixture_key(
            "model-a",
            vec![filament_exact::PathSegment::Text("model_root".into())],
            0,
        );
        let occurrence = OccurrenceKey::new(
            root,
            fsl_replay_base::test_support::fixture_origin("generated", 0),
        );
        let target = ModelSubjectTarget::from_occurrence(&occurrence).expect("model target");
        let selections = [
            DomainPackageRef {
                identity: "model-a".to_owned(),
            },
            DomainPackageRef {
                identity: "model-b".to_owned(),
            },
        ];

        let both = subject(vec![universe("model-a"), universe("model-b")]);
        let selected = selected_model_identities(&selections, &both.universes);
        assert!(validate_model_subject_selection(&target, &selected).is_err());

        let one = subject(vec![universe("model-a")]);
        let selected = selected_model_identities(&selections, &one.universes);
        assert!(validate_model_subject_selection(&target, &selected).is_ok());
    }
}

/// Replay a counterexample against an already checked source package whose
/// temporal clause contains a pending reference literal, or whose available
/// declaration identity is retained by source analysis under FR-621.
///
/// The current I2 expression vocabulary cannot serialize a pending
/// `ReferenceLiteral` as a `value/literal` string under `Reference<T>`. This
/// source-backed path validates the checked clause identity and fairness
/// directly. FR-621's caller also validates the exact retained declaration
/// before selecting this entry. It independently re-executes the witness against a
/// fresh model system built from that same immutable checked package. Ordinary
/// wire replay continues through `replay_model_trace`.
///
/// # Errors
///
/// [`ReplayRefusal`] when the envelope names another clause, its fairness
/// differs, or witness re-execution refuses.
#[implements("FR-1051-AC-20")]
#[implements("FR-621-AC-31", "FR-128-AC-18")]
#[implements("FR-128-AC-20")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub fn replay_checked_source_model_trace<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    subject: &CheckedSubject<'_>,
    envelope: &WitnessEnvelope<P>,
    stutter_closure: bool,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(ctx)?;
    let result = (|| {
        let SubjectPackage::Source { package, .. } = subject.package else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: envelope.clause_node().clone(),
            }));
        };
        let node = package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| {
                node.identity() == envelope.clause_node()
                    && node.claim() == envelope.occurrence_key().origin()
            })
            .or_else(|| {
                package
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .find(|node| node.identity() == envelope.clause_node())
            })
            .ok_or_else(|| {
                refused(ModelTraceRefusal::UnknownTemporalClause {
                    clause_node: envelope.clause_node().clone(),
                })
            })?;
        let expected_key = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
        if envelope.clause_node() != node.identity() || envelope.occurrence_key() != &expected_key {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: envelope.clause_node().clone(),
                occurrence_key: Box::new(envelope.occurrence_key().clone()),
                expected_node: node.identity().clone(),
                expected_key: Box::new(expected_key),
            }));
        }
        let clause = node.clause();
        let evaluator_clause = clause;
        let payload: &TemporalCounterexample = envelope.family_payload().borrow();
        admit_replay_fairness(&payload.fairness, clause.fairness())?;
        let system = ModelSystem::new(
            crate::certificate::subject::subject_simulation(subject),
            ctx,
        )
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(&subject.proof_bounds, ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?
        .with_identity_limits(identity);
        poll_cancel(ctx)?;
        let letters = own_clause_letters(&system, clause, envelope.occurrence_key(), ctx)?;
        let formula = Some(FormulaReplay {
            clause: evaluator_clause,
            letters: &letters,
        });
        let original =
            settle(&system, payload, formula, stutter_closure, ctx).map(|(settlement, hints)| {
                ModelTraceReplayResult {
                    settlement,
                    hints,
                    terminals: package.checked().terminal_keys(),
                }
            });
        finish_own_letters(Some(&letters), original)
    })();
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceObservation::Stopped { .. }) {
                poll_cancel(ctx)?;
            }
            Ok(result)
        }
        Err(error) => Err(original_cancellation(ctx, error)),
    }
}

/// Replay a timed counterexample from its checked subject and native claim.
/// The checker resolves the claim, builds its timed system and reads its atoms
/// from the retained checked package. The exploration and clock bounds are
/// the original run's bounds.
///
/// # Errors
/// Returns the same identity, fairness, admission and timed-step refusals as
/// the ordinary model replay entry.
#[cfg(feature = "test-support")]
#[doc(hidden)]
#[implements("FR-1051-AC-4", "FR-237-AC-1", "FR-237-AC-2", "FR-237-AC-4")]
#[implements("FR-237-AC-17")]
pub fn replay_timed_counterexample<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    subject: &CheckedSubject<'_>,
    reading: &TimedReplay,
    envelope: &WitnessEnvelope<P>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(ctx)?;
    let result = (|| {
        let SubjectPackage::Source { package, .. } = subject.package else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: envelope.clause_node().clone(),
            }));
        };
        let payload: &TemporalCounterexample = envelope.family_payload().borrow();
        let clause = resolve_item(
            envelope.clause_node(),
            envelope.occurrence_key(),
            payload,
            package,
            DerivedAnchors::Model,
            |clause| {
                if payload.fairness == clause.fairness() {
                    Ok(())
                } else {
                    Err(refused(ModelTraceRefusal::FairnessSet {
                        payload: payload.fairness.clone(),
                        recompiled: clause.fairness().to_vec(),
                    }))
                }
            },
            ctx,
        )?;
        let system = ModelSystem::new(
            crate::certificate::subject::subject_simulation(subject),
            ctx,
        )
        .map_err(ReplayRefusal::Admission)?
        .with_proof_bounds(&subject.proof_bounds, ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?;
        poll_cancel(ctx)?;
        let letters = clause
            .map(|clause| own_clause_letters(&system, clause, envelope.occurrence_key(), ctx))
            .transpose()?;
        let formula = clause
            .as_ref()
            .zip(letters.as_ref())
            .map(|(clause, letters)| FormulaReplay { clause, letters });
        let original = timed::settle(
            &timed::timed_subject(&system, &reading.model, reading.max_clocks, ctx)?,
            payload,
            formula,
            &reading.exploration,
            ctx,
        )
        .map(|(settlement, hints)| ModelTraceReplayResult {
            settlement,
            hints,
            terminals: package.checked().terminal_keys(),
        });
        finish_own_letters(letters.as_ref(), original)
    })();
    match result {
        Ok(result) => {
            if !matches!(result.settlement, ModelTraceObservation::Stopped { .. }) {
                poll_cancel(ctx)?;
            }
            Ok(result)
        }
        Err(error) => Err(original_cancellation(ctx, error)),
    }
}

/// A protocol trace retains the same typed selector and occurrence through compilation.
pub struct ProtocolInput<'a, 'b, P: FamilyPayload> {
    compilation: (ReplayRequest, crate::limits::CallerLimits),
    packages: &'a ModelPackageInput,
    subject: &'a ProtocolTraceSubject,
    envelope: &'a WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    typed_target: bool,
    protocol_occurrence: Option<&'a OccurrenceKey>,
    ctx: &'a mut EvalContext<'b>,
}

impl<P: FamilyPayload> AsRef<(ReplayRequest, crate::limits::CallerLimits)>
    for ProtocolInput<'_, '_, P>
{
    fn as_ref(&self) -> &(ReplayRequest, crate::limits::CallerLimits) {
        &self.compilation
    }
}

/// Select a protocol trace from the original envelope or a typed model subject.
#[implements(
    "FR-071-AC-34",
    "FR-941-AC-8",
    "FR-217-AC-1",
    "FR-730-AC-1",
    "FR-850-AC-2"
)]
#[implements("FR-1051-AC-43")]
pub fn preflight_protocol_trace<
    'a,
    'b,
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    request_input: ReplayRequestInput<'a>,
    selection: Option<(ModelSubjectTarget, Option<&'a OccurrenceKey>)>,
    subject: &'a ProtocolTraceSubject,
    envelope: &'a WitnessEnvelope<P>,
    controls: ReplayControls<'a, 'b>,
) -> Result<ProtocolInput<'a, 'b, P>, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    poll_cancel(ctx)?;
    let (target, protocol_occurrence) = match selection {
        Some((target, occurrence)) => {
            validate_model_subject_target(&target, envelope, ctx)?;
            (Some(target), occurrence)
        }
        None => (None, None),
    };
    let typed_target = target.is_some();
    let request = decode_trace_request(wire, target, replay_limits)?;
    let limits = request_limits(
        request.stage_limits(),
        *ctx.bounds().limits(),
        replay_limits,
    )?;
    Ok(ProtocolInput {
        compilation: (request, limits),
        packages,
        subject,
        envelope,
        reference_budget,
        typed_target,
        protocol_occurrence,
        ctx,
    })
}

/// Recompute the protocol trace over the selected checked package.
///
/// A caller cannot erase the admitted repeat occurrence.
///
/// ```compile_fail,E0616
/// # use ix_trace_rs::trace;
/// use fsl_replay_certificate_check::model_check::replay::{ProtocolInput, check_protocol_trace};
/// use fsl_package_base::CheckedPackage;
/// use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
/// use fsl_eval::simulation::protocol::ProtocolTransition;
/// #[trace("FR-071-AC-34")]
/// fn discard_occurrence<'a>(
///     mut input: ProtocolInput<'a, '_, TemporalCounterexample<ProtocolTransition>>,
///     package: &fsl_replay_certificate_check::execute::recompile::Recompiled,
/// ) {
///     input.protocol_occurrence = None;
///     let _ = check_protocol_trace(input, package);
/// }
/// ```
#[implements("FR-217-AC-1", "FR-217-AC-2", "FR-217-AC-3", "FR-217-AC-10")]
#[implements("FR-1051-AC-4", "FR-1051-AC-20")]
#[implements("FR-1051-AC-43")]
pub fn check_protocol_trace<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    input: ProtocolInput<'_, '_, P>,
    compiled: &crate::execute::recompile::Recompiled,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    poll_cancel(input.ctx)?;
    let package = compiled.package_for(&input.compilation.0)?;
    let ProtocolInput {
        subject,
        envelope,
        reference_budget,
        typed_target,
        protocol_occurrence,
        compilation,
        packages,
        ctx,
        ..
    } = input;
    let selected_occurrence = protocol_occurrence.unwrap_or_else(|| envelope.occurrence_key());
    replay_on(
        &compilation,
        package,
        packages,
        reference_budget,
        typed_target.then_some(&subject.model),
        ctx,
        |package, simulation, ctx| {
            // The fairness set depends on the protocol system, so it is
            // compared in `ProtocolReplay::settle`.
            let payload: &TemporalCounterexample<ProtocolTransition> =
                envelope.family_payload().borrow();
            let clause = if typed_target && protocol_occurrence.is_none() {
                None
            } else {
                resolve_item(
                    selected_occurrence.node(),
                    selected_occurrence,
                    payload,
                    package.0,
                    DerivedAnchors::Protocol(&subject.protocol),
                    |_| Ok(()),
                    ctx,
                )?
            };
            let simulation = simulation(&subject.model);
            let model = ModelSystem::new(simulation.clone(), ctx)
                .map_err(ReplayRefusal::Admission)?
                .with_identity_limits(compilation.1.spine.assembly.identity);
            admit_protocol_capacities(&model, &simulation, subject, ctx)?;
            let protocol_subject = ProtocolSubject {
                model: ModelSubject {
                    simulation,
                    proof_bounds: Vec::new(),
                },
                protocol: subject.protocol.clone(),
                over: subject.over.clone(),
                roles: subject.roles.clone(),
                capacities: subject.capacities.clone(),
                memory: subject.memory.clone(),
            };
            let built = |refusal| refused(ModelTraceRefusal::Protocol(refusal));
            let replayed = ProtocolReplay {
                request: &compilation.0,
                payload,
                inputs: FairnessInputs::of(&protocol_subject),
                clause,
                claim: selected_occurrence,
            };
            let loop_proof_target = match &payload.kind {
                CounterexampleKind::LoopProof(proof) => Some(ProtocolLoopProofTarget {
                    repeat: filament_checked::model::protocol::ProtocolNodeId::new(proof.repeat),
                    kind: match proof.obligation {
                        crate::model_check::counterexample::LoopProofObligation::Invariant => {
                            ProtocolLoopProofKind::Invariant
                        }
                        crate::model_check::counterexample::LoopProofObligation::Termination => {
                            ProtocolLoopProofKind::Termination
                        }
                    },
                }),
                _ => None,
            };
            let live_instances = live_instance_bound(subject.max_live_instances);
            let settlement = match SubjectMemory::of(
                &subject.memory,
                subject.max_store_buffer,
                subject.max_messages,
            ) {
                SubjectMemory::Sc => ProtocolReplay::settle(
                    &replayed,
                    &ProtocolSystem::new_with_loop_proof(
                        model,
                        &protocol_subject,
                        Sc,
                        loop_proof_target,
                        ctx,
                    )
                    .map_err(built)?
                    .with_max_live_instances(live_instances),
                    ctx,
                )?,
                SubjectMemory::Tso(tso) => ProtocolReplay::settle(
                    &replayed,
                    &ProtocolSystem::new_with_loop_proof(
                        model,
                        &protocol_subject,
                        tso,
                        loop_proof_target,
                        ctx,
                    )
                    .map_err(built)?
                    .with_max_live_instances(live_instances),
                    ctx,
                )?,
                SubjectMemory::Ra(ra) => ProtocolReplay::settle(
                    &replayed,
                    &ProtocolSystem::new_with_loop_proof(
                        model,
                        &protocol_subject,
                        ra,
                        loop_proof_target,
                        ctx,
                    )
                    .map_err(built)?
                    .with_max_live_instances(live_instances),
                    ctx,
                )?,
            };
            Ok(settlement)
        },
    )
}

/// Replay a protocol counterexample from the admitted package route.
///
/// The package bytes and handoff supply are admitted again, then the protocol
/// and its temporal clause are read from the package-native execution views.
/// This follows the same protocol transition engine as source replay without
/// rebuilding a source `CheckedProtocol`.
#[implements(
    "FR-1051-AC-4",
    "FR-217-AC-1",
    "FR-217-AC-2",
    "FR-217-AC-3",
    "FR-217-AC-10"
)]
#[implements("FR-1051-AC-20")]
#[implements("FR-941-AC-4", "FR-850-AC-2")]
#[implements("FR-1051-AC-43")]
pub fn replay_protocol_trace_from_package<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    request_input: ReplayRequestInput<'_>,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    controls: ReplayControls<'_, '_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    replay_protocol_trace_from_package_with_target(
        ReplayRequestInput { wire, packages },
        None,
        None,
        supply,
        subject,
        envelope,
        ReplayControls {
            reference_budget,
            replay_limits,
            ctx,
        },
    )
}

/// Replay an internally constructed protocol counterexample through its
/// typed model-subject selector, without an external function target.
#[implements("FR-071-AC-34", "FR-941-AC-8")]
#[implements("FR-1051-AC-43")]
pub fn replay_protocol_trace_from_model_subject_package<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    request_input: ReplayRequestInput<'_>,
    target: ModelSubjectTarget,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    controls: ReplayControls<'_, '_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    validate_model_subject_target(&target, envelope, ctx)?;
    replay_protocol_trace_from_package_with_target(
        ReplayRequestInput { wire, packages },
        Some(target),
        None,
        supply,
        subject,
        envelope,
        ReplayControls {
            reference_budget,
            replay_limits,
            ctx,
        },
    )
}

/// Replay an admitted package loop proof with a generated model-root selector
/// and an independently validated protocol repeat occurrence.
#[implements("FR-071-AC-34", "FR-217-AC-1", "FR-730-AC-1", "FR-850-AC-2")]
#[implements("FR-1051-AC-43")]
pub fn replay_protocol_model_subject_from_package<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    request_input: ReplayRequestInput<'_>,
    target: ModelSubjectTarget,
    protocol_occurrence: &OccurrenceKey,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    controls: ReplayControls<'_, '_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    validate_model_subject_target(&target, envelope, ctx)?;
    replay_protocol_trace_from_package_with_target(
        ReplayRequestInput { wire, packages },
        Some(target),
        Some(protocol_occurrence),
        supply,
        subject,
        envelope,
        ReplayControls {
            reference_budget,
            replay_limits,
            ctx,
        },
    )
}

#[implements("FR-941-AC-8", "FR-850-AC-2")]
#[implements("FR-1051-AC-43")]
fn replay_protocol_trace_from_package_with_target<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    request_input: ReplayRequestInput<'_>,
    model_subject_target: Option<ModelSubjectTarget>,
    protocol_occurrence: Option<&OccurrenceKey>,
    supply: HandoffSupply<'_>,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    controls: ReplayControls<'_, '_>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let ReplayRequestInput { wire, packages } = request_input;
    let ReplayControls {
        reference_budget,
        replay_limits,
        ctx,
    } = controls;
    poll_cancel(ctx)?;
    let fault = |cause: &'static str| ReplayRefusal::Fault(InternalFault::new("FR-850", cause));
    let request = match model_subject_target {
        Some(target) => {
            crate::request::decoder::decode_model_subject(wire, target, replay_limits, true)?
        }
        None => crate::request::decoder::decode_package_route(wire, replay_limits)?,
    };
    let limits = request_limits(
        request.stage_limits(),
        *ctx.bounds().limits(),
        replay_limits,
    )?;
    request.check_external_package_bytes(
        supply
            .dependencies
            .iter()
            .map(|artifact| artifact.bytes.len()),
    )?;
    // The request's own `i2.*` stage limits bound this read (FR-255).
    let read_limits = limits.spine.imports;
    // One join allowance for the root and every dependency.
    let join = read_limits.native_join_owner();
    let (admitted, dependencies) = admit_handoff_package(
        supply,
        request.package().bytes(),
        packages,
        read_limits,
        ctx.bounds(),
        &join,
    )?;
    let identities = fsl_package_read::bare::ReadIdentityRows::read(
        supply.identities,
        &admitted,
        ctx.bounds(),
        &join,
    )
    .map_err(handoff_identities_refusal)
    .map_err(join_owner_refusal)?;
    let equality = supply
        .equality
        .map(|bytes| {
            fsl_package_read::equality_file::ReadEqualityRows::read(
                bytes,
                &admitted,
                ctx.bounds(),
                &join,
            )
        })
        .transpose()
        .map_err(|refusal| join_owner_refusal(handoff_equality_refusal(refusal, fault)))?;
    let bare = fsl_package_read::bare::BarePackage::new(&admitted)
        .with_dependency_artifacts(&dependencies, ctx.bounds(), &join)
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package_read::bare::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    ctx.bounds(),
                    &join,
                )
                .map_err(fsl_package_base::DependencyJoinRefusal::from)
        })
        .map_err(handoff_join_refusal)
        .map_err(join_owner_refusal)?;
    if let Some(target) = request.model_subject_target() {
        let selections = fsl_package_read::analysis_view::AnalysisView::model_selections(&bare);
        let selected = selections
            .iter()
            .map(|selection| model_root(selection, ctx))
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .any(|root| root == *target.model_root());
        if !selected {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: target.model_root().clone(),
            }));
        }
        let read = fsl_eval::simulation::model::selected_model_identities(
            &selections,
            &subject.model.universes,
        );
        validate_model_subject_selection(target, &read)?;
    }
    let mut input = package_model_input(
        &bare,
        packages,
        limits.spine.model,
        ctx,
        reference_budget.as_ref(),
    )?;
    if let Some((budget, identity)) = reference_budget {
        input = input.with_reference_budget(budget, identity);
    }
    if subject.model.timed.is_some() {
        return Err(fault("package-route-replays-no-timed-reading-yet"));
    }
    let documents = request.byte_provision().snapshots();
    let model_input = input.input();
    let simulation = ModelSimulationRequest {
        input: model_input.clone(),
        packages,
        snapshots: &documents,
        initial: subject.model.initial.clone(),
        universes: subject.model.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.spine.model,
            observation: limits.observation,
            expansion: subject.model.expansion,
            emit: limits.spine.package.emit(),
        },
    };
    let model = ModelSystem::new(simulation.clone(), ctx)
        .map_err(ReplayRefusal::Admission)?
        .with_identity_limits(limits.spine.assembly.identity);
    let protocol_subject = ProtocolSubject {
        model: fsl_eval::model_subject::ModelSubject {
            simulation,
            proof_bounds: Vec::new(),
        },
        protocol: subject.protocol.clone(),
        over: subject.over.clone(),
        roles: subject.roles.clone(),
        capacities: subject.capacities.clone(),
        memory: subject.memory.clone(),
    };
    let protocol_form = model_input
        .protocol_definition(&subject.protocol)
        .and_then(|definition| match definition {
            fsl_eval::simulation::model::ProtocolDefinition::Package(form) => Some(form),
            fsl_eval::simulation::model::ProtocolDefinition::Source(_) => None,
        })
        .ok_or_else(|| {
            refused(ModelTraceRefusal::Protocol(
                ProtocolRefusal::UnknownProtocol {
                    protocol: subject.protocol.clone(),
                },
            ))
        })?;
    let protocol_node = bare
        .node_key(protocol_form.protocol.clause(), ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))?
        .ok_or_else(|| fault("package-protocol-identity"))?;
    let payload: &TemporalCounterexample<ProtocolTransition> = envelope.family_payload().borrow();
    let (for_deadlock, for_race) = derived_items(payload);
    let for_lock = matches!(payload.kind, CounterexampleKind::TimeLock);
    let replay_node =
        protocol_occurrence.map_or_else(|| envelope.clause_node(), |occurrence| occurrence.node());
    let replay_occurrence = protocol_occurrence.unwrap_or_else(|| envelope.occurrence_key());
    let loop_proof_target = match &payload.kind {
        CounterexampleKind::LoopProof(proof) => Some(ProtocolLoopProofTarget {
            repeat: filament_checked::model::protocol::ProtocolNodeId::new(proof.repeat),
            kind: match proof.obligation {
                crate::model_check::counterexample::LoopProofObligation::Invariant => {
                    ProtocolLoopProofKind::Invariant
                }
                crate::model_check::counterexample::LoopProofObligation::Termination => {
                    ProtocolLoopProofKind::Termination
                }
            },
        }),
        _ => None,
    };
    let clause = if for_deadlock || for_race || for_lock || loop_proof_target.is_some() {
        if (request.model_subject_target().is_none() || protocol_occurrence.is_some())
            && *replay_node != protocol_node
        {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: replay_node.clone(),
            }));
        }
        let origin = if let Some(target) = loop_proof_target {
            let repeat = protocol_form
                .controls
                .iter()
                .find(|control| {
                    control.id == target.repeat
                        && control.operation
                            == fsl_package_read::protocol_view::ControlOperation::Repeat
                })
                .ok_or_else(|| fault("package-loop-proof-repeat-identity"))?;
            occurrence_origin(
                "repeat",
                u64::try_from(repeat.id.index())
                    .map_err(|_| fault("package-loop-proof-repeat-ordinal"))?,
                ctx,
            )?
        } else {
            occurrence_origin("declaration", 0, ctx)?
        };
        if request.model_subject_target().is_none() || protocol_occurrence.is_some() {
            let expected = OccurrenceKey::new(protocol_node.clone(), origin);
            if expected != *replay_occurrence {
                return Err(refused(ModelTraceRefusal::ItemIdentity {
                    clause_node: protocol_node.clone(),
                    occurrence_key: Box::new(replay_occurrence.clone()),
                    expected_node: protocol_node,
                    expected_key: Box::new(expected),
                }));
            }
        }
        None
    } else {
        let (native_clause, _clause) = input
            .temporal_run_clause_with_source(
                replay_occurrence,
                filament_semantic_value::checking::CheckingLimits::default().nodes(),
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(|refusal| pending_clause_refusal(refusal, envelope.clause_node(), ctx))?;
        let occurrence = identity::admitted_clause_occurrence(&bare, &native_clause, &*ctx)
            .map_err(|refusal| match refusal {
                fsl_replay_base::model_check::identity::ClauseRootRefusal::Stopped(stop) => {
                    stop_refusal(ctx, stop)
                }
                _ => fault("package-clause-identity"),
            })?;
        let expected = OccurrenceKey::new(replay_node.clone(), occurrence.origin().clone());
        if expected != *replay_occurrence || occurrence.node() != replay_node {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: replay_node.clone(),
                occurrence_key: Box::new(replay_occurrence.clone()),
                expected_node: occurrence.node().clone(),
                expected_key: Box::new(OccurrenceKey::new(
                    occurrence.node().clone(),
                    occurrence.origin().clone(),
                )),
            }));
        }
        Some(native_clause)
    };
    admit_protocol_capacities(&model, &protocol_subject.model.simulation, subject, ctx)?;
    let replayed = ProtocolReplay {
        request: &request,
        payload,
        inputs: FairnessInputs::of(&protocol_subject),
        clause: clause.as_ref(),
        claim: replay_occurrence,
    };
    let live_instances = live_instance_bound(subject.max_live_instances);
    let built = |refusal| refused(ModelTraceRefusal::Protocol(refusal));
    let settlement = match SubjectMemory::of(
        &subject.memory,
        subject.max_store_buffer,
        subject.max_messages,
    ) {
        SubjectMemory::Sc => ProtocolReplay::settle(
            &replayed,
            &ProtocolSystem::new_package_with_loop_proof(
                model,
                &protocol_subject,
                Sc,
                loop_proof_target,
                ctx,
            )
            .map_err(built)?
            .with_max_live_instances(live_instances),
            ctx,
        )?,
        SubjectMemory::Tso(tso) => ProtocolReplay::settle(
            &replayed,
            &ProtocolSystem::new_package_with_loop_proof(
                model,
                &protocol_subject,
                tso,
                loop_proof_target,
                ctx,
            )
            .map_err(built)?
            .with_max_live_instances(live_instances),
            ctx,
        )?,
        SubjectMemory::Ra(ra) => ProtocolReplay::settle(
            &replayed,
            &ProtocolSystem::new_package_with_loop_proof(
                model,
                &protocol_subject,
                ra,
                loop_proof_target,
                ctx,
            )
            .map_err(built)?
            .with_max_live_instances(live_instances),
            ctx,
        )?,
    };
    Ok(settlement)
}

/// What a protocol replay settles over its rebuilt system.
/// The same authored fairness set must be authenticated on either route.
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
fn admit_replay_fairness(
    payload: &[FairnessConstraint],
    declared: &[FairnessConstraint],
) -> Result<(), ReplayRefusal> {
    if payload != declared {
        return Err(refused(ModelTraceRefusal::FairnessSet {
            payload: payload.to_vec(),
            recompiled: declared.to_vec(),
        }));
    }
    Ok(())
}

struct ProtocolReplay<'r, Request> {
    request: &'r Request,
    payload: &'r TemporalCounterexample<ProtocolTransition>,
    /// What the checker rebuilds the fairness set from: its own subject.
    inputs: FairnessInputs,
    clause: Option<&'r filament_checked::model::temporal::CheckedTemporalClause>,
    claim: &'r OccurrenceKey,
}

impl<Request> ProtocolReplay<'_, Request> {
    /// FR-217 over `system`, under whichever memory model the subject's
    /// resolved models need (FR-227).
    #[implements(
        "FR-217-AC-1",
        "FR-217-AC-2",
        "FR-217-AC-3",
        "FR-217-AC-4",
        "FR-217-AC-5",
        "FR-217-AC-6",
        "FR-217-AC-7",
        "FR-217-AC-8",
        "FR-217-AC-9",
        "FR-227-AC-1",
        "FR-227-AC-2",
        "FR-227-AC-3",
        "FR-227-AC-4",
        "FR-227-AC-5",
        "FR-227-AC-6",
        "FR-227-AC-7"
    )]
    #[implements("FSpec-FR-331-AC-87")]
    fn settle<M: MemoryModel>(
        &self,
        system: &ProtocolSystem<'_, M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        self.settle_with_walk(system, None, ctx)
    }

    fn settle_with_walk<'m, M: MemoryModel>(
        &self,
        system: &ProtocolSystem<'m, M>,
        wire_path: Option<(
            &CheckedProtocolWalk<'_, 'm, M, Request>,
            &ClauseLetters<'_, '_>,
        )>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let payload = self.payload;
        let evaluator_clause = self.clause;
        let clause = evaluator_clause.as_ref();
        let result_of = |settlement| ModelTraceReplayResult {
            settlement,
            hints: Vec::new(),
            terminals: system.model().input().terminal_keys(),
        };
        refuse_closure_alphabet(payload)?;
        if let Some(clause) = clause {
            admitted_over(system.model(), clause, payload.over_binding.as_ref(), ctx)?;
        }
        let fairness = match clause {
            Some(clause) => fairness_set(
                system,
                &self.inputs,
                clause.fairness(),
                clause.protocol_fairness(),
            )
            .map_err(|error| match error {
                ProtocolFairnessError::UnknownOperation { name } => {
                    refused(ModelTraceRefusal::UnknownFairnessOperation { name })
                }
                ProtocolFairnessError::UnknownProtocolTarget { name } => {
                    let _ = name;
                    fault("s3-protocol-fairness-target-remains-resolved")
                }
                ProtocolFairnessError::Encoding(_) => fault("a-fairness-member-encodes"),
            })?,
            None => Vec::new(),
        };
        send_records_in_place(payload)?;
        let needs_seal = matches!(payload.kind, CounterexampleKind::Formula)
            && payload
                .lasso
                .as_ref()
                .is_some_and(|lasso| !lasso.terminal_stutter)
            && clause.is_some_and(|clause| clause.profile().is_bounded());
        let (bounded_letters, letter_error) = if needs_seal && wire_path.is_none() {
            match clause
                .map(|clause| own_clause_letters(system.model(), clause, self.claim, ctx))
                .transpose()
            {
                Ok(letters) => (letters, None),
                Err(error) => (None, Some(error)),
            }
        } else {
            (None, None)
        };
        let checked_path = match (bounded_letters.as_ref(), payload.over_binding.as_ref()) {
            (Some(letters), Some(binding)) => {
                Some(self.bounded_walk(system, letters, binding, ctx)?)
            }
            _ => None,
        };
        // A step that the resolved models do not reproduce refuses before a
        // fairness set that differs, which a change of memory model changes
        // too (FR-227-AC-1).
        let replayed = if checked_path.is_none() && wire_path.is_none() {
            replay_prefix_with_mismatch_explanation(
                system,
                payload,
                &PROTOCOL_STEPS,
                &mut |step, state, transition, ctx| {
                    let relationship = system
                        .related_by_failure(state, transition, ctx)
                        .map_err(native_construction)?;
                    Ok(
                        relationship.map(|relationship| ModelTraceRefusal::ProtocolRelatedBy {
                            step,
                            node: transition.node().unwrap_or("<unknown>").to_owned(),
                            relationship,
                        }),
                    )
                },
                ctx,
            )?
        } else {
            None
        };
        if self.clause.is_some() && payload.fairness != fairness {
            return Err(refused(ModelTraceRefusal::ProtocolFairnessSet {
                payload: payload.fairness.clone(),
                recompiled: fairness,
            }));
        }
        let (positions, steps) = match (wire_path, &checked_path, &replayed) {
            (Some((walk, _)), _, _) => (walk.positions(), walk.edges()),
            (_, Some((walk, steps)), _) => (walk.positions(), steps.as_slice()),
            (_, _, Some((positions, steps))) => (positions.as_slice(), steps.as_slice()),
            _ => return Ok(result_of(no_value())),
        };
        if let Some(lasso) = payload.lasso.as_ref() {
            close_loop(system, positions, lasso, ctx)?;
        }
        if let Some(error) = letter_error {
            return Err(error);
        }
        let other_letters = if needs_seal {
            None
        } else {
            self.clause
                .map(|clause| own_clause_letters(system.model(), clause, self.claim, ctx))
                .transpose()?
        };
        let letters = wire_path
            .map(|(_, letters)| letters)
            .or(bounded_letters.as_ref())
            .or(other_letters.as_ref());
        let formula = clause
            .zip(letters)
            .map(|(clause, letters)| FormulaReplay { clause, letters });
        let original = (|| {
            Ok(match (&payload.kind, formula.as_ref()) {
                (CounterexampleKind::Deadlock, _) => {
                    deadlock(system, payload, positions, steps, ctx)?
                }
                (CounterexampleKind::TimeLock, _) => {
                    return Err(refused(ModelTraceRefusal::TimeLockUntimed))
                }
                (CounterexampleKind::Race(race), _) => {
                    if reproduces(
                        steps,
                        race,
                        system
                            .memory()
                            .models()
                            .contains(&filament_semantic_value::memory::MemoryModelName::Tso),
                    ) {
                        ModelTraceObservation::Reproduced {
                            value: ModelTraceValue::Truth(false),
                            trace_position: payload.trace_position(),
                        }
                    } else {
                        disagrees(Category::Success)
                    }
                }
                (CounterexampleKind::UndefinedEvaluation(claimed), formula) => {
                    let reads = match formula {
                        Some(formula) => {
                            match undefined_letter(system, payload, positions, formula, ctx)? {
                                LetterRead::NoValue => return Ok(no_value()),
                                LetterRead::Settled(settlement) => return Ok(settlement),
                                LetterRead::Read(first) => ItemReads::Authored(first),
                            }
                        }
                        None => ItemReads::Deadlock,
                    };
                    undefined(
                        system,
                        &NoConstraints,
                        payload,
                        positions,
                        claimed,
                        &reads,
                        ctx,
                    )?
                }
                (CounterexampleKind::Formula, Some(formula)) => {
                    let fair = |lasso: &Lasso, ctx: &mut EvalContext<'_>| {
                        let Some(states) = loop_states_of(system, payload, positions, lasso, ctx)?
                        else {
                            return Ok(Err(no_value()));
                        };
                        if let Some(constraint) = unfair_member(system, &states, lasso, &fairness)?
                        {
                            return Err(refused(ModelTraceRefusal::UnfairProtocolLasso {
                                constraint: Box::new(constraint),
                            }));
                        }
                        Ok(Ok(states))
                    };
                    let walk = wire_path
                        .map(|(walk, _)| walk)
                        .or_else(|| checked_path.as_ref().map(|(walk, _)| walk));
                    if let Some((walk, lasso)) = walk.zip(payload.lasso.as_ref()) {
                        let checked_letters =
                            letters.ok_or_else(|| fault("bounded-replay-letters"))?;
                        let states = match fair(lasso, ctx)? {
                            Ok(states) => states,
                            Err(settlement) => return Ok(settlement),
                        };
                        match walk
                            .with_zero_count_loop(lasso.entry, ctx, |proof, ctx| {
                                settle_formula_outcome(
                                    payload,
                                    walk.evaluate_lasso(&proof, checked_letters, ctx),
                                    states,
                                )
                            })
                            .map_err(|error| walk_refusal(error, ctx))?
                        {
                            Some(result) => result?.0,
                            None => no_value(),
                        }
                    } else {
                        check_formula(system, payload, positions, formula, ctx, fair)?.0
                    }
                }
                (CounterexampleKind::Formula, None) => {
                    return Err(fault("formula-counterexample-names-a-clause"))
                }
                (CounterexampleKind::LoopProof(claimed), _) => {
                    let Some(position) = positions.last() else {
                        return Err(fault("loop-proof-prefix-has-final-position"));
                    };
                    let reproduced =
                        system
                            .loop_proof_violation(&position.state)
                            .is_some_and(|violation| {
                                violation.repeat.index() == claimed.repeat
                                    && loop_proof_failure(violation.failure.clone())
                                        == Some(claimed.failure)
                            });
                    if reproduced {
                        ModelTraceObservation::Reproduced {
                            value: ModelTraceValue::Truth(false),
                            trace_position: payload.trace_position(),
                        }
                    } else {
                        disagrees(Category::Success)
                    }
                }
            })
        })();
        finish_own_letters(letters, original.map(result_of))
    }

    fn bounded_walk<'a, 'm, M: MemoryModel>(
        &'a self,
        system: &'a ProtocolSystem<'m, M>,
        letters: &'a fsl_eval::simulation::model::ClauseLetters<'_, '_>,
        binding: &'a fsl_eval::model_subject::ModelInstance,
        ctx: &mut EvalContext<'_>,
    ) -> Result<
        (
            CheckedProtocolWalk<'a, 'm, M, Request>,
            Vec<ProtocolTransition>,
        ),
        ReplayRefusal,
    > {
        let payload = self.payload;
        if let Some(step) = payload.prefix.iter().position(|step| step.delay.is_some()) {
            return Err(refused(ModelTraceRefusal::UntimedDelay {
                step: Some(step),
            }));
        }
        if payload.final_delay.is_some() {
            return Err(refused(ModelTraceRefusal::UntimedDelay { step: None }));
        }
        let mut walk = CheckedProtocolWalk::start(
            self.request,
            system,
            letters,
            binding,
            payload.initial_state,
            ctx,
        )
        .map_err(|error| walk_refusal(error, ctx))?;
        let mut steps = Vec::new();
        steps
            .try_reserve(payload.prefix.len())
            .map_err(|_| fault("replay-steps-reserve"))?;
        for (index, step) in payload.prefix.iter().enumerate() {
            let transition = match walk.advance(&step.transition, &step.post_state, ctx) {
                Ok(transition) => transition,
                Err(ProtocolWalkError::NotEnabled) => {
                    let current = walk
                        .positions()
                        .last()
                        .ok_or_else(|| fault("a-position-exists"))?;
                    let relationship = system
                        .related_by_failure(&current.state, &step.transition, ctx)
                        .map_err(native_construction)?;
                    let refusal = relationship.map_or_else(
                        || protocol_not_enabled(index, &step.transition),
                        |relationship| ModelTraceRefusal::ProtocolRelatedBy {
                            step: index,
                            node: step.transition.node().unwrap_or("<unknown>").to_owned(),
                            relationship,
                        },
                    );
                    return Err(refused(refusal));
                }
                Err(ProtocolWalkError::PostState { reached }) => {
                    return Err(refused(ModelTraceRefusal::PostState {
                        step: index,
                        recorded: step.post_state.clone(),
                        reached,
                    }));
                }
                Err(error) => return Err(walk_refusal(error, ctx)),
            };
            if let Some(refusal) = protocol_result(index, &step.transition, &transition) {
                return Err(refused(refusal));
            }
            steps.push(transition);
        }
        Ok((walk, steps))
    }
}

fn walk_refusal(error: ProtocolWalkError, ctx: &EvalContext<'_>) -> ReplayRefusal {
    use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};

    match error {
        ProtocolWalkError::Initial(error) => refused(ModelTraceRefusal::Protocol(error)),
        ProtocolWalkError::InitialOrdinal { index, count } => {
            refused(ModelTraceRefusal::InitialState { index, count })
        }
        ProtocolWalkError::Key(error) => state_key_refusal(ctx, error),
        ProtocolWalkError::Allocation { requested_bytes } => {
            native_construction(ExpansionFailure::Allocation { requested_bytes })
        }
        ProtocolWalkError::Stopped(stop) => native_construction(ExpansionFailure::Stopped(*stop)),
        ProtocolWalkError::Expansion(ModelKeyExpansionError::Expansion(error)) => {
            native_construction(error)
        }
        ProtocolWalkError::Expansion(ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop))) => {
            ReplayRefusal::Stopped(Box::new(stop))
        }
        ProtocolWalkError::Expansion(ModelKeyExpansionError::Key(ModelKeyError::Encoding(
            error,
        ))) => refused(ModelTraceRefusal::Encoding(error)),
        ProtocolWalkError::Expansion(ModelKeyExpansionError::Key(_)) => {
            fault("protocol-walk-key-expansion")
        }
        ProtocolWalkError::Open { entry, steps } => {
            refused(ModelTraceRefusal::LoopOpen { entry, steps })
        }
        ProtocolWalkError::Report(_) => fault("a-replayed-step-reports"),
        _ => fault("bounded-protocol-replay-walk"),
    }
}

fn loop_proof_failure(
    failure: fsl_eval::simulation::protocol::ProtocolLoopProofFailure,
) -> Option<crate::model_check::counterexample::LoopProofFailure> {
    use crate::model_check::counterexample::LoopProofFailure as Replayed;
    use fsl_eval::simulation::protocol::ProtocolLoopProofFailure as Evaluated;
    Some(match failure {
        Evaluated::InvariantFalse => Replayed::InvariantFalse,
        Evaluated::Undefined => Replayed::Undefined,
        Evaluated::VariantDidNotDecrease => Replayed::VariantDidNotDecrease,
        Evaluated::VariantBelowFloor => Replayed::VariantBelowFloor,
        Evaluated::EvaluationRefused | Evaluated::FamilyIncomplete(_) => return None,
    })
}

/// The recompiled package and its library name.
type PackageWithLibrary<'p> = (&'p CheckedPackage, LibraryName);

/// Decode a trace with the optional typed model selector.
fn decode_trace_request(
    wire: ReplayRequestWire,
    target: Option<ModelSubjectTarget>,
    replay_limits: ReplayLimits,
) -> Result<ReplayRequest, ReplayRefusal> {
    match target {
        Some(target) => {
            crate::request::decoder::decode_model_subject(wire, target, replay_limits, false)
                .map_err(Into::into)
        }
        None => crate::request::decoder::decode(wire, replay_limits).map_err(Into::into),
    }
}

/// FR-128's recompile and subject re-admission, then
/// `replay` over the recompiled package, the subject's simulation request
/// and the route's execution context.
#[implements("FR-531-AC-69")]
fn replay_on(
    compilation: &(ReplayRequest, crate::limits::CallerLimits),
    package: &CheckedPackage,
    packages: &ModelPackageInput,
    reference_budget: Option<ReferenceBudget>,
    model_subject: Option<&ModelTraceSubject>,
    ctx: &mut EvalContext<'_>,
    replay: impl for<'p> FnOnce(
        PackageWithLibrary<'p>,
        &dyn Fn(&ModelTraceSubject) -> ModelSimulationRequest<'p>,
        &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let (request, limits) = compilation;
    if let Some(target) = request.model_subject_target() {
        let selections = package.checked().model_selections();
        let selected = selections
            .iter()
            .map(|selection| model_root(selection, ctx))
            .collect::<Result<Vec<_>, _>>()?
            .into_iter()
            .any(|root| root == *target.model_root());
        if !selected {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: target.model_root().clone(),
            }));
        }
        if let Some(subject) = model_subject {
            let read = fsl_eval::simulation::model::selected_model_identities(
                selections,
                &subject.universes,
            );
            validate_model_subject_selection(target, &read)?;
        }
    }
    let documents = request.byte_provision().snapshots();
    let simulation = |subject: &ModelTraceSubject| {
        let mut input = fsl_eval::simulation::model::ModelCheckInput::source(package);
        if let Some((budget, identity)) = &reference_budget {
            input = input.with_reference_budget(std::sync::Arc::clone(budget), *identity);
        }
        ModelSimulationRequest {
            input,
            packages,
            snapshots: &documents,
            initial: subject.initial.clone(),
            universes: subject.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: limits.spine.model,
                observation: limits.observation,
                expansion: subject.expansion,
                emit: limits.spine.package.emit(),
            },
        }
    };
    let library =
        LibraryName::new(request.package_name()).map_err(ReplayRefusal::InvalidPackageName)?;
    replay((package, library), &simulation, ctx)
}

/// Poll the route's cancellation at the trace admission boundary. A cancel or
/// deadline stop keeps its observed cause and establishes nothing.
#[implements("FR-128-AC-20", "FR-145-AC-9", "FR-237-AC-17")]
pub fn poll_cancel(ctx: &EvalContext<'_>) -> Result<(), ReplayRefusal> {
    ctx.poll().map_err(ReplayRefusal::Stopped)
}

pub(super) fn refused(refusal: ModelTraceRefusal) -> ReplayRefusal {
    ReplayRefusal::ModelTrace(Box::new(refusal))
}

/// Preserve the native constructor's original typed resource failure.
#[implements("FR-1051-AC-43", "FR-1051-AC-44")]
pub(super) fn native_construction(stop: ExpansionFailure) -> ReplayRefusal {
    ReplayRefusal::NativeExpansion(stop)
}

/// FR-128: resolve the envelope's item by its `clause_node` and
/// `occurrence_key` against the recompiled package `package`. A payload only
/// a package-level freedom item has (deadlock, time-lock or race freedom) is
/// keyed by its anchor node (FSpec FR-368, FR-331, AC-277): the `model_root`
/// node with the `generated` occurrence 0 for a model subject, the
/// `protocol_clause` node with the `declaration` occurrence 0 for a protocol
/// subject. An anchor the package does not hold refuses
/// [`ModelTraceRefusal::UnknownTemporalClause`] and another occurrence
/// [`ModelTraceRefusal::ItemIdentity`]; the item resolves to no clause. Any
/// other identity names an authored clause: the package's temporal clause node of that `clause_node`, whose
/// `claim` occurrence the envelope must carry; the caller's
/// `check_fairness` compares the payload's fairness set with the subject's
/// before the clause's own refusals. A package with no such node refuses
/// [`ModelTraceRefusal::UnknownTemporalClause`].
/// Which subject a package-level freedom item is anchored under.
#[derive(Clone, Copy)]
enum DerivedAnchors<'a> {
    /// A model subject: the selected model's `model_root` node.
    Model,
    /// A protocol subject: the named protocol's `protocol_clause` node.
    Protocol(&'a str),
}

/// Whether `occurrence` is the claim occurrence of a release-backed
/// schedulability claim, the item EN-6 settles over the task alphabet.
fn names_task_product_item(
    package: &CheckedPackage,
    occurrence: &OccurrenceKey,
    ctx: &EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let task_sets = package.checked().task_sets();
    for claim in task_sets.claims() {
        if !matches!(
            claim.claim(),
            filament_checked::model::task::ScheduleClaim::Schedulable(_)
        ) {
            continue;
        }
        let named =
            fsl_semantics::source::schedule_claim_occurrence(claim, ctx.bounds(), ctx.builder())
                .map_err(|stop| stop_refusal(ctx, stop))?;
        if named.as_ref() == Some(occurrence)
            && task_sets.task_set_of(claim).is_some_and(|set| {
                task_sets
                    .releases()
                    .iter()
                    .any(|r| r.task_set() == set.name())
            })
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// [`names_task_product_item`] over an admitted package read from its bytes.
fn names_package_task_product_item(
    package: &fsl_package_read::bare::BarePackage<'_>,
    occurrence: &OccurrenceKey,
    ctx: &EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    let roots =
        fsl_package_read::schedulability_roots(package.package(), ctx.bounds(), ctx.builder())
            .map_err(|stop| stop_refusal(ctx, stop))?
            .map_err(|_| fault("schedulability-roots"))?;
    Ok(roots.iter().any(|root| {
        root.occurrence() == occurrence
            && root.claim().kind() == CheckedSchedulabilityKind::Schedulable
            && root.claim().release_bindings().next().is_some()
    }))
}

/// FR-237: a task-product item replays over the task alphabet, so a
/// model-alphabet payload for one is refused before any step, on both routes.
#[implements("FR-237-AC-13")]
fn refuse_model_alphabet_for_a_task_item(task_item: bool) -> Result<(), ReplayRefusal> {
    if task_item {
        return Err(refused(ModelTraceRefusal::TraceAlphabet {
            required: "task",
            supplied: "model",
        }));
    }
    Ok(())
}

/// FSpec FR-785-AC-5 over a replayed protocol counterexample's subject.
fn admit_protocol_capacities(
    model: &ModelSystem<'_>,
    simulation: &ModelSimulationRequest<'_>,
    subject: &ProtocolTraceSubject,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    admit_capacity_rule(
        model,
        &simulation.input,
        &subject.protocol,
        &subject.capacities,
        &subject.memory,
        ctx,
    )
    .map(|_| ())
    .map_err(|refusal| match refusal {
        CapacityAdmissionRefusal::Protocol(refusal) => {
            refused(ModelTraceRefusal::Protocol(refusal))
        }
        CapacityAdmissionRefusal::NotSimulated(refusal) => ReplayRefusal::not_simulated(refusal),
    })
}

fn resolve_item<'p, T: SubjectTransition>(
    item_node: &NodeKey,
    item_occurrence: &OccurrenceKey,
    payload: &TemporalCounterexample<T>,
    package: &'p CheckedPackage,
    anchors: DerivedAnchors<'_>,
    check_fairness: impl FnOnce(
        &filament_checked::model::temporal::CheckedTemporalClause,
    ) -> Result<(), ReplayRefusal>,
    ctx: &EvalContext<'_>,
) -> Result<Option<&'p filament_checked::model::temporal::CheckedTemporalClause>, ReplayRefusal> {
    let (for_deadlock, for_race) = derived_items(payload);
    let for_lock = matches!(payload.kind, CounterexampleKind::TimeLock);
    if for_deadlock || for_race || for_lock {
        let (candidates, role) = match anchors {
            DerivedAnchors::Model => (
                package
                    .checked()
                    .model_selections()
                    .iter()
                    .map(|selection| model_root(selection, ctx))
                    .collect::<Result<Vec<_>, _>>()?,
                "generated",
            ),
            DerivedAnchors::Protocol(name) => (
                package
                    .checked()
                    .protocol_node_keys(name)
                    .and_then(|keys| keys.clause().cloned())
                    .into_iter()
                    .collect::<Vec<_>>(),
                "declaration",
            ),
        };
        let clause_node = item_node;
        if !candidates.contains(clause_node) {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: clause_node.clone(),
            }));
        }
        let expected = OccurrenceKey::new(clause_node.clone(), occurrence_origin(role, 0, ctx)?);
        if expected != *item_occurrence {
            return Err(refused(ModelTraceRefusal::ItemIdentity {
                clause_node: clause_node.clone(),
                occurrence_key: Box::new(item_occurrence.clone()),
                expected_node: clause_node.clone(),
                expected_key: Box::new(expected),
            }));
        }
        return Ok(None);
    }
    let identity_mismatch = |expected_node, expected_key| {
        refused(ModelTraceRefusal::ItemIdentity {
            clause_node: item_node.clone(),
            occurrence_key: Box::new(item_occurrence.clone()),
            expected_node,
            expected_key: Box::new(expected_key),
        })
    };
    if let CounterexampleKind::LoopProof(proof) = &payload.kind {
        let DerivedAnchors::Protocol(name) = anchors else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: item_node.clone(),
            }));
        };
        let Some(clause_node) = package
            .checked()
            .protocol_node_keys(name)
            .and_then(|keys| keys.clause().cloned())
        else {
            return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
                clause_node: item_node.clone(),
            }));
        };
        let valid_repeat = package.checked().protocol(name).is_some_and(|protocol| {
            protocol.slots().repeats().iter().any(|repeat| {
                repeat.node().index() == proof.repeat && repeat.loop_proof().is_some()
            })
        });
        if !valid_repeat {
            return Err(identity_mismatch(
                clause_node.clone(),
                OccurrenceKey::new(
                    clause_node.clone(),
                    occurrence_origin(
                        "repeat",
                        u64::try_from(proof.repeat).unwrap_or(u64::MAX),
                        ctx,
                    )?,
                ),
            ));
        }
        let expected = OccurrenceKey::new(
            clause_node.clone(),
            occurrence_origin(
                "repeat",
                u64::try_from(proof.repeat).unwrap_or(u64::MAX),
                ctx,
            )?,
        );
        if item_node != &clause_node || item_occurrence != &expected {
            return Err(identity_mismatch(clause_node, expected));
        }
        return Ok(None);
    }
    let found = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|candidate| {
            candidate.identity() == item_node && candidate.claim() == item_occurrence.origin()
        })
        // Structurally equal clauses share a node: the whole key names the
        // declaration, and a node whose occurrence is not declared still
        // answers with the identity mismatch below.
        .or_else(|| {
            package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|candidate| candidate.identity() == item_node)
        });
    let Some(found) = found else {
        return Err(refused(ModelTraceRefusal::UnknownTemporalClause {
            clause_node: item_node.clone(),
        }));
    };
    let expected = OccurrenceKey::new(item_node.clone(), found.claim().clone());
    if expected != *item_occurrence {
        return Err(identity_mismatch(item_node.clone(), expected));
    }
    let clause = found.clause();
    check_fairness(clause)?;
    Ok(Some(clause))
}

/// Whether a source-route replay of `payload` is of the derived deadlock
/// item: a counterexample of a deadlock, or of an undefined derived
/// evaluation, over a request item that is no authored clause.
fn resolved_deadlock<T: SubjectTransition>(
    payload: &TemporalCounterexample<T>,
    no_clause: bool,
) -> bool {
    no_clause && derived_items(payload).0
}

/// Which derived items the payload's shape belongs to, as (deadlock-freedom,
/// race-freedom): a deadlock to the first, a race to the second, and an
/// undefined model-side expression with no `over` binding to both. An
/// `invariant` clause's undefined payload has that shape too, so callers
/// resolve an invariant row before consulting this.
fn derived_items<T: SubjectTransition>(payload: &TemporalCounterexample<T>) -> (bool, bool) {
    match &payload.kind {
        CounterexampleKind::Deadlock => (true, false),
        CounterexampleKind::Race(_) => (false, true),
        CounterexampleKind::UndefinedEvaluation(evaluation) => {
            let derived = payload.over_binding.is_none()
                && !matches!(evaluation.site.locus, UndefinedLocus::Atom(_));
            (derived, derived)
        }
        CounterexampleKind::Formula
        | CounterexampleKind::TimeLock
        | CounterexampleKind::LoopProof(_) => (false, false),
    }
}

/// The `invariant` state clause the envelope's clause node names, when it
/// names one (FR-128, FR-951): its occurrence key must be the clause's
/// `state_clause` node and `claim` occurrence.
fn resolve_invariant<'p, P: FamilyPayload>(
    envelope: &WitnessEnvelope<P>,
    package: &'p CheckedPackage,
) -> Result<Option<&'p filament_checked::model::state_clause::CheckedStateClause>, ReplayRefusal> {
    let Some(clause) = package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.is_invariant() && clause.identity() == envelope.clause_node())
    else {
        return Ok(None);
    };
    let expected = OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
    if expected != *envelope.occurrence_key() {
        return Err(refused(ModelTraceRefusal::ItemIdentity {
            clause_node: envelope.clause_node().clone(),
            occurrence_key: Box::new(envelope.occurrence_key().clone()),
            expected_node: clause.identity().clone(),
            expected_key: Box::new(expected),
        }));
    }
    Ok(Some(clause))
}

/// FR-128's replay of an invariant item's counterexample (FR-951): a finite
/// prefix with no loop and no fairness set, refused before any step replays
/// otherwise. The invariant's letter, FR-158's truth of its body over every
/// conforming object of the state, is read at every replayed state in
/// order: it reproduces when it is true at every state before the last and,
/// at the last, false for a `formula` counterexample or undefined at the
/// claimed locus with the claimed cause for an undefined evaluation.
fn invariant(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    name: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    refuse_closure_alphabet(payload)?;
    if payload.lasso.is_some()
        || !matches!(
            payload.kind,
            CounterexampleKind::Formula | CounterexampleKind::UndefinedEvaluation(_)
        )
    {
        return Err(refused(ModelTraceRefusal::InvariantShape));
    }
    admit_replay_fairness(&payload.fairness, &[])?;
    let Some((positions, _)) = replay_model_prefix(system, payload, ctx)? else {
        return Ok(no_value());
    };
    let last = positions.len().saturating_sub(1);
    for (index, position) in positions.iter().enumerate() {
        let value = match system.constraint_value(&position.state, name, ctx) {
            Ok(value) => value,
            Err(stop) if stop.is_internal_failure() => return Err(fault("invariant-letter")),
            Err(stop) => return Err(native_construction(stop)),
        };
        let at_last = index == last;
        match (value, &payload.kind) {
            (ConstraintValue::FamilyIncomplete(cause), _) => {
                return Ok(ModelTraceObservation::FamilyIncomplete(*cause));
            }
            (ConstraintValue::Holds, _) if !at_last => {}
            (ConstraintValue::Holds, _) => return Ok(disagrees(Category::Success)),
            (ConstraintValue::Boundary, CounterexampleKind::Formula) if at_last => {
                return Ok(ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    trace_position: payload.trace_position(),
                });
            }
            (
                ConstraintValue::Undefined { cause, .. },
                CounterexampleKind::UndefinedEvaluation(claimed),
            ) if at_last
                && claimed.cause == cause
                && claimed.site.position == position_of(index)
                && claimed.site.locus == UndefinedLocus::Invariant(name.to_owned()) =>
            {
                return Ok(ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Undefined(UndefinedEvaluation {
                        site: UndefinedSite {
                            position: position_of(index),
                            state_key: position.state_key.clone(),
                            locus: UndefinedLocus::Invariant(name.to_owned()),
                            transition: None,
                            time: None,
                        },
                        cause,
                    }),
                    trace_position: payload.trace_position(),
                });
            }
            (ConstraintValue::Boundary | ConstraintValue::Undefined { .. }, _) => {
                return Ok(disagrees(Category::Violation));
            }
        }
    }
    Ok(no_value())
}

pub(super) fn fault(invariant: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(InternalFault::new("replay-model-trace", invariant))
}

/// One replayed position: its state and state key.
pub(super) type Position<State = ModelSimState> = ReplayedPosition<State>;

/// One expansion of a subject's state.
type SubjectExpansion<S> = Expansion<
    <S as TransitionSystem>::TransitionId,
    <S as TransitionSystem>::State,
    fsl_eval::simulation::model::ModelFinding,
>;

/// The successors of `state`, or the stop an expansion returned.
#[allow(
    clippy::type_complexity,
    reason = "an expansion or its stop, or a refusal"
)]
pub(super) fn expand<S: SubjectSystem>(
    system: &S,
    state: &S::State,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<SubjectExpansion<S>, ExpansionFailure>, ReplayRefusal> {
    match system.successors(state, ctx) {
        Ok(expansion) => Ok(Ok(expansion)),
        Err(stop) if stop.is_internal_failure() => Err(fault("model-expansion")),
        Err(stop) => Ok(Err(stop)),
    }
}

/// [`expand`], beside what a method bound left of the state unexpanded
/// (ADR-025 MB-3, ADR-027 AE-4), which its terminal class reads.
#[allow(
    clippy::type_complexity,
    reason = "an expansion with its cut, or its stop, or a refusal"
)]
pub(super) fn expand_bounded<S: SubjectSystem>(
    system: &S,
    state: &S::State,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<(SubjectExpansion<S>, Cut), ExpansionFailure>, ReplayRefusal> {
    match system.successors_bounded(state, ctx) {
        Ok(bounded) => Ok(Ok(bounded)),
        Err(stop) if stop.is_internal_failure() => Err(fault("model-expansion")),
        Err(stop) => Ok(Err(stop)),
    }
}

/// What replaying an authored clause's counterexample reads beside the
/// model: the recompiled clause, the seam to the one clause evaluator, and
/// the route's execution context.
struct FormulaReplay<'a> {
    clause: &'a CheckedTemporalClause,
    letters: &'a dyn ModelLetters,
}

/// Prepare atom and activation reads from the replay's own admitted package.
#[implements("FR-128-AC-13", "FR-531-AC-69")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn own_clause_letters<'s, 'p>(
    system: &'s ModelSystem<'p>,
    clause: &'s filament_checked::model::temporal::CheckedTemporalClause,
    claim: &'s OccurrenceKey,
    ctx: &EvalContext<'_>,
) -> Result<ClauseLetters<'s, 'p>, ReplayRefusal> {
    let letters = match system.source_package() {
        Some(package) => {
            let node = package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|node| node.identity() == claim.node() && node.claim() == claim.origin())
                .ok_or_else(|| {
                    refused(ModelTraceRefusal::UnknownTemporalClause {
                        clause_node: claim.node().clone(),
                    })
                })?;
            system.clause_letters_with_identity(node, system.identity_limits(), ctx)
        }
        None if system.input().reference_budget().is_some() => system
            .package_clause_letters_for_use_with_identity(
                clause,
                claim,
                system.identity_limits(),
                ctx,
            ),
        None => system.package_clause_letters_with_identity(
            clause,
            claim.node(),
            system.identity_limits(),
            ctx,
        ),
    };
    letters.map_err(|refusal| match refusal {
        fsl_eval::simulation::model::LettersRefusal::Stopped(stop) => {
            ReplayRefusal::Stopped(Box::new(stop))
        }
        _ => fault("the-replayed-checked-clause-has-letters"),
    })
}

#[implements("FR-531-AC-69")]
fn finish_own_letters(
    letters: Option<&ClauseLetters<'_, '_>>,
    original: Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    finish_own_use(letters.and_then(ClauseLetters::take_use_failure), original)
}

/// A failed consuming read publishes its original refusal and releases the
/// uncommitted checker result before it can become settlement evidence.
fn finish_own_use(
    failure: Option<fsl_package_read::occurrence_source::UseSourceRefusal>,
    original: Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    match failure {
        Some(failure) => Err(ReplayRefusal::ConsumingUse {
            failure: Box::new(failure),
        }),
        None => original,
    }
}

#[cfg(test)]
mod consuming_use_tests;

/// The refusal of a model step that is not enabled.
fn model_not_enabled(step: usize, transition: &ModelTransition) -> ModelTraceRefusal {
    ModelTraceRefusal::NotEnabled {
        step,
        transition: Box::new(transition.clone()),
    }
}

/// The refusal of a protocol step that is not enabled.
fn protocol_not_enabled(step: usize, transition: &ProtocolTransition) -> ModelTraceRefusal {
    ModelTraceRefusal::ProtocolNotEnabled {
        step,
        transition: Box::new(transition.clone()),
    }
}

/// ADR-027 PX-2 and ADR-025 MK-2: the refusal of a `send` step whose
/// replayed send record differs from the one it records, and of a step
/// whose recomputed memory component differs from the one it carries.
#[implements("FR-217-AC-12")]
fn protocol_result(
    step: usize,
    recorded: &ProtocolTransition,
    replayed: &ProtocolTransition,
) -> Option<ModelTraceRefusal> {
    if recorded.finished_recovery_summary() != replayed.finished_recovery_summary() {
        return Some(ModelTraceRefusal::RecoverySummary { step });
    }
    match (recorded.send_record(), replayed.send_record()) {
        (Some(recorded), Some(replayed)) if recorded != replayed => {
            return Some(ModelTraceRefusal::SendRecord {
                step,
                recorded: Box::new(recorded.clone()),
                replayed: Box::new(replayed.clone()),
            })
        }
        _ => {}
    }
    (recorded.memory_component() != replayed.memory_component()).then(|| {
        ModelTraceRefusal::MemoryComponent {
            step,
            recorded: recorded.memory_component().cloned(),
            replayed: replayed.memory_component().cloned(),
        }
    })
}

/// ADR-027 PX-1 and PX-2, before any step is replayed: every `send` step
/// carries a send record and no other step does.
pub(super) fn send_records_in_place(
    payload: &TemporalCounterexample<ProtocolTransition>,
) -> Result<(), ReplayRefusal> {
    for (step, recorded) in payload.prefix.iter().enumerate() {
        let send = recorded.transition.kind() == StepKind::Send;
        if send != recorded.transition.send_record().is_some() {
            return Err(refused(ModelTraceRefusal::SendRecordShape { step }));
        }
    }
    Ok(())
}

/// Re-execute the payload's prefix and check what it claims.
#[implements("FSpec-FR-331-AC-87")]
fn settle(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    formula: Option<FormulaReplay<'_>>,
    stutter_closure: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelTraceObservation, Vec<StrongFairnessHint>), ReplayRefusal> {
    check_closure_stutters(payload, stutter_closure)?;
    if let Some(formula) = &formula {
        admitted_over(system, formula.clause, payload.over_binding.as_ref(), ctx)?;
    }
    let Some((positions, steps)) = replay_model_prefix(system, payload, ctx)? else {
        return Ok((no_value(), Vec::new()));
    };
    if let Some(closure) = payload.closure_loop() {
        close_closure_loop(system, &positions, closure, ctx)?;
    } else if let Some(lasso) = payload.lasso.as_ref() {
        close_loop(system, &positions, lasso, ctx)?;
    }
    match (&payload.kind, formula) {
        (CounterexampleKind::Race(_), _) => Err(refused(ModelTraceRefusal::RaceOverModel)),
        (CounterexampleKind::TimeLock, _) => Err(refused(ModelTraceRefusal::TimeLockUntimed)),
        (CounterexampleKind::Deadlock, _) => deadlock(system, payload, &positions, &steps, ctx)
            .map(|settlement| (settlement, Vec::new())),
        (CounterexampleKind::UndefinedEvaluation(claimed), formula) => {
            let reads = match formula {
                Some(formula) => {
                    match undefined_letter(system, payload, &positions, &formula, ctx)? {
                        LetterRead::NoValue => return Ok((no_value(), Vec::new())),
                        LetterRead::Settled(settlement) => return Ok((settlement, Vec::new())),
                        LetterRead::Read(first) => ItemReads::Authored(first),
                    }
                }
                None => ItemReads::Deadlock,
            };
            undefined(system, system, payload, &positions, claimed, &reads, ctx)
                .map(|settlement| (settlement, Vec::new()))
        }
        (CounterexampleKind::Formula, Some(formula)) => {
            let (settlement, loop_states) =
                check_formula(system, payload, &positions, &formula, ctx, |lasso, ctx| {
                    let Some(states) = loop_states_of(system, payload, &positions, lasso, ctx)?
                    else {
                        return Ok(Err(no_value()));
                    };
                    if let Some(constraint) =
                        unfair_constraint(system, &states, lasso, formula.clause.fairness())?
                    {
                        return Err(ReplayRefusal::UnfairLasso { constraint });
                    }
                    Ok(Ok(states))
                })?;
            let hints = if matches!(settlement, ModelTraceObservation::Reproduced { .. }) {
                strong_hints(system, &loop_states)
            } else {
                Vec::new()
            };
            Ok((settlement, hints))
        }
        (CounterexampleKind::Formula, None) => Err(fault("formula-counterexample-names-a-clause")),
        (CounterexampleKind::LoopProof(_), _) => {
            Err(fault("loop-proof-replay-requires-repeat-item"))
        }
    }
}

/// Re-execute a model counterexample's prefix from its initial state, one
/// position per state: a step's post-state key selects its successor
/// among the post-states of its transition identity. `None` when an
/// expansion stops (the replay then completes no value).
///
/// # Errors
///
/// [`ModelTraceRefusal::InitialState`], [`ModelTraceRefusal::NotEnabled`] or
/// [`ModelTraceRefusal::PostState`].
pub(super) fn reexecute(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Vec<Position>>, ReplayRefusal> {
    Ok(replay_model_prefix(system, payload, ctx)?.map(|(positions, _)| positions))
}

/// Replay a model prefix by applying each recorded operation, receiver, and
/// argument vector directly. Model payloads already carry this complete
/// application identity, so expanding every possible argument vector would
/// both do unnecessary work and reject valid wide-domain witnesses.
fn replay_model_prefix<'s>(
    system: &ModelSystem<'s>,
    payload: &TemporalCounterexample,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Replayed<ModelSystem<'s>>>, ReplayRefusal> {
    if let Some(step) = payload.prefix.iter().position(|step| step.delay.is_some()) {
        return Err(refused(ModelTraceRefusal::UntimedDelay {
            step: Some(step),
        }));
    }
    if payload.final_delay.is_some() {
        return Err(refused(ModelTraceRefusal::UntimedDelay { step: None }));
    }
    let initial = system
        .try_initial(ctx)
        .map_err(|error| refused(ModelTraceRefusal::Protocol(error.into())))?;
    let count = initial.len();
    let state = initial
        .into_iter()
        .nth(payload.initial_state)
        .ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: payload.initial_state,
                count,
            })
        })?;
    let state_key = state_key_of(system, &state, ctx)?;
    let mut positions = Vec::new();
    positions
        .try_reserve(payload.prefix.len().saturating_add(1))
        .map_err(|_| {
            native_construction(ExpansionFailure::Allocation {
                requested_bytes: payload
                    .prefix
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<Position>()),
            })
        })?;
    positions.push(Position { state, state_key });
    let mut steps = Vec::new();
    steps.try_reserve(payload.prefix.len()).map_err(|_| {
        native_construction(ExpansionFailure::Allocation {
            requested_bytes: payload
                .prefix
                .len()
                .saturating_mul(std::mem::size_of::<ModelTransition>()),
        })
    })?;
    for (index, step) in payload.prefix.iter().enumerate() {
        let current = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let cases = system
            .operation_cases_for_transition(&current.state, &step.transition, &|_| true, ctx)
            .map_err(native_construction)?;
        let Some(cases) = cases else {
            return Err(refused(model_not_enabled(index, &step.transition)));
        };
        let mut reached = None;
        let mut state_keys = Vec::new();
        state_keys.try_reserve(cases.steps.len()).map_err(|_| {
            native_construction(ExpansionFailure::Allocation {
                requested_bytes: cases
                    .steps
                    .len()
                    .saturating_mul(std::mem::size_of::<fsl_eval::simulation::StateKey>()),
            })
        })?;
        for applied in cases.steps {
            if !(MODEL_STEPS.same_identity)(&applied.transition, &step.transition) {
                continue;
            }
            let key = state_key_of(system, &applied.post, ctx)?;
            if key == step.post_state {
                reached = Some((applied.post, key, applied.transition));
                break;
            }
            state_keys.push(key);
        }
        let Some((state, state_key, transition)) = reached else {
            if state_keys.is_empty() {
                return Err(refused(model_not_enabled(index, &step.transition)));
            }
            return Err(refused(ModelTraceRefusal::PostState {
                step: index,
                recorded: step.post_state.clone(),
                reached: state_keys,
            }));
        };
        let reported = system
            .reported(transition, &state)
            .map_err(|_| fault("a-replayed-step-reports"))?;
        positions.push(Position { state, state_key });
        steps.push(reported);
    }
    Ok(Some((positions, steps)))
}

/// What a subject's replay refuses of a step: one whose identity is not
/// enabled, and one whose replayed result differs from the recorded one
/// (ADR-027 PX-2's send record; a model step records no result).
pub(super) struct StepRules<T> {
    same_identity: fn(&T, &T) -> bool,
    not_enabled: fn(usize, &T) -> ModelTraceRefusal,
    result: fn(usize, &T, &T) -> Option<ModelTraceRefusal>,
}

/// The rules of a model step.
const MODEL_STEPS: StepRules<ModelTransition> = StepRules {
    same_identity: crate::certificate::task_product::same_source_transition,
    not_enabled: model_not_enabled,
    result: |_, _, _| None,
};

/// The rules of a protocol step.
pub(super) const PROTOCOL_STEPS: StepRules<ProtocolTransition> = StepRules {
    same_identity: ProtocolTransition::matches_recorded_step,
    not_enabled: protocol_not_enabled,
    result: protocol_result,
};

/// A replayed prefix: each position, and each step as the subject's
/// system replayed it.
type Replayed<S> = (
    Vec<Position<<S as TransitionSystem>::State>>,
    Vec<<S as TransitionSystem>::TransitionId>,
);

/// Re-execute the payload's prefix from its initial state: each step's
/// identity must be enabled (else `rules.not_enabled` refuses), reach its
/// recorded post-state key, and give the result it records (else
/// `rules.result` refuses). `None` when an expansion stops.
pub(super) fn replay_prefix<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Replayed<S>>, ReplayRefusal> {
    match replay_prefix_stopped(system, payload, rules, ctx)? {
        Ok(replayed) => Ok(Some(replayed)),
        Err(stop) => Err(native_construction(stop)),
    }
}

/// A subject-specific explanation of a transition that is not enabled at its
/// observed pre-state, read under the route's context.
type ExplainMismatch<'e, S> = dyn FnMut(
        usize,
        &<S as fsl_eval::simulation::TransitionSystem>::State,
        &<S as fsl_eval::simulation::TransitionSystem>::TransitionId,
        &mut EvalContext<'_>,
    ) -> Result<Option<ModelTraceRefusal>, ReplayRefusal>
    + 'e;

/// [`replay_prefix`] with a subject-specific explanation for a transition
/// that is not enabled at its observed pre-state.
fn replay_prefix_with_mismatch_explanation<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
    explain_mismatch: &mut ExplainMismatch<'_, S>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Replayed<S>>, ReplayRefusal> {
    match replay_prefix_stopped_with_mismatch_explanation(
        system,
        payload,
        rules,
        explain_mismatch,
        ctx,
    )? {
        Ok(replayed) => Ok(Some(replayed)),
        Err(stop) => Err(native_construction(stop)),
    }
}

/// [`replay_prefix`], naming the stop an expansion returned.
#[allow(
    clippy::type_complexity,
    reason = "a replay or the stop of an expansion, or a refusal"
)]
fn replay_prefix_stopped<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Replayed<S>, ExpansionFailure>, ReplayRefusal> {
    replay_prefix_stopped_with_mismatch_explanation(
        system,
        payload,
        rules,
        &mut |step, _, transition, _| Ok(Some((rules.not_enabled)(step, transition))),
        ctx,
    )
}

#[allow(
    clippy::type_complexity,
    reason = "a replay or the stop of an expansion, or a refusal"
)]
fn replay_prefix_stopped_with_mismatch_explanation<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
    explain_mismatch: &mut ExplainMismatch<'_, S>,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Replayed<S>, ExpansionFailure>, ReplayRefusal> {
    replay_prefix_with_key(
        system,
        payload,
        rules,
        explain_mismatch,
        &mut |state, ctx| state_key_of(system, state, ctx),
        ctx,
    )
}

/// The state key a replay compares a reached state by, read under the
/// route's context.
pub(super) type ReplayKey<'k, S> = dyn FnMut(
        &<S as fsl_eval::simulation::TransitionSystem>::State,
        &mut EvalContext<'_>,
    ) -> Result<fsl_eval::simulation::StateKey, ReplayRefusal>
    + 'k;

#[allow(
    clippy::type_complexity,
    reason = "native replay or its original expansion/refusal"
)]
#[implements("FR-1051-AC-43", "FR-991-AC-5")]
pub(super) fn replay_prefix_with_key<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    rules: &StepRules<S::TransitionId>,
    explain_mismatch: &mut ExplainMismatch<'_, S>,
    key: &mut ReplayKey<'_, S>,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<Replayed<S>, ExpansionFailure>, ReplayRefusal> {
    if let Some(step) = payload.prefix.iter().position(|step| step.delay.is_some()) {
        return Err(refused(ModelTraceRefusal::UntimedDelay {
            step: Some(step),
        }));
    }
    if payload.final_delay.is_some() {
        return Err(refused(ModelTraceRefusal::UntimedDelay { step: None }));
    }
    let initial = system
        .try_initial(ctx)
        .map_err(|error| refused(ModelTraceRefusal::Protocol(error.into())))?;
    let count = initial.len();
    let state = initial
        .into_iter()
        .nth(payload.initial_state)
        .ok_or_else(|| {
            refused(ModelTraceRefusal::InitialState {
                index: payload.initial_state,
                count,
            })
        })?;
    let state_key = key(&state, ctx)?;
    let mut positions = Vec::new();
    positions
        .try_reserve(payload.prefix.len().saturating_add(1))
        .map_err(|_| fault("replay-positions-reserve"))?;
    positions.push(Position { state, state_key });
    let mut steps = Vec::new();
    steps
        .try_reserve(payload.prefix.len())
        .map_err(|_| fault("replay-steps-reserve"))?;
    for (index, step) in payload.prefix.iter().enumerate() {
        let current = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let expansion = match expand(system, &current.state, ctx)? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop)),
        };
        let mut enabled = false;
        let mut reached = None;
        let mut state_keys = Vec::new();
        for (transition, next) in expansion.successors {
            if !(rules.same_identity)(&transition, &step.transition) {
                continue;
            }
            enabled = true;
            let state_key = key(&next, ctx)?;
            if state_key == step.post_state {
                reached = Some((
                    Position {
                        state: next,
                        state_key,
                    },
                    transition,
                ));
                break;
            }
            state_keys
                .try_reserve(1)
                .map_err(|_| fault("replay-state-keys-reserve"))?;
            state_keys.push(state_key);
        }
        if !enabled {
            let refusal = explain_mismatch(index, &current.state, &step.transition, ctx)?
                .unwrap_or_else(|| (rules.not_enabled)(index, &step.transition));
            return Err(refused(refusal));
        }
        let Some((next, replayed)) = reached else {
            // The transition identity is enabled at this pre-state, but none
            // of its replayed successors has the recorded key. This is a
            // stale post-state even when the subject can explain an absent
            // transition identity as a different refusal.
            return Err(refused(ModelTraceRefusal::PostState {
                step: index,
                recorded: step.post_state.clone(),
                reached: state_keys,
            }));
        };
        let replayed = system
            .reported(replayed, &next.state)
            .map_err(|_| fault("a-replayed-step-reports"))?;
        if let Some(refusal) = (rules.result)(index, &step.transition, &replayed) {
            return Err(refused(refusal));
        }
        positions.push(next);
        steps.push(replayed);
    }
    Ok(Ok((positions, steps)))
}

/// FSpec FR-364 "Closure stutter": the closure-stutter loop stands at the
/// prefix's last state, which must not be terminal (a terminal state's
/// stutter is `terminal-stutter`), and its recorded key must be that state's.
/// An expansion that stops is not a terminal state.
pub(super) fn close_closure_loop<S: SubjectSystem>(
    system: &S,
    positions: &[Position<S::State>],
    closure: &ClosureStutter,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    let site = closure.site.pointer();
    let terminal = matches!(expand(system, &last.state, ctx)?, Ok(e) if e.successors.is_empty());
    if terminal {
        return Err(refused(ModelTraceRefusal::ClosureStutter {
            pointer: format!("{site}/transition"),
            rule: ClosureRule::Terminal,
        }));
    }
    if closure.post_state != last.state_key {
        return Err(refused(ModelTraceRefusal::ClosureStutter {
            pointer: format!("{site}/post_state"),
            rule: ClosureRule::PostState,
        }));
    }
    Ok(())
}

/// FR-128: the lasso's loop must end at its entry state; a
/// `terminal-stutter` loop must stand at a state that enables no transition
/// identity (FR-124, ADR-018 SM-4), and a loop of steps must hold one.
pub(super) fn close_loop<S: SubjectSystem>(
    system: &S,
    positions: &[Position<S::State>],
    lasso: &Lasso,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let steps = positions.len() - 1;
    let open = || {
        refused(ModelTraceRefusal::LoopOpen {
            entry: lasso.entry,
            steps,
        })
    };
    if lasso.terminal_stutter {
        if lasso.entry != steps {
            return Err(open());
        }
        let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        // An expansion that stops is not a terminal state.
        let terminal =
            matches!(expand(system, &last.state, ctx)?, Ok(e) if e.successors.is_empty());
        return if terminal {
            Ok(())
        } else {
            Err(refused(ModelTraceRefusal::StutterNotTerminal {
                position: steps,
            }))
        };
    }
    let entry = positions.get(lasso.entry).ok_or_else(open)?;
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    if lasso.entry >= steps
        || system
            .loop_state_key(&entry.state, ctx)
            .map_err(|error| state_key_refusal(ctx, error))?
            != system
                .loop_state_key(&last.state, ctx)
                .map_err(|error| state_key_refusal(ctx, error))?
    {
        return Err(open());
    }
    Ok(())
}

/// FR-128 for `kind: Formula`: a lasso is checked against the fairness set,
/// reading enabledness from `ModelSystem` at every loop state, and then both
/// it and a finite prefix are evaluated by FR-125. The formula `false`
/// reproduces; `true`, or no value, settles `inconclusive`. A reproduced
/// lasso also names the strong constraints that would exclude it (FR-133),
/// from the same enabled sets.
#[allow(
    clippy::type_complexity,
    reason = "the loop's states, its stop, or a refusal"
)]
#[implements("FSpec-FR-331-AC-87")]
fn check_formula<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    formula: &FormulaReplay<'_>,
    ctx: &mut EvalContext<'_>,
    fair_loop: impl FnOnce(
        &Lasso,
        &mut EvalContext<'_>,
    ) -> Result<
        Result<Vec<LoopState<S::TransitionId>>, ModelTraceObservation>,
        ReplayRefusal,
    >,
) -> Result<(ModelTraceObservation, Vec<LoopState<S::TransitionId>>), ReplayRefusal> {
    let mut letters = replayed_letters(system, payload, positions, formula.letters)?;

    let mut loop_states = Vec::new();
    let trace = match payload.lasso.as_ref() {
        Some(lasso) => {
            match fair_loop(lasso, ctx)? {
                Ok(states) => loop_states = states,
                Err(settlement) => return Ok((settlement, Vec::new())),
            }
            letters.trace_of(lasso, payload.closure_loop().is_some(), positions.len())
        }
        None => TemporalTrace::Finite {
            len: position_of(positions.len()),
        },
    };
    // The fairness set is checked above against the replayed enabledness; a
    // bad prefix refutes whatever the set says about the continuation.
    //
    // Under a bounded profile a prefix reads as a closed trace, false past
    // its end, only where it ends at a terminal state (SM-4). Anywhere else
    // its continuation is unknown, and only a falsity every continuation
    // shares refutes (ADR-018 CX-1).
    // A prefix that reaches the bounded horizon contains every position the
    // formula reads. Do not re-expand its final state just to distinguish an
    // open prefix from a terminally closed trace; that expansion would undo
    // the exact-application replay's avoidance of a wide parameter product.
    let horizon_covered = formula.clause.activation() == Activation::Origin
        && formula
            .clause
            .horizon()
            .is_some_and(|horizon| position_of(positions.len().saturating_sub(1)) >= horizon);
    let open = payload.lasso.is_none()
        && formula.clause.profile().is_bounded()
        && !horizon_covered
        && !ends_terminal(system, positions, ctx)?;
    let outcome = if open {
        evaluate_open_prefix(
            formula.clause,
            position_of(positions.len()),
            &mut letters,
            ctx,
        )
    } else if payload.lasso.is_some() && formula.clause.profile().is_bounded() {
        return Ok((no_value(), Vec::new()));
    } else {
        evaluate_with_enabledness(formula.clause, trace, &mut letters, ctx)
    };
    if open
        && !matches!(
            outcome,
            Ok(TemporalOutcome::Violated { .. }
                | TemporalOutcome::Incomplete(_)
                | TemporalOutcome::FamilyIncomplete(_)
                | TemporalOutcome::FamilyIncompleteShared(_))
        )
    {
        return Err(refused(ModelTraceRefusal::PrefixShort {
            horizon: formula.clause.horizon().unwrap_or(0),
            positions: positions.len(),
        }));
    }
    settle_formula_outcome(payload, outcome, loop_states)
}

fn settle_formula_outcome<T: SubjectTransition>(
    payload: &TemporalCounterexample<T>,
    outcome: Result<TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    loop_states: Vec<LoopState<T>>,
) -> Result<(ModelTraceObservation, Vec<LoopState<T>>), ReplayRefusal> {
    Ok(match outcome {
        // A clause false from any activation, an `on each` activation after
        // the origin included, is the refutation (FR-128).
        Ok(TemporalOutcome::Violated { at }) => (
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                // A lasso's recorded position is its origin; a clause first
                // false at a later `on each` activation names that one.
                trace_position: match payload.lasso {
                    Some(_) if at.index() != 0 => Some(at.index()),
                    _ => payload.trace_position(),
                },
            },
            loop_states,
        ),
        Ok(TemporalOutcome::Holds) => (disagrees(Category::Success), Vec::new()),
        Ok(TemporalOutcome::FamilyIncomplete(cause)) => {
            (ModelTraceObservation::FamilyIncomplete(*cause), Vec::new())
        }
        Ok(TemporalOutcome::FamilyIncompleteShared(cause)) => (
            ModelTraceObservation::FamilyIncompleteShared(cause),
            Vec::new(),
        ),
        Ok(TemporalOutcome::Incomplete(record)) => return Err(ReplayRefusal::Stopped(record)),
        Ok(_) => (no_value(), Vec::new()),
        Err(
            refusal @ (fsl_eval::temporal::TemporalRefusal::NativeConstruction(_)
            | fsl_eval::temporal::TemporalRefusal::PopulationRefused { .. }),
        ) => return Err(ReplayRefusal::ObservedTemporalRefusal(refusal)),
        Err(fsl_eval::temporal::TemporalRefusal::Fault(_)) => {
            return Err(fault("temporal-evaluation"))
        }
        Err(_) => (no_value(), Vec::new()),
    })
}

/// FR-330 `TraceInput::Model`: the evaluation of a clause over a model-arm
/// behaviour supplied as a request, not as a counterexample to settle.
#[derive(Debug)]
pub struct ModelTraceRun {
    /// The written binding of the clause's `over` parameter (FSpec FR-364's
    /// `over_binding`), with the admitted member type, when the behaviour
    /// names an instance.
    pub bound_over: Option<filament_exact::ObjectReference>,
    /// The actual final state's canonical key, including an initial terminal state.
    pub terminal_state: fsl_eval::simulation::StateKey,
    /// The original package call failure, before the letter engine boundary.
    pub call_failure: Option<filament_eval::CallFailure>,
    /// The original exact-use projection failure, retained before letters drop.
    pub use_failure: Option<fsl_package_read::occurrence_source::UseSourceRefusal>,
    /// What the FR-329 (or FR-328, for a finite prefix) evaluator returned.
    pub outcome: Result<TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
    /// Evidence for the one logical activation requested by the caller.
    pub activation: Option<fsl_eval::temporal::ActivationObservation>,
    /// The decisive atom of a violation, found on the same evaluator.
    pub decisive: Option<fsl_eval::temporal::DecisiveSearch>,
    /// The state the decisive atom is evaluated over, when the run found one.
    pub observation: Option<DecisiveObservation>,
    /// The number of replayed positions, loop states included.
    pub positions: usize,
    /// The first position whose letters had no value, when the run read one:
    /// the steps reaching it and its site.
    pub undefined: Option<(Vec<crate::ModelStep>, UndefinedSite)>,
}

/// How `evaluate_model_trace` ended.
#[derive(Debug)]
pub enum ModelTraceEnd {
    /// The behaviour was re-executed and the clause evaluated.
    Evaluated(Box<ModelTraceRun>),
    /// An expansion stopped before the behaviour was replayed: the run
    /// completes no value (FR-203, FR-126).
    Stopped(ExpansionFailure),
}

/// FR-931 "Cross-evaluation" from a snapshot: the native valuation of every
/// (instance, behaviour) closed trace, in instance order then behaviour
/// order, and how the enumeration ended.
#[derive(Debug)]
pub struct BehaviourValuations {
    /// One valuation per trace.
    pub traces: Vec<crate::spine::ObservedValuation>,
    /// Whether every behaviour was read, or a stop or an expansion
    /// stopped the enumeration first.
    pub end: BehaviourValuationEnd,
}

/// How `behaviour_valuations` ended.
#[derive(Debug)]
pub enum BehaviourValuationEnd {
    /// Every behaviour of every instance was read.
    Complete,
    /// A cancel, deadline or bound stopped the enumeration; the traces read so
    /// far are kept.
    Halted(Box<fsl_foundation::stop_record::StopRecord>),
    /// An expansion stopped; the traces read so far are kept.
    Stopped(ExpansionFailure),
}

/// FR-128: refuse, before any step is re-executed, an `over_binding` that is
/// not an instance of the clause's `over` parameter, such as a universe key
/// no initial state admits. A payload with no binding is left to the reading
/// that needs one.
#[implements("FR-128-AC-17")]
pub(super) fn admitted_over(
    system: &ModelSystem<'_>,
    clause: &CheckedTemporalClause,
    binding: Option<&ModelInstance>,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let over = &clause.over().1;
    let (Some(binding), ValueType::Reference(_)) = (binding, over) else {
        return Ok(());
    };
    let instances = claim_instances_for_replay(system, over, ctx)?;
    if instances.as_slice().contains(binding) {
        return Ok(());
    }
    Err(refused(ModelTraceRefusal::OverBinding))
}

/// The non-empty instance set a recorded replay binding must name.
///
/// An empty claim cannot validate a recorded object binding. Preserve the
/// engine's simulation refusal; report empty instancing as an invalid binding.
pub(crate) fn claim_instances_for_replay(
    system: &ModelSystem<'_>,
    over: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<ClaimInstances, ReplayRefusal> {
    system
        .claim_instances(over, ctx.bounds(), ctx.builder())
        .map_err(|refusal| match refusal {
            NoClaimInstances::NotSimulated(refusal) => ReplayRefusal::not_simulated(refusal),
            NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance => {
                refused(ModelTraceRefusal::OverBinding)
            }
        })
}

/// FR-128 for `kind: UndefinedEvaluation` of an authored clause: read the
/// clause's letters over the replayed trace as FR-125 reads them (no
/// fairness is checked, ADR-018 UE-3, UE-5) and keep the first undefined
/// reading with the expression it names: the guarded activation's `when`
/// condition, a capture's initializer, or an atom. The evaluator reports
/// the position and cause; the letters record the locus.
#[implements("FSpec-FR-331-AC-87")]
fn undefined_letter<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    formula: &FormulaReplay<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<LetterRead, ReplayRefusal> {
    let mut letters = replayed_letters(system, payload, positions, formula.letters)?;

    let trace = match payload.lasso.as_ref() {
        Some(lasso) => letters.trace_of(lasso, payload.closure_loop().is_some(), positions.len()),
        None => TemporalTrace::Finite {
            len: position_of(positions.len()),
        },
    };
    let open = payload.lasso.is_none()
        && formula.clause.profile().is_bounded()
        && !ends_terminal(system, positions, ctx)?;
    let outcome = if open {
        evaluate_open_prefix(
            formula.clause,
            position_of(positions.len()),
            &mut letters,
            ctx,
        )
    } else {
        evaluate_with_enabledness(formula.clause, trace, &mut letters, ctx)
    };
    match outcome {
        Ok(TemporalOutcome::Undefined(undefined)) => {
            let Some((position, locus)) = letters.undefined.take() else {
                return Err(fault("an-undefined-letter-names-its-locus"));
            };
            if position != undefined.at.index() {
                return Err(fault("the-first-undefined-letter-is-the-evaluators"));
            }
            let position = usize::try_from(position)
                .map_err(|_| fault("an-undefined-position-is-a-position"))?;
            Ok(LetterRead::Read(Some(UndefinedLetter {
                position,
                locus,
                cause: undefined.cause,
            })))
        }
        Err(
            refusal @ (fsl_eval::temporal::TemporalRefusal::NativeConstruction(_)
            | fsl_eval::temporal::TemporalRefusal::PopulationRefused { .. }),
        ) => Err(ReplayRefusal::ObservedTemporalRefusal(refusal)),
        Err(fsl_eval::temporal::TemporalRefusal::Fault(_)) => Err(fault("temporal-evaluation")),
        Ok(TemporalOutcome::FamilyIncomplete(cause)) => Ok(LetterRead::Settled(
            ModelTraceObservation::FamilyIncomplete(*cause),
        )),
        Ok(TemporalOutcome::FamilyIncompleteShared(cause)) => Ok(LetterRead::Settled(
            ModelTraceObservation::FamilyIncompleteShared(cause),
        )),
        Ok(TemporalOutcome::Incomplete(record)) => Err(ReplayRefusal::Stopped(record)),
        Ok(TemporalOutcome::WindowLimitReached(_)) | Err(_) => Ok(LetterRead::NoValue),
        Ok(_) => Ok(LetterRead::Read(None)),
    }
}

/// Whether the last replayed state is terminal: no transition identity is
/// enabled at it (ADR-018 SM-4) and the instance bound left no `activate`
/// step of it unexpanded (ADR-027 AE-4).
fn ends_terminal<S: SubjectSystem>(
    system: &S,
    positions: &[Position<S::State>],
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ReplayRefusal> {
    Ok(match positions.last() {
        Some(position) => matches!(
            expand_bounded(system, &position.state, ctx)?,
            Ok((expansion, cut)) if expansion.successors.is_empty() && !cut.instances
        ),
        None => false,
    })
}

/// One step of a lasso's loop: where it starts, the transition identities
/// enabled there (FA-2) and the one it takes.
pub(super) struct LoopState<T = ModelTransition> {
    /// The step's position in the loop, from its entry.
    pub(super) position: usize,
    pub(super) enabled: Vec<T>,
    /// The identity the step takes; `None` for a closure stutter, which
    /// takes no transition and satisfies no constraint.
    pub(super) taken: Option<T>,
}

/// A lasso's loop steps with their enabled identities.
pub(super) type LoopStates<T> = Vec<LoopState<T>>;

/// The steps of the lasso's loop with the identities enabled at each state
/// they leave, read from the subject's own successor relation. The
/// terminal stutter step is outside every constraint and enables none
/// (SM-4), so a stutter loop has none. `None` when an expansion stops.
pub(super) fn loop_states_of<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    lasso: &Lasso,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<LoopStates<S::TransitionId>>, ReplayRefusal> {
    match loop_states_stopped(system, payload, positions, lasso, ctx)? {
        Ok(states) => Ok(Some(states)),
        Err(stop) => Err(native_construction(stop)),
    }
}

/// [`loop_states_of`], naming the stop an expansion returned.
#[allow(
    clippy::type_complexity,
    reason = "the loop states or the stop of an expansion, or a refusal"
)]
pub(super) fn loop_states_stopped<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    lasso: &Lasso,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<LoopStates<S::TransitionId>, ExpansionFailure>, ReplayRefusal> {
    let mut states = Vec::new();
    if lasso.terminal_stutter {
        return Ok(Ok(states));
    }
    if payload.closure_loop().is_some() {
        // The loop's one step stands at the prefix's last state and takes
        // nothing; its enabledness is the model's own there (FSpec FR-362).
        let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        let expansion = match expand(system, &last.state, ctx)? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop)),
        };
        states.push(LoopState {
            position: 0,
            enabled: expansion
                .successors
                .into_iter()
                .map(|(transition, _)| transition)
                .collect(),
            taken: None,
        });
        return Ok(Ok(states));
    }
    for (index, (position, step)) in positions
        .iter()
        .zip(&payload.prefix)
        .enumerate()
        .skip(lasso.entry)
    {
        let expansion = match expand(system, &position.state, ctx)? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop)),
        };
        states.push(LoopState {
            position: index - lasso.entry,
            enabled: expansion
                .successors
                .into_iter()
                .map(|(transition, _)| transition)
                .collect(),
            taken: Some(step.transition.clone()),
        });
    }
    Ok(Ok(states))
}

/// ADR-018 FA-3: the first constraint of the clause's fairness set that the
/// lasso's loop is unfair under. A `each` constraint is one constraint per
/// transition identity of its operation that the loop takes or enables; a
/// `whole` constraint is one over all of them.
#[implements("FR-131-AC-1", "FR-131-AC-2")]
pub(super) fn unfair_constraint(
    system: &ModelSystem<'_>,
    states: &[LoopState],
    lasso: &Lasso,
    fairness: &[FairnessConstraint],
) -> Result<Option<FairnessConstraint>, ReplayRefusal> {
    let mut numbered: BTreeMap<ModelTransition, Identity> = BTreeMap::new();
    let mut number = |transition: &ModelTransition| {
        let next = u64::try_from(numbered.len()).unwrap_or(u64::MAX);
        *numbered
            .entry(transition.clone())
            .or_insert_with(|| Identity::new(next))
    };
    let mut steps = Vec::new();
    if lasso.terminal_stutter {
        steps.push(LoopStep {
            enabled: Default::default(),
            label: EdgeLabel::Stutter,
        });
    }
    for state in states {
        let enabled: Vec<Identity> = state.enabled.iter().map(&mut number).collect();
        let label = match &state.taken {
            Some(taken) => EdgeLabel::Transition(number(taken)),
            None => EdgeLabel::Stutter,
        };
        steps.push(LoopStep {
            enabled: enabled.into_iter().collect(),
            label,
        });
    }
    // The constraints, each remembering the authored constraint it came from.
    let mut constraints = Vec::new();
    let mut authored = Vec::new();
    for constraint in fairness {
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| fault("a-recompiled-fairness-names-a-declared-operation"))?;
        let covered: Vec<Identity> = numbered
            .iter()
            .filter(|(transition, _)| transition.operation() == text)
            .map(|(_, identity)| *identity)
            .collect();
        match constraint.granularity() {
            FairnessGranularity::Whole => {
                constraints.push(enablement_constraint(constraint.kind(), covered));
                authored.push(constraint);
            }
            FairnessGranularity::Each => {
                for identity in covered {
                    constraints.push(enablement_constraint(constraint.kind(), [identity]));
                    authored.push(constraint);
                }
            }
        }
    }
    match check_loop(&steps, &constraints) {
        Ok(LassoFairness::Fair) => Ok(None),
        Ok(LassoFairness::Unfair { constraint }) => authored
            .get(constraint)
            .map(|constraint| Some((*constraint).clone()))
            .ok_or_else(|| fault("an-unfair-constraint-is-one-of-the-set")),
        Err(_) => Err(fault("a-lasso-loop-has-a-step")),
    }
}

/// FR-217: the first member of a protocol fairness set that the lasso's
/// loop is unfair under, over FR-212's classes (ADR-027 PA-1, PA-2).
#[implements("FR-217-AC-4", "FR-217-AC-7")]
pub(super) fn unfair_member<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    states: &[LoopState<ProtocolTransition>],
    lasso: &Lasso,
    fairness: &[ProtocolFairness],
) -> Result<Option<ProtocolFairness>, ReplayRefusal> {
    let mut numbered: BTreeMap<Vec<u8>, (Identity, ProtocolTransition)> = BTreeMap::new();
    for state in states {
        for transition in state.enabled.iter().chain(state.taken.as_ref()) {
            let key = system
                .transition_key(transition)
                .map_err(|_| fault("every-loop-transition-encodes"))?;
            let next = Identity::new(u64::try_from(numbered.len()).unwrap_or(u64::MAX));
            numbered.entry(key).or_insert((next, transition.clone()));
        }
    }
    let identity = |transition: &ProtocolTransition| {
        let key = system
            .transition_key(transition)
            .map_err(|_| fault("every-loop-transition-encodes"))?;
        numbered
            .get(&key)
            .map(|(identity, _)| *identity)
            .ok_or_else(|| fault("every-loop-transition-is-numbered"))
    };
    let mut steps = Vec::new();
    if lasso.terminal_stutter {
        steps.push(LoopStep::new([], EdgeLabel::Stutter));
    }
    for state in states {
        let enabled = state
            .enabled
            .iter()
            .map(identity)
            .collect::<Result<Vec<_>, _>>()?;
        let label = match &state.taken {
            Some(taken) => EdgeLabel::Transition(identity(taken)?),
            None => EdgeLabel::Stutter,
        };
        steps.push(LoopStep::new(enabled, label));
    }
    let transitions: Vec<ProtocolTransition> = numbered
        .values()
        .map(|(_, transition)| transition.clone())
        .collect();
    let (members, constraints): (Vec<usize>, Vec<Constraint>) =
        protocol_constraints(fairness, &transitions, identity)?
            .into_iter()
            .unzip();
    match check_loop(&steps, &constraints) {
        Ok(LassoFairness::Fair) => Ok(None),
        Ok(LassoFairness::Unfair { constraint }) => members
            .get(constraint)
            .and_then(|member| fairness.get(*member))
            .map(|member| Some(member.clone()))
            .ok_or_else(|| fault("an-unfair-constraint-is-one-of-the-set")),
        Err(_) => Err(fault("a-lasso-loop-has-a-step")),
    }
}

/// FR-133 (ADR-019 SV-6): for each operation of the model in canonical
/// order, the strong constraint that would exclude the lasso. An operation
/// enabled at some loop state and taken by no loop step is named `Whole`;
/// otherwise the first transition identity of it, in canonical transition
/// order, that is enabled at a loop state and taken by no loop step is named
/// `Each`. A terminal stutter loop, where nothing is enabled, gets none.
fn strong_hints(system: &ModelSystem<'_>, states: &[LoopState]) -> Vec<StrongFairnessHint> {
    let states: Vec<HintState<'_>> = states
        .iter()
        .map(|state| HintState {
            position: state.position,
            enabled: &state.enabled,
            taken: state.taken.as_ref(),
        })
        .collect();
    hints_of(system, &states)
}

/// One loop position as FR-133 reads it: the identities enabled there (or,
/// over time, during the delay that leaves it) and the one taken, `None`
/// for an idle tail's stutter.
pub(super) struct HintState<'s> {
    pub(super) position: usize,
    pub(super) enabled: &'s [ModelTransition],
    pub(super) taken: Option<&'s ModelTransition>,
}

/// [`strong_hints`] over `states`.
pub(super) fn hints_of(
    system: &ModelSystem<'_>,
    states: &[HintState<'_>],
) -> Vec<StrongFairnessHint> {
    let mut hints = Vec::new();
    for (declaring, name, text) in system.operations() {
        let of_operation = |transition: &ModelTransition| transition.operation() == text;
        let taken =
            |identity: &ModelTransition| states.iter().any(|state| state.taken == Some(identity));
        let first_enabled = |wanted: &dyn Fn(&ModelTransition) -> bool| {
            states
                .iter()
                .find(|state| state.enabled.iter().any(wanted))
                .map(|state| position_of(state.position))
        };
        let operation =
            filament_semantic_value::fairness::FairnessOperation::new(declaring, name.to_owned());
        let named = |granularity| {
            FairnessConstraint::new(FairnessKind::Strong, operation.clone(), granularity)
        };
        let whole = first_enabled(&of_operation).filter(|_| {
            !states
                .iter()
                .any(|state| state.taken.is_some_and(of_operation))
        });
        let (suggested, identity, position) = if let Some(position) = whole {
            (named(FairnessGranularity::Whole), None, position)
        } else {
            let never_taken = states
                .iter()
                .flat_map(|state| state.enabled)
                .filter(|transition| of_operation(transition) && !taken(transition))
                .min();
            let Some(identity) = never_taken else {
                continue;
            };
            let Some(position) = first_enabled(&|transition| transition == identity) else {
                continue;
            };
            (
                named(FairnessGranularity::Each),
                Some(identity.clone()),
                position,
            )
        };
        hints.push(StrongFairnessHint {
            suggested,
            identity,
            first_enabled_position: position,
        });
    }
    hints
}

#[implements("FR-1051-AC-43", "FR-259-AC-6", "FR-259-AC-7")]
pub(super) fn state_key_of<S: SubjectSystem>(
    system: &S,
    state: &S::State,
    ctx: &EvalContext<'_>,
) -> Result<fsl_eval::simulation::StateKey, ReplayRefusal> {
    SubjectSystem::canonical_state_key(system, state, ctx)
        .map_err(|error| state_key_refusal(ctx, error))
}

/// ADR-018 DL-5 and ADR-027 PX-2: the last replayed state enables no
/// transition identity and no declaration intends it, and its blocked
/// threads recompute equal to the payload's (none for a model subject).
fn deadlock<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    replayed: &[S::TransitionId],
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    let (expansion, cut) = match expand_bounded(system, &last.state, ctx)? {
        Ok(bounded) => bounded,
        Err(_) => return Ok(no_value()),
    };
    let class = match SubjectSystem::terminal_class(system, &last.state, &expansion, cut, ctx) {
        Ok(class) => class,
        Err(stop) if stop.is_internal_failure() => return Err(fault("terminal-predicate")),
        Err(_) => return Ok(no_value()),
    };
    if class == TerminalClass::Deadlocked {
        let steps: Vec<&S::TransitionId> = replayed.iter().collect();
        let blocked = match system.blocked(&last.state, &steps, ctx) {
            Ok(blocked) => blocked,
            Err(stop) if stop.is_internal_failure() => return Err(fault("blocked-threads")),
            Err(_) => return Ok(no_value()),
        };
        if blocked != payload.blocked {
            return Ok(disagrees(Category::Violation));
        }
    }
    Ok(match class {
        TerminalClass::Deadlocked => ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position: payload.trace_position(),
        },
        TerminalClass::Undefined { model, cause } => ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Undefined(UndefinedEvaluation {
                site: UndefinedSite {
                    position: position_of(positions.len() - 1),
                    state_key: last.state_key.clone(),
                    locus: UndefinedLocus::Terminal(model),
                    transition: None,
                    time: None,
                },
                cause,
            }),
            trace_position: payload.trace_position(),
        },
        TerminalClass::NotTerminal | TerminalClass::Intended => disagrees(Category::Success),
        TerminalClass::Undecided { .. } => no_value(),
    })
}

fn position_of(index: usize) -> u64 {
    u64::try_from(index).unwrap_or(u64::MAX)
}

/// What an item reads at a replayed position beside the state's constraint
/// and the contract conjunctions of its expansion (FR-128 "the order the
/// engine reads them").
enum ItemReads {
    /// The deadlock-freedom item: the `terminal when` predicate at a
    /// terminal state.
    Deadlock,
    /// An authored clause: its letter, read first at each position, and the
    /// first undefined reading of it, when it has one.
    Authored(Option<UndefinedLetter>),
}

/// The first undefined reading of an authored clause's letters over the
/// replayed positions (FR-337 "Capture observation": the `when` condition,
/// the captures, then the atoms in clause-node order).
struct UndefinedLetter {
    position: usize,
    locus: UndefinedLocus,
    cause: UndefinedCause,
}

/// The result of reading an authored clause's letters over the replayed
/// positions.
enum LetterRead {
    /// The letters were read: the first undefined reading, if any.
    Read(Option<UndefinedLetter>),
    /// The read completed no value (a stop interrupted the read or the evaluator
    /// refused).
    NoValue,
    /// A native semantic stop, forwarded without reducing it to no-value.
    Settled(ModelTraceObservation),
}

/// ADR-018 UE-5 and UE-6: the first replayed position at which an
/// expression of the item is undefined must be the payload's `where`, at its
/// locus, with its cause. At one position an authored clause's letter is
/// read first, then the state constraint, then the contract conjunctions of
/// the expansion; the
/// deadlock-freedom item reads the contract conjunctions, then the
/// `terminal when` predicate at a terminal state.
fn undefined<S: SubjectSystem>(
    system: &S,
    constraints: &dyn Constraints<S::State>,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    claimed: &UndefinedEvaluation,
    reads: &ItemReads,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceObservation, ReplayRefusal> {
    // ADR-021 SC-2, EI-7: a counterexample of an undefined state constraint
    // names it, and replay re-evaluates it at each position, where the
    // engine reads it: when the state is reached, before it is expanded.
    let constraint = match &claimed.site.locus {
        UndefinedLocus::Constraint(name) => Some(name.as_str()),
        UndefinedLocus::Atom(_)
        | UndefinedLocus::Activation
        | UndefinedLocus::Capture(_)
        | UndefinedLocus::Contract(_)
        | UndefinedLocus::Terminal(_)
        | UndefinedLocus::Invariant(_)
        | UndefinedLocus::Protocol(_)
        | UndefinedLocus::Mapping { .. }
        | UndefinedLocus::ClaimPredicate(_)
        | UndefinedLocus::FractionValue => None,
    };
    if constraint.is_some_and(|name| !constraints.has_constraint(name)) {
        return Ok(disagrees(Category::Success));
    }
    Ok(
        match first_undefined(system, constraints, positions, reads, constraint, ctx)? {
            FirstUndefined::Found(found) if found == *claimed => {
                ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Undefined(found),
                    trace_position: payload.trace_position(),
                }
            }
            FirstUndefined::Found(_) => disagrees(Category::Violation),
            FirstUndefined::Settled(settlement) => settlement,
            FirstUndefined::None => disagrees(Category::Success),
        },
    )
}

/// What the search for a replayed behaviour's first undefined evaluation
/// found.
enum FirstUndefined {
    /// The evaluation, at its position, locus and cause.
    Found(UndefinedEvaluation),
    /// A stop or an incomplete family ended the search with this settlement.
    Settled(ModelTraceObservation),
    /// No position evaluates undefined.
    None,
}

/// The first undefined evaluation of the replayed `positions`, in the order
/// the engine reads them: an authored clause's letter, then `constraint`
/// where the item names one, then the expansion's contract and protocol
/// findings, and for a deadlock-freedom item the terminal predicate.
fn first_undefined<S: SubjectSystem>(
    system: &S,
    constraints: &dyn Constraints<S::State>,
    positions: &[Position<S::State>],
    reads: &ItemReads,
    constraint: Option<&str>,
    ctx: &mut EvalContext<'_>,
) -> Result<FirstUndefined, ReplayRefusal> {
    for (index, position) in positions.iter().enumerate() {
        let site = |locus, transition| UndefinedSite {
            position: position_of(index),
            state_key: position.state_key.clone(),
            locus,
            transition,
            time: None,
        };
        // An authored clause's letter is read first at a position, and the
        // state constraint only where the letter is defined (the engine's
        // order, FR-128).
        if let ItemReads::Authored(Some(letter)) = reads {
            if letter.position == index {
                return Ok(FirstUndefined::Found(UndefinedEvaluation {
                    site: site(letter.locus.clone(), None),
                    cause: letter.cause.clone(),
                }));
            }
        }
        if let Some(name) = constraint {
            match constraints.constraint_value(&position.state, name, ctx) {
                Ok(ConstraintValue::Undefined { cause, .. }) => {
                    return Ok(FirstUndefined::Found(UndefinedEvaluation {
                        site: site(UndefinedLocus::Constraint(name.to_owned()), None),
                        cause,
                    }));
                }
                Ok(ConstraintValue::Holds | ConstraintValue::Boundary) => {}
                Ok(ConstraintValue::FamilyIncomplete(cause)) => {
                    return Ok(FirstUndefined::Settled(
                        ModelTraceObservation::FamilyIncomplete(*cause),
                    ));
                }
                Err(stop) if stop.is_internal_failure() => return Err(fault("state-constraint")),
                Err(stop) => return Err(native_construction(stop)),
            }
        }
        let (expansion, cut) = match expand_bounded(system, &position.state, ctx)? {
            Ok(bounded) => bounded,
            Err(stop) => return Err(native_construction(stop)),
        };
        let found = if let Some((locus, guard_of, cause)) =
            undefined::first_undefined(&expansion.findings)
        {
            Some(UndefinedEvaluation {
                site: site(locus, guard_of),
                cause,
            })
        } else if matches!(reads, ItemReads::Deadlock) {
            match SubjectSystem::terminal_class(system, &position.state, &expansion, cut, ctx) {
                Ok(TerminalClass::Undefined { model, cause }) => Some(UndefinedEvaluation {
                    site: site(UndefinedLocus::Terminal(model), None),
                    cause,
                }),
                Ok(_) => None,
                Err(stop) if stop.is_internal_failure() => return Err(fault("terminal-predicate")),
                Err(stop) => return Err(native_construction(stop)),
            }
        } else {
            None
        };
        if let Some(found) = found {
            return Ok(FirstUndefined::Found(found));
        }
    }
    Ok(FirstUndefined::None)
}

/// FR-158's state constraints of a replayed subject (ADR-021 SC-2).
trait Constraints<State> {
    fn has_constraint(&self, name: &str) -> bool;

    fn constraint_value(
        &self,
        state: &State,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure>;
}

impl Constraints<ModelSimState> for ModelSystem<'_> {
    fn has_constraint(&self, name: &str) -> bool {
        ModelSystem::has_constraint(self, name)
    }

    fn constraint_value(
        &self,
        state: &ModelSimState,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        ModelSystem::constraint_value(self, state, name, ctx)
    }
}

/// A protocol subject's run takes no state constraint.
struct NoConstraints;

impl<State> Constraints<State> for NoConstraints {
    fn has_constraint(&self, _name: &str) -> bool {
        false
    }

    fn constraint_value(
        &self,
        _state: &State,
        _name: &str,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<ConstraintValue, ExpansionFailure> {
        Ok(ConstraintValue::Holds)
    }
}

#[cfg(test)]
mod automaton_refusal_tests {
    use crate::model_check::replay::ModelTraceRefusal;
    use fsl_eval::automaton::AutomatonError;
    use fsl_foundation::diagnostic::Code;

    #[test]
    fn typed_automaton_failures_keep_their_refusal_classification() {
        let limit = ModelTraceRefusal::Automaton(AutomatonError::KeyEncodingLimit { limit: 7 });
        assert_eq!(limit.code(), Code::ResourceExhausted);
        assert_eq!(limit.cause(), "insufficient-next-charge");

        let invariant = ModelTraceRefusal::Automaton(AutomatonError::Invariant {
            invariant: "property-automaton-key-canonical-encoding",
        });
        assert_eq!(invariant.code(), Code::RuntimeInvariant);
        assert_eq!(invariant.cause(), "established-invariant-broken");
    }
}

#[cfg(test)]
mod closure_alphabet_tests {
    use super::*;
    use fsl_eval::simulation::StateKey;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn payload(sites: &[StepSite]) -> TemporalCounterexample {
        TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::Formula,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: sites
                .iter()
                .map(|site| ClosureStutter {
                    site: *site,
                    post_state: StateKey::from_canonical_bytes(Vec::new()),
                    delay: Some(fixture_rational(0, 1)),
                })
                .collect(),
        }
    }

    /// FR-128-AC-11: a subject with no closure alphabet (timed, task-derived,
    /// hybrid, protocol, invariant, derived or refinement) refuses a listed
    /// closure step at that step's `/transition/type`, whatever its
    /// placement or its `delay`, and names the first step in wire order.
    #[trace("TC-523", "FR-128-AC-11")]
    #[test]
    fn a_subject_without_the_closure_alphabet_refuses_the_step_at_its_type() {
        for (sites, pointer) in [
            (vec![StepSite::Prefix(2)], "/prefix/2/transition/type"),
            (vec![StepSite::Loop(0)], "/loop/0/transition/type"),
            (
                vec![StepSite::Prefix(0), StepSite::Loop(0)],
                "/prefix/0/transition/type",
            ),
        ] {
            let Err(ReplayRefusal::ModelTrace(refusal)) = refuse_closure_alphabet(&payload(&sites))
            else {
                panic!("{sites:?}: a closure step has no place in this alphabet");
            };
            assert_eq!(
                *refusal,
                ModelTraceRefusal::ClosureStutter {
                    pointer: pointer.to_owned(),
                    rule: ClosureRule::Alphabet,
                }
            );
            assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
            assert_eq!(refusal.cause(), "invalid-value");
        }
        assert!(refuse_closure_alphabet(&payload(&[])).is_ok());
    }
}

#[cfg(test)]
pub(crate) mod ordinary_item_number_tests;

/// The replay refusal of a kernel `stop`: a value limit, cancellation or
/// deadline is the route's portable stop record; a semantic or physical stop
/// is carried unchanged. A stop is never read as a verdict.
pub fn stop_refusal(ctx: &EvalContext<'_>, stop: Stop) -> ReplayRefusal {
    if matches!(stop, Stop::Semantic(_) | Stop::Physical(_)) {
        return ReplayRefusal::ValueMaterialization(stop);
    }
    match ctx.portable_stop(stop, None) {
        Ok(record) => ReplayRefusal::Stopped(record),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            ReplayRefusal::ValueMaterialization(stop)
        }
    }
}

pub(super) fn reserve_scratch(
    ctx: &EvalContext<'_>,
    held: &mut filament_exact::StorageLease,
    bytes: usize,
) -> Result<(), ReplayRefusal> {
    ctx.bounds()
        .poll()
        .map_err(|stop| stop_refusal(ctx, stop))?;
    let requested = held
        .bytes()
        .checked_add(filament_exact::length_amount(bytes))
        .ok_or(ReplayRefusal::ReplayMaterializationReservationSizeOverflow)?;
    held.resize(requested)
        .map_err(|stop| stop_refusal(ctx, stop))
}

/// The occurrence origin `role`/`ordinal`, retained under the route.
fn occurrence_origin(
    role: &str,
    ordinal: u64,
    ctx: &EvalContext<'_>,
) -> Result<filament_exact::Origin, ReplayRefusal> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let role = filament_exact::Role::construct(role.to_owned(), bounds, storage)
        .map_err(|stop| stop_refusal(ctx, stop))?;
    Ok(filament_exact::Origin::construct(role, ordinal))
}

/// Construct the selected model's root key under the route's bounds.
fn model_root(
    selection: &filament_checked::model::domain_package::DomainPackageRef,
    ctx: &EvalContext<'_>,
) -> Result<NodeKey, ReplayRefusal> {
    fsl_semantics::check::model_root_key(selection, ctx.bounds(), ctx.builder())
        .map_err(|stop| stop_refusal(ctx, stop))
}

/// The refusal of a clause whose package form was not built: a pending fact
/// names its node, a stop of the read is carried, and any other failure is
/// the unknown clause.
fn pending_clause_refusal(
    refusal: fsl_eval::simulation::model::PendingClauseForm,
    clause_node: &NodeKey,
    ctx: &EvalContext<'_>,
) -> ReplayRefusal {
    if let Some((fact, node)) = refusal.pending_fact() {
        return refused(ModelTraceRefusal::PendingClauseForm {
            clause_node: clause_node.clone(),
            fact,
            node: node.clone(),
        });
    }
    match refusal {
        fsl_eval::simulation::model::PendingClauseForm::Read(
            fsl_package_read::BareClauseRefusal::Stopped(stop),
        ) => stop_refusal(ctx, stop),
        _ => refused(ModelTraceRefusal::UnknownTemporalClause {
            clause_node: clause_node.clone(),
        }),
    }
}

/// The replay refusal of a state key that was not built: a state with no
/// admitted encoding is refused, and a kernel stop is carried.
pub(crate) fn state_key_refusal(
    ctx: &EvalContext<'_>,
    error: fsl_eval::simulation::StateKeyError,
) -> ReplayRefusal {
    match error {
        fsl_eval::simulation::StateKeyError::Encoding(original) => {
            refused(ModelTraceRefusal::Encoding(original))
        }
        fsl_eval::simulation::StateKeyError::Stopped(stop) => {
            ReplayRefusal::Stopped(Box::new(stop))
        }
        fsl_eval::simulation::StateKeyError::NotAStop(failure) => {
            ReplayRefusal::NativeExpansion(crate::state_key_failure(failure))
        }
    }
}

/// A context over `ctx`'s bounds whose storage bounds are what `ctx` has
/// left, for the calls a hyper product makes its caller supply while it holds
/// `ctx` itself. fsl-eval's products keep the route's context for their own
/// evaluations and their `TransitionSystem` methods ignore the one passed, so
/// the probe carries only those ignored arguments and the replay's own
/// state-key encodings. Its cancellation and value limits are `ctx`'s.
pub(crate) fn product_probe<'b>(ctx: &EvalContext<'b>) -> EvalContext<'b> {
    let left =
        |budget: &filament_exact::StorageBudget| budget.bound().saturating_sub(budget.live());
    EvalContext::route_root(
        ctx.bounds(),
        filament_eval::StorageLimits {
            pending_bytes: left(ctx.pending()),
            builder_bytes: left(ctx.builder()),
        },
        fsl_replay_spine::route::STORAGE_SETTINGS,
    )
}
