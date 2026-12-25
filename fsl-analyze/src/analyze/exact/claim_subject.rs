// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own reading of a probabilistic claim's subject: its
//! request-item identity, its `over` binding and its bounded formula
//! monitor's context (FR-1051 P-5). The checker derives each of these with
//! its own code; the two share only the data types (`ObligationIdentity`,
//! `ClaimBinding`, `StateContext`).

use filament_exact::ObjectReference;
use fsl_engine_probabilistic::exact_probabilistic::{Fail, ItemExec};
use fsl_eval::automaton::{ContextActivation, ContextBinding, ContextRoot, StateContext};
use fsl_eval::simulation::model::{ModelSystem, NoClaimInstances};
use fsl_eval::simulation::NotSimulated;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay::{ClaimBinding, ExactProbabilityGraphError};
use ix_trace_rs::implements;

pub(super) enum ClaimSubjectError {
    Graph(ExactProbabilityGraphError),
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
    Kernel(Box<filament_exact::Stop>),
}

impl From<ExactProbabilityGraphError> for ClaimSubjectError {
    fn from(error: ExactProbabilityGraphError) -> Self {
        Self::Graph(error)
    }
}

#[cfg(test)]
use crate::engine_kernel::claim_identity::claim_identity;

/// Preserve the active source or package value owners when writing evidence.
#[implements("FR-940-AC-39")]
pub(super) fn value_schema<'a>(
    input: &fsl_eval::simulation::model::ModelCheckInput<'a>,
) -> fsl_replay::ProbabilisticValueSchema<'a> {
    let schema =
        fsl_replay::ProbabilisticValueSchema::new(input.types, input.variant_types, input.enums);
    match input.enum_members {
        Some(members) => schema.with_enum_members(members),
        None => schema,
    }
}

test_support_public!(pub(crate),
/// The one instance a claim's `over` parameter binds in `system`, or `None`
/// for a claim with no `over`.
///
/// # Errors
/// `NoInitialState` or `NoInstance` for the instancing outcomes;
/// `UnsupportedBinding` for a non-reference parameter or several instances;
/// `ConflictingIdentity`,
/// `RequiresBound`, `ExtentLimit` or `ExpansionRefused` when the instances
/// cannot be listed or referenced.
#[implements("FR-125-AC-9")]
fn claim_binding(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> Result<Option<ClaimBinding>, ClaimSubjectError> {
    let mut bindings = claim_bindings(system, claim, exec)?;
    match bindings.len() {
        0 => Ok(None),
        1 => Ok(bindings.pop()),
        _ => Err(ExactProbabilityGraphError::UnsupportedBinding.into()),
    }
}
);

/// Every admitted instance for unconditional exact product graph routes.
/// Conditional quantile routes keep using [`claim_binding`] and its
/// single-binding contract.
#[implements("FR-196-AC-10", "FR-196-AC-15", "FR-203-AC-23", "FR-203-AC-27")]
pub(super) fn claim_bindings(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &ItemExec<'_>,
) -> Result<Vec<ClaimBinding>, ClaimSubjectError> {
    let Some(over) = &claim.over() else {
        return Ok(Vec::new());
    };
    let filament_exact::ValueType::Reference(object) = over.1 else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding.into());
    };
    let listed = system
        .claim_instances(over.1, exec.bounds(), exec.storage())
        // A stop keeps its record: it is never a refused expansion.
        .map_err(|refusal| match stop_of(refusal) {
            Err(record) => ClaimSubjectError::Stopped(record),
            Ok(refusal) => ClaimSubjectError::from(match refusal {
                NoClaimInstances::NotSimulated(NotSimulated::RequiresBound(_)) => {
                    ExactProbabilityGraphError::RequiresBound
                }
                NoClaimInstances::NotSimulated(NotSimulated::Extent(
                    fsl_semantics::family::ClassifyFailure::Limit(_),
                )) => ExactProbabilityGraphError::ExtentLimit,
                NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(_)) => {
                    ExactProbabilityGraphError::ConflictingIdentity
                }
                NoClaimInstances::NotSimulated(_) => ExactProbabilityGraphError::ExpansionRefused,
                NoClaimInstances::NoInitialState => ExactProbabilityGraphError::NoInitialState,
                NoClaimInstances::NoInstance => ExactProbabilityGraphError::NoInstance,
            }),
        })?;
    listed
        .as_slice()
        .iter()
        .map(|instance| {
            let reference = system
                .written_reference(object.clone(), instance, exec.bounds(), exec.storage())
                .map_err(|record| ClaimSubjectError::Stopped(Box::new(record)))?
                .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
            Ok(ClaimBinding {
                instance: instance.clone(),
                reference,
            })
        })
        .collect()
}

/// The stop `refusal` carries, or `refusal` itself when it is not a stop.
fn stop_of(refusal: NoClaimInstances) -> Result<NoClaimInstances, Box<StopRecord>> {
    let NoClaimInstances::NotSimulated(refusal) = refusal else {
        return Ok(refusal);
    };
    let refusal = match refusal {
        NotSimulated::Extent(fsl_semantics::family::ClassifyFailure::Stopped(stop)) => {
            NotSimulated::from(stop)
        }
        other => other,
    };
    match refusal {
        NotSimulated::Stopped(record) => Err(Box::new(record)),
        other => Ok(NoClaimInstances::NotSimulated(other)),
    }
}

/// The workload a claim's scheduler names in `system`, or `None` for every
/// scheduler.
///
/// # Errors
/// `UnsupportedClaimForm` when the named workload is not declared on the
/// claim's model.
pub(super) fn claim_workload<'a>(
    system: &ModelSystem<'a>,
    claim: fsl_replay::ClaimRef<'_>,
) -> Result<Option<&'a filament_checked::model::task::Workload>, ExactProbabilityGraphError> {
    match &claim.scheduler() {
        filament_checked::model::probabilistic::ProbScheduler::Every => Ok(None),
        filament_checked::model::probabilistic::ProbScheduler::Workload(name) => system
            .input()
            .source_probabilistic
            .and_then(|model| model.workload(name))
            .filter(|workload| claim.subject().owns_workload(workload))
            .map(Some)
            .ok_or(ExactProbabilityGraphError::UnsupportedClaimForm),
    }
}

/// Resolve a source workload to its field-for-field evaluator projection.
pub(super) fn evaluator_workload<'a>(
    system: &ModelSystem<'a>,
    source: &filament_checked::model::task::Workload,
) -> Option<&'a filament_checked::model::task::Workload> {
    system
        .input()
        .probabilistic
        .workload(source.name())
        .filter(|workload| workload.model() == source.model())
}

test_support_public!(pub(super),
/// FR-338's monitor context for the claim read under `binding`: the claim
/// occurrence as root, its temporal profile, origin activation, and the
/// `over` parameter bound to the instance's key.
///
/// # Errors
/// `ClaimNotBound` for a claim with no occurrence, temporal profile or
/// parameter node; `UnsupportedBinding` when `binding` and `over` disagree.
fn monitor_context(
    claim: fsl_replay::ClaimRef<'_>,
    binding: Option<&ObjectReference>,
) -> Result<StateContext, ExactProbabilityGraphError> {
    let profile = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let occurrence = claim
        .claim().occurrence()
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let binding = match (&claim.over(), binding) {
        (None, None) => Vec::new(),
        (Some(over), Some(reference)) => {
            let parameter = over
                .2
                .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
            vec![ContextBinding::instance(
                parameter.clone(),
                reference.object().as_str(),
            )]
        }
        _ => return Err(ExactProbabilityGraphError::UnsupportedBinding),
    };
    Ok(StateContext {
        root: ContextRoot::Clause(occurrence.clone()),
        profile,
        activation: ContextActivation::Origin,
        binding,
    })
}
);

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    /// The checked `Link` package with one claim `over (m: M::Msg)`, written
    /// as the first probabilistic claim of its source.
    fn link() -> fsl_replay::spine::CheckedUnit {
        use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};
        let model = include_bytes!(
            "../../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
        );
        let root = crate::test_context::TestRoot::new();
        let context = root.exec();
        let packages = fsl_model_intake::package_input(
            [model.as_slice()],
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let text = format!(
            "{}\nprobabilistic Likely using ev on M over (m: M::Msg) under Even on origin \
             {{ probability >= 0.9 [ eventually[0,2] holds(m.delivered) ] }}",
            include_str!("../../../../tools/fsl-probability-check/tests/fixtures/link.native")
                .replace(
                    "profile inf = \"filament.temporal.infinite-trace/v1\";",
                    "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
                 profile ev = \"filament.temporal.event-position.false-extension/v1\";"
                )
        );
        let source = fsl_foundation::SourceIdentity::new("test", "claim-subject");
        let cancel = filament_exact::Cancel::new();
        let spine = SpineLimits::default();
        let parsed = parse(
            &ParseRequest {
                source: &source,
                path: "claim-subject.native",
                bytes: text.as_bytes(),
            },
            spine.source,
            &cancel,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        let models = select(
            &parsed,
            &packages,
            spine.model,
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value();
        check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "claim-subject".to_owned(),
                &models,
                &DependencyInput::default(),
                spine,
                context.bounds(),
                context.builder(),
            ),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
        .into_value()
    }

    fn make_reference(key: &str) -> ObjectReference {
        let root = crate::test_context::TestRoot::new();
        let context = root.exec();
        let object = filament_exact::ObjectId::construct(
            key.to_owned(),
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        ObjectReference::construct(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            object,
            context.bounds(),
            context.builder(),
        )
        .unwrap_or_else(|error| std::panic::panic_any(error))
    }

    #[test]
    fn identity_is_the_occurrence_node_no_model_and_its_ordinal() {
        let checked = link();
        let claims = crate::test_claims::claim_refs(checked.package().checker_record());
        let [claim] = claims.as_slice() else {
            panic!("one probabilistic claim");
        };
        let claim = *claim;
        let occurrence = claim.claim().occurrence().expect("an assembled claim");
        let identity = claim_identity(claim).expect("an identity");
        assert_eq!(identity.node(), occurrence.node());
        assert_eq!(identity.model(), None);
        assert_eq!(identity.ordinal(), 0);
    }

    #[test]
    fn monitor_context_binds_the_over_parameter_to_the_instance_key() {
        let checked = link();
        let claims = crate::test_claims::claim_refs(checked.package().checker_record());
        let [claim] = claims.as_slice() else {
            panic!("one probabilistic claim");
        };
        let claim = *claim;
        let bound = make_reference("m1");
        let context = monitor_context(claim, Some(&bound)).expect("a context");
        let parameter = claim
            .over()
            .and_then(|over| over.2)
            .expect("the over parameter node")
            .clone();
        let expected = StateContext {
            root: ContextRoot::Clause(claim.claim().occurrence().expect("an occurrence").clone()),
            profile: fsl_semantics::check::temporal_profile_from_identity(
                claim.profile().identity(),
            )
            .expect("a temporal profile"),
            activation: ContextActivation::Origin,
            binding: vec![ContextBinding::instance(parameter, "m1")],
        };
        assert_eq!(format!("{context:?}"), format!("{expected:?}"));
        assert!(matches!(
            monitor_context(claim, None),
            Err(ExactProbabilityGraphError::UnsupportedBinding)
        ));
    }

    #[trace("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
    #[test]
    fn unsupported_graph_refusals_name_the_claim_form_and_occurrence() {
        let checked = link();
        let claim_list = crate::test_claims::claim_refs(checked.package().checker_record());
        let [claim] = claim_list.as_slice() else {
            panic!("one probabilistic claim");
        };
        let claim = *claim;
        let occurrence = claim.claim().occurrence().expect("an assembled claim");
        let locus = fsl_replay::claim_locus_wire(occurrence).expect("a wire locus");
        let limits = crate::exact_probabilistic::ExactProbLimits::default();
        let cancel = filament_exact::Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let errors = [
            (ExactProbabilityGraphError::Cycle, "cycle-product"),
            (
                ExactProbabilityGraphError::UnsupportedDraw,
                "multi-state-draw",
            ),
            (
                ExactProbabilityGraphError::UnsupportedBinding,
                "over-binding",
            ),
            (
                ExactProbabilityGraphError::UnsupportedClaimForm,
                "probability",
            ),
        ];
        for (error, form) in errors {
            let subject = super::super::SubjectLimits {
                expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
                meter: exec.bounds().limits(),
            };
            let report =
                super::super::graph_failure_at_claim(error, &limits, subject, Some(claim), &exec);
            let super::super::EngineReport::Refused(super::super::Refusal::UnsupportedWithDetail(
                code,
                detail,
            )) = report
            else {
                panic!("expected a typed unsupported refusal");
            };
            assert_eq!(code, super::super::NOT_YET);
            assert_eq!(detail["claim"], claim.name());
            assert_eq!(detail["form"], form);
            assert_eq!(detail["locus"], locus);
        }
    }

    #[trace("FR-203-AC-22")]
    #[test]
    fn bounded_monitor_translation_refusal_names_the_claim_form_and_occurrence() {
        let checked = link();
        let claim_list = crate::test_claims::claim_refs(checked.package().checker_record());
        let [claim] = claim_list.as_slice() else {
            panic!("one probabilistic claim");
        };
        let claim = *claim;
        let occurrence = claim.claim().occurrence().expect("an assembled claim");
        let locus = fsl_replay::claim_locus_wire(occurrence).expect("a wire locus");
        let root = crate::test_context::TestRoot::new();
        let context = root.exec();
        let subject = super::super::SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: context.bounds().limits(),
        };
        let exec = ItemExec::new(context, u64::MAX);
        let report = super::super::bounded_monitor_failure(
            fsl_eval::automaton::QualifiedBoundedError::Translation(
                fsl_eval::automaton::TranslationRefusal::NotTranslated(
                    fsl_eval::automaton::NotTranslated,
                ),
            ),
            subject,
            claim,
            &exec,
        );
        let super::super::EngineReport::Refused(super::super::Refusal::UnsupportedWithDetail(
            code,
            detail,
        )) = report
        else {
            panic!("expected an unsupported translation refusal");
        };
        assert_eq!(code, super::super::NOT_YET);
        assert_eq!(detail["claim"], claim.name());
        assert_eq!(detail["form"], "probability");
        assert_eq!(detail["locus"], locus);
    }
}
