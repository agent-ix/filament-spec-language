// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own reading of a probabilistic claim's subject: its
//! request-item identity, its `over` binding and its bounded formula
//! monitor's context (FR-1051 P-5). The checker derives each of these with
//! its own code; the two share only the data types (`ObligationIdentity`,
//! `ClaimBinding`, `StateContext`).

use filament_exact::ObjectReference;
use fsl_eval::automaton::{ContextActivation, ContextBinding, ContextRoot, StateContext};
use fsl_eval::simulation::model::{ModelSystem, NoClaimInstances};
use fsl_eval::simulation::NotSimulated;
use fsl_package::ObligationIdentity;
use fsl_replay::{ClaimBinding, ExactProbabilityGraphError};
use fsl_semantics::check::CheckedProbabilisticClaim;
use ix_trace_rs::implements;

/// The claim's request-item identity: its occurrence node, no model, and its
/// occurrence ordinal, which must fit a `u32`.
///
/// # Errors
/// `ClaimNotBound` for an unassembled claim; `ClaimIdentity` with
/// `ClaimOrdinalOutOfRange` for an ordinal past `u32::MAX`.
#[implements("FR-201-AC-87")]
pub fn claim_identity(
    claim: &CheckedProbabilisticClaim,
) -> Result<ObligationIdentity, ExactProbabilityGraphError> {
    let occurrence = claim
        .occurrence()
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let ordinal = occurrence.origin().ordinal();
    let ordinal = u32::try_from(ordinal).map_err(|_| {
        ExactProbabilityGraphError::ClaimIdentity(
            fsl_package::ObligationIdentityError::ClaimOrdinalOutOfRange { ordinal },
        )
    })?;
    Ok(ObligationIdentity::new(
        occurrence.node().clone(),
        None,
        ordinal,
    ))
}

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
pub fn claim_binding(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Result<Option<ClaimBinding>, ExactProbabilityGraphError> {
    let Some(over) = &claim.over else {
        return Ok(None);
    };
    let filament_exact::ValueType::Reference(object) = &over.value_type else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding);
    };
    let listed = system
        .claim_instances(&over.value_type)
        .map_err(|refusal| match refusal {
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
        })?;
    let [instance] = listed.as_slice() else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding);
    };
    let reference = system
        .written_reference(object.clone(), instance)
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
    Ok(Some(ClaimBinding {
        instance: instance.clone(),
        reference,
    }))
}

/// The `over` binding associated with one exact product initial root.
///
/// Timed products can carry one root per population member. A selected root
/// is used only for witness replay and legacy record metadata; the checker
/// validates the certificate at every root independently.
#[implements("FR-125-AC-9", "FR-204-AC-19")]
pub(super) fn claim_binding_at_initial(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    product: &crate::exact_probabilistic::ProbProduct,
    start: crate::exact_probabilistic::ProbStateId,
) -> Result<Option<ClaimBinding>, ExactProbabilityGraphError> {
    let Some(over) = &claim.over else {
        return Ok(None);
    };
    let filament_exact::ValueType::Reference(object) = &over.value_type else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding);
    };
    let Some((_, Some(instance), _)) = product.initial.iter().find(|(_, _, state)| *state == start)
    else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding);
    };
    let reference = system
        .written_reference(object.clone(), instance)
        .map_err(|_| ExactProbabilityGraphError::ExpansionRefused)?;
    Ok(Some(ClaimBinding {
        instance: instance.clone(),
        reference,
    }))
}

/// The workload a claim's scheduler names in `system`, or `None` for every
/// scheduler.
///
/// # Errors
/// `UnsupportedClaimForm` when the named workload is not declared on the
/// claim's model.
pub(super) fn claim_workload<'a>(
    system: &ModelSystem<'a>,
    claim: &CheckedProbabilisticClaim,
) -> Result<Option<&'a fsl_semantics::check::Workload>, ExactProbabilityGraphError> {
    match &claim.scheduler {
        fsl_semantics::check::ProbScheduler::Every => Ok(None),
        fsl_semantics::check::ProbScheduler::Workload(name) => system
            .input()
            .source_probabilistic
            .and_then(|model| model.workload(name))
            .filter(|workload| claim.subject.owns_workload(workload))
            .map(Some)
            .ok_or(ExactProbabilityGraphError::UnsupportedClaimForm),
    }
}

/// Resolve a source workload to its field-for-field evaluator projection.
pub(super) fn evaluator_workload<'a>(
    system: &ModelSystem<'a>,
    source: &fsl_semantics::check::Workload,
) -> Option<&'a filament_checked::model::task::Workload> {
    system
        .input()
        .probabilistic
        .workload(source.name())
        .filter(|workload| workload.model() == source.model())
}

/// FR-338's monitor context for the claim read under `binding`: the claim
/// occurrence as root, its temporal profile, origin activation, and the
/// `over` parameter bound to the instance's key.
///
/// # Errors
/// `ClaimNotBound` for a claim with no occurrence, temporal profile or
/// parameter node; `UnsupportedBinding` when `binding` and `over` disagree.
pub fn monitor_context(
    claim: &CheckedProbabilisticClaim,
    binding: Option<&ObjectReference>,
) -> Result<StateContext, ExactProbabilityGraphError> {
    let profile = fsl_semantics::check::TemporalProfile::from_identity(claim.profile.identity())
        .map(fsl_semantics::evaluator::temporal_profile)
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let occurrence = claim
        .occurrence()
        .ok_or(ExactProbabilityGraphError::ClaimNotBound)?;
    let binding = match (&claim.over, binding) {
        (None, None) => Vec::new(),
        (Some(over), Some(reference)) => {
            let parameter = over
                .node()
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

#[cfg(test)]
mod tests {
    use super::*;
    /// The checked `Link` package with one claim `over (m: M::Msg)`, written
    /// as the first probabilistic claim of its source.
    fn link() -> fsl_replay::spine::CheckedUnit {
        use fsl_replay::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};
        let model = include_bytes!(
            "../../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json"
        );
        let packages = fsl_semantics::model::intake::package_input([model.as_slice()])
            .expect("the Link model admits");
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
        .expect("the Link claim parses")
        .into_value();
        let models = select(&parsed, &packages, spine.model, &cancel)
            .expect("the Link model is selected")
            .into_value();
        check(
            &parsed,
            "claim-subject".to_owned(),
            &models,
            &DependencyInput::default(),
            spine,
            &cancel,
        )
        .expect("the Link claim checks")
        .into_value()
    }

    fn reference(key: &str) -> ObjectReference {
        ObjectReference::new(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            filament_exact::ObjectId::new(key).expect("a key"),
        )
    }

    #[test]
    fn identity_is_the_occurrence_node_no_model_and_its_ordinal() {
        let checked = link();
        let claims = checked.package().graph().probabilistic_model().claims();
        let [claim] = claims else {
            panic!("one probabilistic claim");
        };
        let occurrence = claim.occurrence().expect("an assembled claim");
        let identity = claim_identity(claim).expect("an identity");
        assert_eq!(identity.node(), occurrence.node());
        assert_eq!(identity.model(), None);
        assert_eq!(identity.ordinal(), 0);
    }

    #[test]
    fn monitor_context_binds_the_over_parameter_to_the_instance_key() {
        let checked = link();
        let claims = checked.package().graph().probabilistic_model().claims();
        let [claim] = claims else {
            panic!("one probabilistic claim");
        };
        let bound = reference("m1");
        let context = monitor_context(claim, Some(&bound)).expect("a context");
        let parameter = claim
            .over
            .as_ref()
            .and_then(|over| over.node())
            .expect("the over parameter node")
            .clone();
        let expected = StateContext {
            root: ContextRoot::Clause(claim.occurrence().expect("an occurrence").clone()),
            profile: fsl_semantics::evaluator::temporal_profile(
                fsl_semantics::check::TemporalProfile::from_identity(claim.profile.identity())
                    .expect("a temporal profile"),
            ),
            activation: ContextActivation::Origin,
            binding: vec![ContextBinding::instance(parameter, "m1")],
        };
        assert_eq!(format!("{context:?}"), format!("{expected:?}"));
        assert!(matches!(
            monitor_context(claim, None),
            Err(ExactProbabilityGraphError::UnsupportedBinding)
        ));
    }
}
