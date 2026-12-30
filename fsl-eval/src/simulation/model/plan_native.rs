// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original state-model inputs and native operation identities used by planning.

use filament_canonical::Limits as CanonicalLimits;
use filament_checked::model::observation::Observation;
use filament_exact::{EffectiveId, ObjectReference, Value, ValueType};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use super::key_budget::KeyAdmission;
use super::{
    encode, frames, Application, ModelKeyError, ModelSimState, ModelSystem, PendingPackageForm,
};
use crate::context::EvalContext;

impl ModelSystem<'_> {
    /// Check the authentic initial state against the original selected plan's
    /// authored population maxima, using the same constructor session.
    ///
    /// # Errors
    /// A malformed cross-model bound or the original plan funding stop.
    #[implements("FR-1013-AC-2", "FSpec-FR-806-AC-4")]
    pub fn violated_plan_population_bound<'a>(
        &self,
        shape: &'a filament_checked::model::plan::PlanShape,
        bounds: &[(filament_checked::key::DeclarationKey, u64)],
        states: &[ModelSimState],
        ctx: &EvalContext<'_>,
    ) -> Result<
        Option<(
            &'a filament_checked::model::plan::PlanPopulation,
            usize,
            u64,
        )>,
        crate::automaton::PolicyStateError,
    > {
        use crate::automaton::PolicyStateError;
        use filament_checked::key::DeclarationKey;

        let same = |left: &DeclarationKey, right: &DeclarationKey| {
            ctx.bounds().poll().map_err(PolicyStateError::from)?;
            Ok::<_, PolicyStateError>(left == right)
        };
        for (key, maximum) in bounds {
            let mut declared = None;
            for population in shape.populations() {
                if same(population.key(), key)? {
                    declared = Some(population);
                    break;
                }
            }
            let population = declared.ok_or(PolicyStateError::Invalid)?;
            for state in states {
                let mut count = 0;
                for (present, objects) in &state.state().populations {
                    if same(present, key)? {
                        count = objects.len();
                        break;
                    }
                }
                if u64::try_from(count).unwrap_or(u64::MAX) > *maximum {
                    return Ok(Some((population, count, *maximum)));
                }
            }
        }
        Ok(None)
    }

    /// The finite result set proved by the package's actual operation-bound
    /// postcondition. Absence means this fragment proves no completeness.
    #[ix_trace_rs::string_edge]
    pub fn finite_package_result_values(
        &self,
        declaring: &EffectiveId,
        operation: &str,
        result_type: &ValueType,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Vec<Value>>, PendingPackageForm> {
        Ok(self
            .finite_package_result_candidates(declaring, operation, result_type, ctx)?
            .map(frames::CandidateValues::into_values))
    }

    pub(super) fn finite_package_result_candidates(
        &self,
        declaring: &EffectiveId,
        operation: &str,
        result_type: &ValueType,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<frames::CandidateValues>, PendingPackageForm> {
        use crate::value::plan_nodes::ReaderNode;
        let Some(input) = self.input.package_owner() else {
            return Ok(None);
        };
        for entry in input.state_clauses() {
            if entry.observation != Observation::Post
                || !entry
                    .operation
                    .as_ref()
                    .is_some_and(|(owner, name)| owner == declaring && name == operation)
            {
                continue;
            }
            let projected = input.project_plan_postcondition(entry, ctx)?;
            let Some((_, result_slot)) = projected
                .parameters()
                .iter()
                .find(|(name, _)| name == "result")
            else {
                continue;
            };
            let root = ReaderNode::root(projected.projection());
            if let Some(values) = frames::finite_result_conjunct(
                root,
                *result_slot,
                result_type,
                ctx.bounds(),
                ctx.builder(),
            )? {
                return Ok(Some(values));
            }
        }
        Ok(None)
    }
}

/// Construct the native invocation on the current plan's identity and the
/// route's value and storage bounds before the visitor can begin the
/// operation's semantic work.
pub(super) fn plan_transition(
    system: &ModelSystem<'_>,
    application: &Application,
    receiver: &ObjectReference,
    arguments: &[(String, Value)],
    ctx: &EvalContext<'_>,
) -> Result<ModelTransition, crate::automaton::PolicyStateError> {
    use crate::automaton::PolicyStateError;
    use filament_semantic_value::model_transition::TransitionFundingRefusal;

    let identity = system.identity_limits();
    let limits = CanonicalLimits::new(identity.input_bytes);
    let admission = KeyAdmission::new(ctx);
    admission
        .reserve_growth(application.text.len())
        .map_err(PolicyStateError::NativeKey)?;
    let operation = application.text.clone();
    let mut texts = Vec::new();
    admission
        .grow(&mut texts, arguments.len())
        .map_err(PolicyStateError::NativeKey)?;
    let receiver = encode::bounded::reference_text(receiver, identity, ctx)
        .map_err(PolicyStateError::NativeKey)?;
    for (_, value) in arguments {
        texts.push(
            encode::bounded::value_text(value, system.typing(), identity, ctx)
                .map_err(PolicyStateError::NativeKey)?,
        );
    }
    ModelTransition::new_with_funding(operation, Some(receiver), texts, limits, &mut |requested| {
        admission.reserve_growth(requested)
    })
    .map_err(|original| {
        PolicyStateError::NativeKey(match original {
            TransitionFundingRefusal::Caller(original) => original,
            TransitionFundingRefusal::Invalid(original) => ModelKeyError::Transition(original),
            TransitionFundingRefusal::Identity(original) => {
                ModelKeyError::TransitionIdentity(original)
            }
        })
    })
}
