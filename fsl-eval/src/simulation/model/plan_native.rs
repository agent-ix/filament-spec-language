// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original state-model inputs and native operation identities used by planning.

use filament_canonical::Limits as CanonicalLimits;
use filament_checked::model::observation::Observation;
use filament_exact::{EffectiveId, ObjectReference, Value, ValueType};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use super::{encode, frames, Application, ModelSimState, ModelSystem, PendingPackageForm};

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
    ) -> Result<
        Option<(
            &'a filament_checked::model::plan::PlanPopulation,
            usize,
            u64,
        )>,
        crate::automaton::PolicyStateError,
    > {
        use crate::automaton::{fund_plan_matrix, PolicyStateError};
        use filament_checked::key::DeclarationKey;

        let same = |left: &DeclarationKey, right: &DeclarationKey| {
            fund_plan_matrix(self, |admission, _| {
                admission.work(1)?;
                let compared = left
                    .package
                    .len()
                    .min(right.package.len())
                    .saturating_add(left.node.len().min(right.node.len()));
                admission.work(u64::try_from(compared).unwrap_or(u64::MAX))?;
                Ok::<_, filament_exact::ReservationDenied>(left == right)
            })?
            .map_err(PolicyStateError::from)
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
    ) -> Result<Result<Option<Vec<Value>>, crate::simulation::ExpansionStop>, PendingPackageForm>
    {
        frames::result_order::with_admission(
            self,
            None,
            |stop| super::walk::record_scalar_stop(self, None, stop),
            |admission| {
                self.finite_package_result_values_using(
                    declaring,
                    operation,
                    result_type,
                    admission,
                )
            },
        )
    }

    pub(super) fn finite_package_result_values_using(
        &self,
        declaring: &EffectiveId,
        operation: &str,
        result_type: &ValueType,
        admission: &mut frames::result_order::Admission<'_>,
    ) -> Result<Result<Option<Vec<Value>>, crate::simulation::ExpansionStop>, PendingPackageForm>
    {
        use crate::value::plan_nodes::ReaderNode;
        let Some(input) = self.input.package_owner() else {
            return Ok(Ok(None));
        };
        for entry in input.state_clauses() {
            if let Err(stop) = admission.visit() {
                return Ok(Err(stop));
            }
            if entry.observation != Observation::Post
                || !entry
                    .operation
                    .as_ref()
                    .is_some_and(|(owner, name)| owner == declaring && name == operation)
            {
                continue;
            }
            let projected = input.project_plan_postcondition(entry, admission.meter())?;
            let Some((_, result_slot)) = projected
                .parameters()
                .iter()
                .find(|(name, _)| name == "result")
            else {
                continue;
            };
            let root = ReaderNode::root(projected.projection());
            match frames::finite_result_conjunct(self, root, *result_slot, result_type, admission) {
                Ok(None) => continue,
                result => return Ok(result),
            }
        }
        Ok(Ok(None))
    }
}

/// Construct the native invocation on the current plan's identity and scalar
/// allowances before the visitor can begin the operation's semantic work.
pub(super) fn plan_transition(
    system: &ModelSystem<'_>,
    application: &Application,
    receiver: &ObjectReference,
    arguments: &[(String, Value)],
) -> Result<ModelTransition, crate::automaton::PolicyStateError> {
    use super::{ModelKeyError, SingleOwnerRunBudget};
    use crate::automaton::{fund_plan_matrix, PolicyStateError};
    use filament_semantic_value::model_transition::TransitionFundingRefusal;
    use fsl_eval_kernel::policy_budget::Budget;

    let identity = system.identity_limits();
    let limits = CanonicalLimits::new(identity.input_bytes);
    let (operation, mut texts) = {
        let mut admitted = system.evaluation_meter();
        let storage = Budget::<PolicyStateError>::new(&mut admitted);
        let operation = storage.text(&application.text)?;
        let mut texts = Vec::new();
        storage.growth(&mut texts, arguments.len())?;
        (operation, texts)
    };
    let result = fund_plan_matrix(system, |budget, cancel| {
        let mut encoding = SingleOwnerRunBudget::new(budget);
        let receiver = encode::bounded::reference_text(receiver, identity, &mut encoding, cancel)?;
        for (_, value) in arguments {
            texts.push(encode::bounded::value_text(
                value,
                system.typing(),
                identity,
                &mut encoding,
                cancel,
            )?);
        }
        ModelTransition::new_with_funding(
            operation,
            Some(receiver),
            texts,
            limits,
            &mut |requested| {
                budget
                    .permit_key_allocation(requested)
                    .map_err(ModelKeyError::from)
            },
        )
        .map_err(|original| match original {
            TransitionFundingRefusal::Caller(original) => original,
            TransitionFundingRefusal::Invalid(original) => ModelKeyError::Transition(original),
            TransitionFundingRefusal::Identity(original) => {
                ModelKeyError::TransitionIdentity(original)
            }
        })
    })?;
    result.map_err(PolicyStateError::NativeKey)
}
