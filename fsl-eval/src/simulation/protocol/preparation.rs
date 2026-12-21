// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native constructor ownership for its independent diagnostic phase.

use filament_checked::model::protocol::CheckedProtocol;
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_semantic_value::memory::MemoryModelName;

use super::package_program::PackageProtocolProgram;
use super::program::Program;
use super::ProtocolSubject;
use crate::simulation::model::{BoundedDomain, ModelEvaluator, ModelSystem};

/// One original model and the execution products its own constructor reached.
/// Fields and construction are private; this owner cannot attest a separately
/// supplied model or an equal reconstructed program. No Clone or raw setter.
#[must_use = "preserve the original failed-construction model and context"]
pub struct ProtocolPreparation<'a> {
    pub(super) model: ModelSystem<'a>,
    pub(super) execution: Option<Execution<'a>>,
}

impl<'a> ProtocolPreparation<'a> {
    /// Borrow the actual retained model without initializing a cache or copying
    /// any owner. Diagnostic setup uses its original session and input policy.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn model(&self) -> &ModelSystem<'a> {
        &self.model
    }

    /// Resume the original model-only failure callback. Actual execution
    /// products drop before that callback, and this same model moves once.
    #[must_use]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn into_model(self) -> ModelSystem<'a> {
        let Self { model, execution } = self;
        drop(execution);
        model
    }
}

pub(super) struct Execution<'a> {
    pub(super) evaluator: &'a dyn ModelEvaluator,
    pub(super) protocol: Option<&'a CheckedProtocol>,
    pub(super) package_program: Option<PackageProtocolProgram<'a>>,
    pub(super) package_subject: Option<&'a ProtocolSubject<'a>>,
    pub(super) program: Program<'a>,
    pub(super) governing: BTreeMap<ProtocolNodeId, MemoryModelName>,
    pub(super) over_values: BoundedDomain,
    pub(super) selected_over_population: Option<usize>,
    pub(super) roles: Vec<(String, String)>,
    /// The constructor's explicit whole-model role selections, a subset of roles.
    pub(super) whole_model_roles: Vec<(String, String)>,
}

/// Borrow the original validated population selection from its actual model
/// and stored domain. Both constructor-minted owners use this same native
/// check; no reference equality or population search supplies authority.
#[implements("FR-125-AC-9")]
pub(super) fn selected_diagnostic_over<'r>(
    model: &'r ModelSystem<'_>,
    over_values: &'r BoundedDomain,
    selected_over_population: Option<usize>,
) -> Result<
    Option<(
        &'r filament_checked::key::DeclarationKey,
        &'r filament_exact::ObjectReference,
    )>,
    super::ProtocolRefusal,
> {
    let Some(filament_exact::Value::Reference(reference)) = over_values.stored_single() else {
        if selected_over_population.is_some() {
            return Err(super::ProtocolRefusal::fault(
                "a-retained-selected-over-has-its-original-native-singleton",
            ));
        }
        return Ok(None);
    };
    let population = selected_over_population
        .and_then(|index| model.populations().get(index))
        .ok_or_else(|| {
            super::ProtocolRefusal::fault("a-native-selected-over-retains-its-admitted-population")
        })?;
    Ok(Some((&population.key, reference)))
}

/// Primitive policy of the ONE original replicated-role universe recipe.
/// This private owner boundary introduces no public caller-minted authority.
pub(super) trait RoleUniverseProvision {
    type Error;

    fn collect<T, I: Iterator<Item = Result<T, Self::Error>>>(
        &self,
        input: impl FnOnce() -> I,
    ) -> Result<Vec<T>, Self::Error>;
    fn instances(
        &self,
        model: &ModelSystem<'_>,
        declared: &filament_exact::EffectiveId,
        role: &str,
    ) -> Result<Vec<crate::model_subject::ModelInstance>, Self::Error>;
    fn written_reference(
        &self,
        model: &ModelSystem<'_>,
        declared: &filament_exact::EffectiveId,
        instance: &crate::model_subject::ModelInstance,
        role: &str,
    ) -> Result<filament_exact::ObjectReference, Self::Error>;
    fn order_unique(
        &self,
        objects: &mut Vec<filament_exact::ObjectReference>,
    ) -> Result<(), Self::Error>;
}

/// Ordinary constructor policy: original collect/sort/dedup and native
/// RolePopulation classification, with no diagnostic owner or extra charges.
pub(super) struct LegacyRoleUniverses<'b> {
    pub(super) bounds: &'b Bounds,
    pub(super) storage: &'b StorageBudget,
}
impl RoleUniverseProvision for LegacyRoleUniverses<'_> {
    type Error = super::ProtocolRefusal;

    #[implements("FR-125-AC-9")]
    fn collect<T, I: Iterator<Item = Result<T, Self::Error>>>(
        &self,
        input: impl FnOnce() -> I,
    ) -> Result<Vec<T>, Self::Error> {
        input().collect()
    }
    #[implements("FR-125-AC-9")]
    fn instances(
        &self,
        model: &ModelSystem<'_>,
        declared: &filament_exact::EffectiveId,
        role: &str,
    ) -> Result<Vec<crate::model_subject::ModelInstance>, Self::Error> {
        model
            .instances(
                &filament_exact::ValueType::Reference(declared.clone()),
                self.bounds,
                self.storage,
            )
            .map_err(|failure| {
                super::over_binding_failure(failure, || super::ProtocolRefusal::RolePopulation {
                    role: role.to_owned(),
                })
            })
    }
    #[implements("FR-125-AC-9")]
    fn written_reference(
        &self,
        model: &ModelSystem<'_>,
        declared: &filament_exact::EffectiveId,
        instance: &crate::model_subject::ModelInstance,
        role: &str,
    ) -> Result<filament_exact::ObjectReference, Self::Error> {
        model
            .written_reference(declared.clone(), instance, self.bounds, self.storage)?
            .map_err(|_| super::ProtocolRefusal::RolePopulation {
                role: role.to_owned(),
            })
    }
    #[implements("FR-125-AC-9")]
    fn order_unique(
        &self,
        objects: &mut Vec<filament_exact::ObjectReference>,
    ) -> Result<(), Self::Error> {
        objects.sort();
        objects.dedup();
        Ok(())
    }
}

/// Shared original map/instance/reference/order recipe. The lazy iterator
/// owner lets paid collection admit each actual visit before acquiring/next;
/// Legacy executes its original standard collect allocation policy unchanged.
#[implements("FR-125-AC-9")]
pub(super) fn role_universes_using<P: RoleUniverseProvision>(
    model: &ModelSystem<'_>,
    program: &Program<'_>,
    provision: &P,
) -> Result<Vec<Vec<filament_exact::ObjectReference>>, P::Error> {
    provision.collect(|| {
        program.replicated.iter().map(|role| {
            let instances = provision.instances(model, &role.object, &role.name)?;
            let mut objects = provision.collect(|| {
                instances.iter().map(|instance| {
                    provision.written_reference(model, &role.object, instance, &role.name)
                })
            })?;
            provision.order_unique(&mut objects)?;
            Ok(objects)
        })
    })
}
