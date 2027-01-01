// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticate prepared position labels and checked finite argument tuples.

use super::super::native_ir::NativeValueDomain;
use super::super::{frames, NativeScalarAction, NativeScalarPlan};
use super::{
    stop, Arc, EvalContext, ExpansionFailure, ModelKeyExpansionError, ModelSystem, NativeModelIr,
    TransitionLabel, BROKEN,
};
use filament_exact::{FieldValue, Integer, Value};
use ix_trace_rs::implements;

impl ModelSystem<'_> {
    /// Build the original canonical transition for a frozen finite scalar
    /// argument tuple. The plan owns the key; the model memo remains separate.
    /// Ranks are in checked operation parameter order.
    #[implements("FR-1070-AC-1", "FR-1097-AC-9")]
    pub fn native_scalar_bound_action(
        &self,
        model: &NativeModelIr,
        operation: usize,
        receiver: usize,
        ranks: &[u128],
        ctx: &EvalContext<'_>,
    ) -> Result<NativeScalarAction, ModelKeyExpansionError> {
        let parameters = &model
            .operations
            .get(operation)
            .ok_or_else(|| stop(BROKEN))?
            .parameters;
        if parameters.len() != ranks.len() {
            return Err(stop(BROKEN).into());
        }
        let mut arguments = Vec::new();
        arguments.try_reserve_exact(parameters.len()).map_err(|_| {
            ExpansionFailure::allocation(
                parameters
                    .len()
                    .saturating_mul(std::mem::size_of::<String>()),
            )
        })?;
        for (parameter, rank) in parameters.iter().zip(ranks) {
            arguments.push(scalar_argument_text(self, &parameter.domain, *rank, ctx)?);
        }
        let transition =
            self.scalar_action_transition(model, operation, receiver, arguments, ctx)?;
        #[cfg(feature = "engine-probe")]
        self.record_work(super::super::probe::ModelWorkEvent::TransitionEncode, 1);
        if let Some(probe) = self.input().native_probe() {
            probe.transition_serialized();
        }
        let key =
            crate::simulation::key::canonical_bytes(&transition, self.identity_limits())?.into();
        Ok(NativeScalarAction { key, transition })
    }
}

pub(super) fn verify_action_order(
    system: &ModelSystem<'_>,
    model: &NativeModelIr,
    plan: &dyn NativeScalarPlan,
    ctx: &EvalContext<'_>,
    verify_encoded_keys: bool,
) -> Result<(), ModelKeyExpansionError> {
    let mut domains = Vec::new();
    domains
        .try_reserve_exact(model.operations.len())
        .map_err(|_| {
            ExpansionFailure::allocation(
                model
                    .operations
                    .len()
                    .saturating_mul(std::mem::size_of::<(usize, usize)>()),
            )
        })?;
    let receivers = model.layout.objects.len();
    let mut count = 0_usize;
    for operation in &model.operations {
        ctx.bounds().poll()?;
        let width = operation
            .parameters
            .iter()
            .try_fold(1_usize, |width, parameter| {
                width.checked_mul(RegisterRange::bind(&parameter.domain)?.count()?)
            })
            .ok_or_else(|| stop(BROKEN))?;
        domains.push((count, width));
        count = width
            .checked_mul(receivers)
            .and_then(|block| count.checked_add(block))
            .ok_or_else(|| stop(BROKEN))?;
    }
    if count != plan.action_count() as usize {
        return Err(stop(BROKEN).into());
    }
    let mut receiver_texts = Vec::new();
    receiver_texts.try_reserve_exact(receivers).map_err(|_| {
        ExpansionFailure::allocation(receivers.saturating_mul(std::mem::size_of::<String>()))
    })?;
    for receiver in 0..receivers {
        ctx.bounds().poll()?;
        receiver_texts.push(system.scalar_receiver_text(model, receiver, ctx)?);
    }
    let mut seen = Vec::new();
    seen.try_reserve_exact(count)
        .map_err(|_| ExpansionFailure::allocation(count))?;
    seen.resize(count, false);
    let mut prior = None;
    for index in 0..plan.action_count() {
        ctx.bounds().poll()?;
        let action = plan.action(index).ok_or_else(|| stop(BROKEN))?;
        if prior.is_some_and(|previous: &NativeScalarAction| {
            previous.key >= action.key || previous.transition >= action.transition
        }) {
            return Err(stop(BROKEN).into());
        }
        prior = Some(action);
        let (operation_index, receiver, tuple) =
            plan.action_binding(index).ok_or_else(|| stop(BROKEN))?;
        let (offset, width) = *domains.get(operation_index).ok_or_else(|| stop(BROKEN))?;
        if receiver >= receivers || tuple >= width {
            return Err(stop(BROKEN).into());
        }
        let seen = &mut seen[offset + receiver * width + tuple];
        if std::mem::replace(seen, true) {
            return Err(stop(BROKEN).into());
        }
        let operation = &model.operations[operation_index];
        let arguments = action.transition.arguments();
        if action.transition.operation() != operation.operation_text
            || action.transition.receiver() != Some(receiver_texts[receiver].as_str())
            || arguments.len() != operation.parameters.len()
        {
            return Err(stop(BROKEN).into());
        }
        let mut remaining = tuple;
        for (argument, parameter) in arguments.iter().zip(&operation.parameters).rev() {
            let radix = RegisterRange::bind(&parameter.domain)
                .and_then(RegisterRange::count)
                .ok_or_else(|| stop(BROKEN))?;
            let expected =
                scalar_argument_text(system, &parameter.domain, (remaining % radix) as u128, ctx)?;
            if *argument != expected {
                return Err(stop(BROKEN).into());
            }
            remaining /= radix;
        }
        if verify_encoded_keys {
            let expected = crate::simulation::key::canonical_bytes(
                &action.transition,
                system.identity_limits(),
            )?;
            if expected.as_slice() != action.key.as_ref() {
                return Err(stop(BROKEN).into());
            }
        }
    }
    Ok(())
}

/// Proven range of an optimized register. Type and representation remain
/// with the checked domain and C1. Only ordered enumeration uses these bounds.
#[derive(Clone, Copy)]
struct RegisterRange {
    lower: i128,
    upper: i128,
}

impl RegisterRange {
    fn bind(domain: &NativeValueDomain) -> Option<Self> {
        let (lower, upper) = match domain {
            NativeValueDomain::Boolean => (0, 1),
            NativeValueDomain::Enumeration { variants, .. } => {
                (0, i128::try_from(variants.len().checked_sub(1)?).ok()?)
            }
            NativeValueDomain::Integer {
                lower_value,
                upper_value,
                ..
            } => (lower_value.to_i128()?, upper_value.to_i128()?),
            _ => return None,
        };
        u64::try_from(upper.checked_sub(lower)?).ok()?;
        Some(Self { lower, upper })
    }

    fn count(self) -> Option<usize> {
        usize::try_from(self.upper - self.lower + 1).ok()
    }

    fn at(self, rank: u128) -> Option<i128> {
        let value = self.lower.checked_add(i128::try_from(rank).ok()?)?;
        self.contains(value).then_some(value)
    }

    fn contains(self, value: i128) -> bool {
        (self.lower..=self.upper).contains(&value)
    }

    fn field_value(
        self,
        value: i128,
        domain: &NativeValueDomain,
    ) -> Result<FieldValue, ExpansionFailure> {
        if !self.contains(value) {
            return Err(stop(BROKEN));
        }
        Ok(FieldValue::Present(match domain {
            NativeValueDomain::Enumeration { variants, .. } => {
                let rank = u32::try_from(value).map_err(|_| stop(BROKEN))?;
                let variant = variants.get(rank as usize).ok_or_else(|| stop(BROKEN))?;
                Value::Enum(filament_exact::EnumMember::construct(variant.clone(), rank))
            }
            NativeValueDomain::Boolean => Value::Boolean(value != 0),
            NativeValueDomain::Integer { .. } => Value::Integer(Integer::from(value)),
            _ => return Err(stop(BROKEN)),
        }))
    }
}

fn scalar_argument_text(
    system: &ModelSystem<'_>,
    domain: &super::super::native_ir::NativeValueDomain,
    rank: u128,
    ctx: &EvalContext<'_>,
) -> Result<String, ModelKeyExpansionError> {
    ctx.bounds().poll()?;
    let range = RegisterRange::bind(domain).ok_or_else(|| stop(BROKEN))?;
    let value = range.at(rank).ok_or_else(|| stop(BROKEN))?;
    let filament_exact::FieldValue::Present(value) = range.field_value(value, domain)? else {
        return Err(stop(BROKEN).into());
    };
    Ok(frames::text_of(&value, system.typing())?)
}

impl TransitionLabel for NativeScalarAction {
    fn encode(&self, _: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        Ok(self.key.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::model::FusedPrepareError;
    use crate::simulation::sampled::world::{Model, Operation, World};
    use crate::simulation::{
        NativeKernelCompileError, NativeKernelPreparationMeter, NativeKernelPreparationStopped,
        NativeModelPreparationError,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    struct Actions(Vec<(usize, NativeScalarAction)>, Option<u64>);

    impl NativeScalarPlan for Actions {
        fn root(&self) -> u64 {
            unreachable!()
        }

        fn key_bits(&self) -> u32 {
            unreachable!()
        }

        fn action_count(&self) -> u32 {
            self.0.len() as u32
        }

        fn action(&self, index: u32) -> Option<&NativeScalarAction> {
            self.0.get(index as usize).map(|(_, action)| action)
        }

        fn action_binding(&self, index: u32) -> Option<(usize, usize, usize)> {
            self.0.get(index as usize).map(|(tuple, _)| (0, 0, *tuple))
        }

        fn retained_fused_bytes(&self) -> Option<u64> {
            self.1
        }
    }

    struct ByteCeiling(u64);

    impl NativeKernelPreparationMeter for ByteCeiling {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            self.0 = self
                .0
                .checked_sub(bytes)
                .ok_or(NativeKernelPreparationStopped)?;
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1070-AC-1", "FR-1070-AC-7", "FR-1097-AC-9")]
    fn fused_order_requires_every_typed_argument_tuple_once() {
        let digit = "ix://test/scalar-arguments/Digit".to_owned();
        let fixture = World::new(&Model {
            package: "test/scalar-arguments",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Digit", 0, 2)],
            fields: vec![("value", digit.clone())],
            operations: vec![Operation {
                name: "place",
                parameters: vec![("destination", digit)],
                modifies: vec!["value"],
            }],
            body: "post Place using v on M::Cell::place { self.value = destination }\n\
                   invariant Live using v on M::Cell at current { true }"
                .to_owned(),
            initial: json!({"value": {"integer": "0"}}),
        });
        let system = fixture.system();
        crate::simulation::test_route::with_ctx(|ctx| {
            let model = system
                .native_model_ir(ctx, &mut || Ok::<(), std::convert::Infallible>(()))
                .unwrap()
                .unwrap();
            let mut actions = (0..3)
                .map(|tuple| {
                    let action = system
                        .native_scalar_bound_action(&model, 0, 0, &[tuple as u128], ctx)
                        .unwrap();
                    let [argument] = action.transition.arguments() else {
                        panic!("one checked parameter must contribute one argument");
                    };
                    let argument: serde_json::Value = serde_json::from_str(argument).unwrap();
                    assert_eq!(argument["value"].as_str(), Some(tuple.to_string().as_str()));
                    (tuple, action)
                })
                .collect::<Vec<_>>();
            assert!(system
                .native_scalar_bound_action(&model, 0, 0, &[3], ctx)
                .is_err());
            actions.sort_unstable_by(|(_, a), (_, b)| a.key.cmp(&b.key));
            let mut plan = Actions(actions, None);
            verify_action_order(&system, &model, &plan, ctx, false).unwrap();
            assert!(!ModelSystem::retain_fused_plan(&plan, &mut ByteCeiling(0)).unwrap());
            plan.1 = Some(128);
            let mut bytes = 128;
            for (_, action) in &plan.0 {
                let header = std::mem::size_of::<[usize; 2]>();
                let alignment = std::mem::align_of::<usize>();
                bytes += (header + action.key.len()).next_multiple_of(alignment) as u64;
            }
            let mut exact = ByteCeiling(bytes);
            assert!(ModelSystem::retain_fused_plan(&plan, &mut exact).unwrap());
            assert_eq!(exact.0, 0);
            assert!(matches!(
                ModelSystem::retain_fused_plan(&plan, &mut ByteCeiling(bytes - 1)),
                Err(FusedPrepareError::Preparation(
                    NativeModelPreparationError::Compile(
                        NativeKernelCompileError::PreparationStopped
                    )
                ))
            ));
            {
                let cache = system.transition_keys.lock().unwrap();
                assert!(plan
                    .0
                    .iter()
                    .all(|(_, action)| !cache.entries.contains_key(&action.transition)));
            }
            verify_action_order(&system, &model, &plan, ctx, true).unwrap();
            let canonical_key = std::mem::replace(&mut plan.0[0].1.key, Arc::from([]));
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_ok());
            assert!(verify_action_order(&system, &model, &plan, ctx, true).is_err());
            plan.0[0].1.key = canonical_key;
            plan.0.swap(0, 1);
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_err());
            plan.0.swap(0, 1);
            let (first, second) = plan.0.split_at_mut(1);
            std::mem::swap(&mut first[0].0, &mut second[0].0);
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_err());
            let (first, second) = plan.0.split_at_mut(1);
            std::mem::swap(&mut first[0].0, &mut second[0].0);
            plan.0[1].0 = plan.0[0].0;
            assert!(verify_action_order(&system, &model, &plan, ctx, false).is_err());
        });
    }
}
