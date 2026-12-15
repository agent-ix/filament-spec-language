// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original holder odometer, shared by ordinary and funded first pulls.

use super::super::walk::{prepare_native_values, DiagnosticValueConstructor};
use super::super::{InitialStage, ModelSimState, ModelSystem};
use crate::simulation::expansion::ExpansionStop;
use filament_checked::key::DeclarationKey;
use filament_exact::Value;
use ix_trace_rs::implements;
use std::convert::Infallible;

mod timed;
pub(in crate::simulation::model) use timed::{visit_staged, write_clock_field};

trait Access {
    type Error;
    fn visit(&self) -> Result<(), Self::Error>;
    fn matches(&self, row: &DeclarationKey, stage: &DeclarationKey) -> Result<bool, Self::Error>;
    fn holder(
        &self,
        holders: &mut Vec<(DeclarationKey, String)>,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<(), Self::Error>;
    fn cardinality(&self, stage: &InitialStage) -> Result<u128, Self::Error>;
    fn digits(&self, count: usize) -> Result<Vec<u128>, Self::Error>;
    fn copy(&self, state: &ModelSimState) -> Result<ModelSimState, Self::Error>;
    fn exists(
        &self,
        state: &ModelSimState,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<bool, Self::Error>;
    fn choose(
        &self,
        state: &mut ModelSimState,
        stage: &InitialStage,
        population: &DeclarationKey,
        key: &str,
        digit: u128,
    ) -> Result<Option<()>, Self::Error>;
    fn reset(&self, state: &mut ModelSimState) -> Result<(), Self::Error>;
}
struct Plain;
impl Access for Plain {
    type Error = Infallible;
    fn visit(&self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn matches(&self, row: &DeclarationKey, stage: &DeclarationKey) -> Result<bool, Self::Error> {
        Ok(row == stage)
    }
    fn holder(
        &self,
        holders: &mut Vec<(DeclarationKey, String)>,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<(), Self::Error> {
        holders.push((population.clone(), key.to_owned()));
        Ok(())
    }
    fn cardinality(&self, stage: &InitialStage) -> Result<u128, Self::Error> {
        Ok(stage.values.len())
    }
    fn digits(&self, count: usize) -> Result<Vec<u128>, Self::Error> {
        Ok(vec![0; count])
    }
    fn copy(&self, state: &ModelSimState) -> Result<ModelSimState, Self::Error> {
        Ok(state.clone())
    }
    fn exists(
        &self,
        state: &ModelSimState,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<bool, Self::Error> {
        Ok(state
            .state()
            .populations
            .get(population)
            .is_some_and(|objects| objects.contains_key(key)))
    }
    fn choose(
        &self,
        state: &mut ModelSimState,
        stage: &InitialStage,
        population: &DeclarationKey,
        key: &str,
        digit: u128,
    ) -> Result<Option<()>, Self::Error> {
        Ok(state.choose_field(population, key, &stage.field, || {
            stage.values.nth(digit).map(Some)
        }))
    }
    fn reset(&self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        state.reset_key_memo();
        Ok(())
    }
}

struct Range<'a, A: Access> {
    state: Option<ModelSimState>,
    stage: &'a InitialStage,
    holders: Vec<(DeclarationKey, String)>,
    cardinality: u128,
    digits: Option<Vec<u128>>,
    access: &'a A,
}
impl<'a, A: Access> Range<'a, A> {
    #[implements("FR-226-AC-13", "FR-230-AC-78")]
    fn new(state: ModelSimState, stage: &'a InitialStage, access: &'a A) -> Result<Self, A::Error> {
        let mut holders = Vec::new();
        access.visit()?;
        let mut populations = state.state().populations.iter();
        loop {
            access.visit()?;
            let Some((population, objects)) = populations.next() else {
                break;
            };
            access.visit()?;
            let mut objects = objects.iter();
            loop {
                access.visit()?;
                let Some((key, object)) = objects.next() else {
                    break;
                };
                if access.matches(&object.type_identity, &stage.type_key)? {
                    access.holder(&mut holders, population, key)?;
                }
            }
        }
        if holders.is_empty() {
            return Ok(Self {
                state: Some(state),
                stage,
                holders,
                cardinality: 0,
                digits: None,
                access,
            });
        }
        let cardinality = access.cardinality(stage)?;
        let digits = if cardinality == 0 {
            None
        } else {
            Some(access.digits(holders.len())?)
        };
        Ok(Self {
            state: Some(state),
            stage,
            holders,
            cardinality,
            digits,
            access,
        })
    }
    #[implements("FR-226-AC-13", "FR-230-AC-78")]
    fn next_state(&mut self) -> Result<Option<ModelSimState>, A::Error> {
        if self.holders.is_empty() {
            return Ok(self.state.take());
        }
        let Some(mut current) = self.digits.take() else {
            return Ok(None);
        };
        let Some(state) = self.state.as_ref() else {
            return Ok(None);
        };
        let mut held = self.access.copy(state)?;
        for ((population, key), digit) in self.holders.iter().zip(&current) {
            self.access.visit()?;
            if self.access.exists(&held, population, key)? {
                if self
                    .access
                    .choose(&mut held, self.stage, population, key, *digit)?
                    .is_none()
                {
                    return Ok(None);
                }
            } else {
                self.access.reset(&mut held)?;
            }
        }
        let mut place = current.len();
        while place > 0 {
            self.access.visit()?;
            place -= 1;
            current[place] += 1;
            if current[place] < self.cardinality {
                self.digits = Some(current);
                return Ok(Some(held));
            }
            current[place] = 0;
        }
        Ok(Some(held))
    }
}

#[implements("FR-126-AC-26")]
pub(in crate::simulation::model) fn ordinary<'a>(
    state: ModelSimState,
    stage: &'a InitialStage,
) -> impl Iterator<Item = ModelSimState> + 'a {
    // Plain has no owner/error. The original iterator keeps its one boxed
    // caller; the SAME engine can also be pulled directly on the stack.
    let mut range = match Range::new(state, stage, &Plain) {
        Ok(range) => range,
        Err(never) => match never {},
    };
    std::iter::from_fn(move || match range.next_state() {
        Ok(state) => state,
        Err(never) => match never {},
    })
}

pub(super) struct Funded<'borrow, 'model, 'constructor> {
    pub(super) system: &'borrow ModelSystem<'model>,
    pub(super) construct: &'borrow DiagnosticValueConstructor<'constructor>,
}
impl Funded<'_, '_, '_> {
    #[implements("FR-226-AC-13")]
    fn record(&self, cause: fsl_foundation::budget::DiagnosticStop) {
        super::super::walk::record_scalar_stop(self.system, None, cause);
    }
    #[implements("FR-226-AC-13")]
    fn fund(
        &self,
        bytes: usize,
        work: u64,
    ) -> Result<(), fsl_semantics::model::object_environment::ReferenceOriginProjectionError> {
        super::super::walk::fund_reference_origins(self.system, bytes, work)
    }
    #[implements("FR-226-AC-13")]
    pub(super) fn value(
        &self,
        domain: &super::Domain,
        digit: u128,
    ) -> Result<Option<Value>, ExpansionStop> {
        let selected = domain.nth_with_origins(
            digit,
            &|bytes, work| self.fund(bytes, work),
            self.construct,
            &|cause| self.record(cause),
            &super::super::walk::Walk::origin_failure,
        )?;
        match selected {
            Some((value, origins)) if origins.is_empty() => Ok(Some(value)),
            Some(_) => Err(super::super::walk::stop(super::super::BROKEN)),
            None => Ok(None),
        }
    }
}
impl Access for Funded<'_, '_, '_> {
    type Error = ExpansionStop;
    #[implements("FR-226-AC-13")]
    fn visit(&self) -> Result<(), Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            let result = values.work(1);
            values.required(result)
        })
    }
    #[implements("FR-226-AC-13")]
    fn matches(&self, row: &DeclarationKey, stage: &DeclarationKey) -> Result<bool, Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            let bytes = row
                .package
                .len()
                .checked_add(row.node.len())
                .and_then(|n| n.checked_add(stage.package.len()))
                .and_then(|n| n.checked_add(stage.node.len()))
                .and_then(|n| n.checked_add(2))
                .ok_or(super::super::ModelKeyError::SizeOverflow)?;
            let result = values
                .work(u64::try_from(bytes).map_err(|_| super::super::ModelKeyError::SizeOverflow)?);
            values.required(result)?;
            Ok(row == stage)
        })
    }
    #[implements("FR-226-AC-13")]
    fn holder(
        &self,
        holders: &mut Vec<(DeclarationKey, String)>,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<(), Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            for text in [&population.package[..], &population.node[..], key] {
                let result = values.text_room(text);
                values.required(result)?;
            }
            let ready = (population.clone(), key.to_owned());
            let result = values.push(holders, ready);
            values.required(result)
        })
    }
    #[implements("FR-226-AC-13")]
    fn cardinality(&self, stage: &InitialStage) -> Result<u128, Self::Error> {
        stage.values.len_with_origins(
            &|bytes, work| self.fund(bytes, work),
            self.construct,
            &|cause| self.record(cause),
        )
    }
    #[implements("FR-226-AC-13")]
    fn digits(&self, count: usize) -> Result<Vec<u128>, Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            let result = values.capacity(count);
            let mut digits = values.required(result)?;
            for _ in 0..count {
                let result = values.push(&mut digits, 0);
                values.required(result)?;
            }
            Ok(digits)
        })
    }
    #[implements("FR-226-AC-13")]
    fn copy(&self, state: &ModelSimState) -> Result<ModelSimState, Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            state.clone_initial_with_values(values)
        })
    }
    #[implements("FR-226-AC-13")]
    fn exists(
        &self,
        state: &ModelSimState,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<bool, Self::Error> {
        state.initial_holder_exists(self.system, self.construct, population, key)
    }
    #[implements("FR-226-AC-13")]
    fn choose(
        &self,
        state: &mut ModelSimState,
        stage: &InitialStage,
        population: &DeclarationKey,
        key: &str,
        digit: u128,
    ) -> Result<Option<()>, Self::Error> {
        state.choose_field_with_constructor(
            self.system,
            self.construct,
            population,
            key,
            &stage.field,
            || {
                self.value(&stage.values, digit)
                    .map(|value| value.map(Some))
            },
        )
    }
    #[implements("FR-226-AC-13")]
    fn reset(&self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            state.reset_key_memo_with_values(values)
        })
    }
}

#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn first_generated(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
) -> Result<Option<ModelSimState>, ExpansionStop> {
    #[implements("FR-226-AC-13")]
    fn through<A: Access>(
        state: ModelSimState,
        stages: &[InitialStage],
        access: &A,
    ) -> Result<Option<ModelSimState>, A::Error> {
        match stages.split_first() {
            None => Ok(Some(state)),
            Some((stage, rest)) => {
                let mut range = Range::new(state, stage, access)?;
                while let Some(state) = range.next_state()? {
                    if let Some(first) = through(state, rest, access)? {
                        return Ok(Some(first));
                    }
                }
                Ok(None)
            }
        }
    }
    let access = Funded { system, construct };
    access.visit()?;
    let mut base = system.initial_base.iter();
    loop {
        access.visit()?;
        let Some(original) = base.next() else {
            return Ok(None);
        };
        prepare_native_values(system, construct, &mut |values| {
            values.budget.retain_state_inputs(original.state())
        })?;
        if let Some(first) = through(access.copy(original)?, &system.initial_stages, &access)? {
            #[cfg(feature = "test-support")]
            let _ = system.generated_initial.try_update(
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |count| Some(count.saturating_add(1)),
            );
            prepare_native_values(system, construct, &mut |values| {
                values
                    .budget
                    .adopt_constructed_state(original.state(), first.state())
            })?;
            return Ok(Some(first));
        }
    }
}
