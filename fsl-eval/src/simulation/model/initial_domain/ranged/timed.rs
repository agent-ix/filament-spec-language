// SPDX-License-Identifier: AGPL-3.0-or-later
//! The snapshot stages left by nested count generation are presence bits.
//! Pull the original holder odometer under the caller's key policy.
use super::{
    Access, DeclarationKey, ExpansionStop, InitialStage, ModelSimState, ModelSystem, Range, Value,
};
use crate::simulation::{
    model::{
        domain::Domain,
        key_budget::{self, reserve, KeyPolicy},
        walk::{exhausted, stop},
        ModelKeyError, BROKEN,
    },
    ExpansionLimit,
};
use filament_exact::{Meter, Outcome};
use ix_trace_rs::implements;
use std::cell::RefCell;

struct Timed<'a, 'm> {
    policy: &'a dyn KeyPolicy,
    meter: &'a RefCell<&'m mut Meter>,
}

/// Preserve the original sequence domain's length order and most significant
/// bit first. A single rank never requires constructing a preceding choice.
#[implements("FR-230-AC-78")]
fn bit_count(length: u64) -> u128 {
    if length >= 128 {
        u128::MAX
    } else {
        1_u128 << length
    }
}

impl Timed<'_, '_> {
    #[implements("FR-230-AC-78")]
    fn presence(&self, domain: &Domain, mut digit: u128) -> Result<Value, ExpansionStop> {
        match domain {
            Domain::Boolean => Ok(Value::Boolean(digit != 0)),
            Domain::Sequence {
                collection,
                element,
                min,
                max,
            } if matches!(element.as_ref(), Domain::Boolean) => {
                for length in *min..=*max {
                    self.visit()?;
                    let count = bit_count(length);
                    if digit >= count {
                        digit -= count;
                        continue;
                    }
                    let mut bits = Vec::new();
                    let len = usize::try_from(length)
                        .map_err(|_| self.policy.fail(ModelKeyError::SizeOverflow))?;
                    reserve(Some(self.policy), &mut bits, len)?;
                    for bit in (0..length).rev() {
                        self.visit()?;
                        bits.push(Value::Boolean(bit < 128 && digit & (1_u128 << bit) != 0));
                    }
                    return match filament_exact::form(
                        collection,
                        bits,
                        &mut self.meter.borrow_mut(),
                    ) {
                        Outcome::Completed(value) => Ok(value),
                        Outcome::Incomplete(error) => {
                            Err(exhausted(ExpansionLimit::EvaluationMeter(error.limit_kind)))
                        }
                        _ => Err(stop(BROKEN)),
                    };
                }
                Err(stop(BROKEN))
            }
            _ => Err(stop(BROKEN)),
        }
    }
}

impl Access for Timed<'_, '_> {
    type Error = ExpansionStop;
    #[implements("FR-230-AC-78")]
    fn visit(&self) -> Result<(), Self::Error> {
        self.policy.work(1)
    }
    #[implements("FR-230-AC-78")]
    fn matches(&self, row: &DeclarationKey, stage: &DeclarationKey) -> Result<bool, Self::Error> {
        Ok(self
            .policy
            .compare(row.package.as_bytes(), stage.package.as_bytes())?
            .is_eq()
            && self
                .policy
                .compare(row.node.as_bytes(), stage.node.as_bytes())?
                .is_eq())
    }
    #[implements("FR-230-AC-78")]
    fn holder(
        &self,
        holders: &mut Vec<(DeclarationKey, String)>,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<(), Self::Error> {
        let policy = Some(self.policy);
        reserve(policy, holders, 1)?;
        key_budget::admit_declaration_clone(population, policy)?;
        key_budget::admit_text_clone(key, policy)?;
        holders.push((population.clone(), key.to_owned()));
        Ok(())
    }
    #[implements("FR-230-AC-78")]
    fn cardinality(&self, stage: &InitialStage) -> Result<u128, Self::Error> {
        self.visit()?;
        match &stage.values {
            Domain::Boolean => Ok(2),
            Domain::Sequence {
                min, max, element, ..
            } if matches!(element.as_ref(), Domain::Boolean) => {
                let mut total = 0_u128;
                for n in *min..=*max {
                    self.visit()?;
                    total = total.saturating_add(bit_count(n));
                    if total == u128::MAX {
                        break;
                    }
                }
                Ok(total)
            }
            _ => Err(stop(BROKEN)),
        }
    }
    #[implements("FR-230-AC-78")]
    fn digits(&self, count: usize) -> Result<Vec<u128>, Self::Error> {
        let mut digits = Vec::new();
        reserve(Some(self.policy), &mut digits, count)?;
        for _ in 0..count {
            self.visit()?;
            digits.push(0);
        }
        Ok(digits)
    }
    #[implements("FR-230-AC-78")]
    fn copy(&self, state: &ModelSimState) -> Result<ModelSimState, Self::Error> {
        key_budget::admit_state_clone(state, Some(self.policy))?;
        Ok(state.clone())
    }
    #[implements("FR-230-AC-78")]
    fn exists(
        &self,
        state: &ModelSimState,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<bool, Self::Error> {
        for (candidate, objects) in &state.state().populations {
            self.visit()?;
            if self.matches(candidate, population)? {
                for name in objects.keys() {
                    self.visit()?;
                    if self
                        .policy
                        .compare(name.as_bytes(), key.as_bytes())?
                        .is_eq()
                    {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
        }
        Ok(false)
    }
    #[implements("FR-230-AC-78")]
    fn choose(
        &self,
        state: &mut ModelSimState,
        stage: &InitialStage,
        population: &DeclarationKey,
        key: &str,
        digit: u128,
    ) -> Result<Option<()>, Self::Error> {
        let value = self.presence(&stage.values, digit)?;
        write_clock_field(state, population, key, &stage.field, value, self.policy)?;
        Ok(Some(()))
    }
    #[implements("FR-230-AC-78")]
    fn reset(&self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        state.admit_mutation_memo(self.policy)?;
        state.reset_key_memo();
        Ok(())
    }
}

/// A synthetic write also records the exact population, object and field in
/// the snapshot's origin mask. A staged clone can share the previous mask.
#[implements("FR-230-AC-78")]
pub(in crate::simulation::model) fn write_clock_field(
    state: &mut ModelSimState,
    population: &DeclarationKey,
    key: &str,
    field: &DeclarationKey,
    value: Value,
    policy: &dyn KeyPolicy,
) -> Result<(), ExpansionStop> {
    use crate::simulation::model::retained;
    use fsl_semantics::model::object_environment::ReferenceOriginWrites;
    use std::sync::Arc;
    let p = Some(policy);
    key_budget::admit_object_mut(state, population, key, field, p)?;
    key_budget::admit_declaration_clone(field, p)?;
    if let Some((_, writes)) = state.origin_custody() {
        let row = |owner: &DeclarationKey, object: &str, member: &DeclarationKey| {
            policy.work(1)?;
            key_budget::admit_declaration_clone(owner, p)?;
            key_budget::admit_text_clone(object, p)?;
            key_budget::admit_declaration_clone(member, p)
        };
        let mut entries = 1;
        if let Some(writes) = writes {
            if Arc::strong_count(writes) > 1 || Arc::weak_count(writes) > 0 {
                policy.admit(retained::arc_allocation(writes.as_ref()))?;
            }
            if Arc::strong_count(writes) > 1 {
                entries = writes
                    .len()
                    .checked_add(1)
                    .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
                for (owner, object, member) in writes.iter() {
                    row(owner, object, member)?;
                }
            }
            let comparisons = [
                population.package.len(),
                population.node.len(),
                key.len(),
                field.package.len(),
                field.node.len(),
            ]
            .into_iter()
            .try_fold(5_usize, usize::checked_add)
            .and_then(|bytes| writes.len().checked_mul(bytes))
            .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
            policy.work(
                u64::try_from(comparisons).map_err(|_| policy.fail(ModelKeyError::SizeOverflow))?,
            )?;
        } else {
            policy.admit(retained::arc_allocation(&ReferenceOriginWrites::new()))?;
        }
        row(population, key, field)?;
        policy.admit(retained::map::<(DeclarationKey, String, DeclarationKey), ()>(entries))?;
    }
    state
        .write_field(population, key, field, Some(value))
        .ok_or_else(|| stop(BROKEN))
}

#[implements("FR-230-AC-78")]
pub(in crate::simulation::model) fn visit_staged<E>(
    system: &ModelSystem<'_>,
    policy: &dyn KeyPolicy,
    meter: &RefCell<&mut Meter>,
    accept: &mut impl FnMut(&ModelSimState) -> Result<Result<(), E>, ExpansionStop>,
) -> Result<Result<(), E>, ExpansionStop> {
    let access = Timed { policy, meter };
    let mut levels = Vec::new();
    for original in &system.initial_base {
        let Some(first) = system.initial_stages.first() else {
            if let Err(done) = accept(original)? {
                return Ok(Err(done));
            }
            continue;
        };
        access.visit()?;
        reserve(Some(policy), &mut levels, 1)?;
        levels.push(Range::new(access.copy(original)?, first, &access)?);
        while let Some(top) = levels.last_mut() {
            access.visit()?;
            let Some(next) = top.next_state()? else {
                levels.pop();
                continue;
            };
            if let Some(stage) = system.initial_stages.get(levels.len()) {
                reserve(Some(policy), &mut levels, 1)?;
                levels.push(Range::new(next, stage, &access)?);
                continue;
            }
            #[cfg(feature = "test-support")]
            let _ = system.generated_initial.try_update(
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |count| Some(count.saturating_add(1)),
            );
            if let Err(done) = accept(&next)? {
                return Ok(Err(done));
            }
        }
    }
    Ok(Ok(()))
}
