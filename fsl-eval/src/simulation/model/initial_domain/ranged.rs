// SPDX-License-Identifier: AGPL-3.0-or-later
//! The holder odometer of one initial stage. A staged field's digit selects
//! its domain value; a timed snapshot's digit selects presence bits.

use super::super::clock_domain::construction_stop;
use super::super::key_budget::{self, reserve, KeyPolicy};
use super::super::timed::initial_nested::funded;
use super::super::walk::DiagnosticValueConstructor;
use super::super::{InitialStage, ModelSimState, ModelSystem};
use super::constructed;
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use filament_checked::key::DeclarationKey;
use ix_trace_rs::implements;

mod timed;
pub(in crate::simulation::model) use timed::{visit_staged, write_clock_field};

/// How a stage's digit selects the value it writes.
#[derive(Clone, Copy)]
enum Pick {
    /// The digit-th value of the stage's domain.
    Domain,
    /// The digit-th presence-bit sequence of a timed snapshot.
    Presence,
}

struct Range<'a> {
    state: Option<ModelSimState>,
    stage: &'a InitialStage,
    holders: Vec<(DeclarationKey, String)>,
    cardinality: u128,
    digits: Option<Vec<u128>>,
    pick: Pick,
}

/// Whether `row` and `stage` name the same declaration, compared under
/// `policy`.
#[implements("FR-230-AC-78")]
fn same_declaration(
    row: &DeclarationKey,
    stage: &DeclarationKey,
    policy: &dyn KeyPolicy,
) -> Result<bool, ExpansionFailure> {
    Ok(policy
        .compare(row.package.as_bytes(), stage.package.as_bytes())?
        .is_eq()
        && policy
            .compare(row.node.as_bytes(), stage.node.as_bytes())?
            .is_eq())
}

/// Whether `state` holds the object `key` of `population`.
#[implements("FR-230-AC-78")]
fn holds(
    state: &ModelSimState,
    population: &DeclarationKey,
    key: &str,
    policy: &dyn KeyPolicy,
) -> Result<bool, ExpansionFailure> {
    for (candidate, objects) in &state.state().populations {
        policy.poll()?;
        if same_declaration(candidate, population, policy)? {
            for name in objects.keys() {
                policy.poll()?;
                if policy.compare(name.as_bytes(), key.as_bytes())?.is_eq() {
                    return Ok(true);
                }
            }
            return Ok(false);
        }
    }
    Ok(false)
}

/// A copy of `state`, its retained storage admitted first.
#[implements("FR-230-AC-78")]
fn copied(
    state: &ModelSimState,
    policy: &dyn KeyPolicy,
) -> Result<ModelSimState, ExpansionFailure> {
    key_budget::admit_state_clone(state, Some(policy))?;
    Ok(state.clone())
}

impl<'a> Range<'a> {
    #[implements("FR-226-AC-13", "FR-230-AC-78")]
    fn new(
        state: ModelSimState,
        stage: &'a InitialStage,
        pick: Pick,
        policy: &dyn KeyPolicy,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        let mut holders = Vec::new();
        for (population, objects) in &state.state().populations {
            policy.poll()?;
            for (key, object) in objects.iter() {
                policy.poll()?;
                if same_declaration(&object.type_identity, &stage.type_key, policy)? {
                    let admitted = Some(policy);
                    reserve(admitted, &mut holders, 1)?;
                    key_budget::admit_declaration_clone(population, admitted)?;
                    key_budget::admit_text_clone(key, admitted)?;
                    holders.push((population.clone(), key.to_string()));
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
                pick,
            });
        }
        policy.poll()?;
        let cardinality = match pick {
            Pick::Domain => stage.values.len(ctx).map_err(construction_stop)?,
            Pick::Presence => timed::cardinality(&stage.values, policy)?,
        };
        let digits = if cardinality == 0 {
            None
        } else {
            let mut digits = Vec::new();
            reserve(Some(policy), &mut digits, holders.len())?;
            digits.resize(holders.len(), 0);
            Some(digits)
        };
        Ok(Self {
            state: Some(state),
            stage,
            holders,
            cardinality,
            digits,
            pick,
        })
    }

    /// Write the `digit`-th value of the stage to `key`'s field; `Ok(None)`
    /// past the end of the stage's domain.
    #[implements("FR-226-AC-13", "FR-230-AC-78")]
    fn choose(
        &self,
        state: &mut ModelSimState,
        population: &DeclarationKey,
        key: &str,
        digit: u128,
        policy: &dyn KeyPolicy,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<()>, ExpansionFailure> {
        let value = match self.pick {
            Pick::Domain => {
                let Some(value) = self
                    .stage
                    .values
                    .nth(digit, ctx)
                    .map_err(construction_stop)?
                else {
                    return Ok(None);
                };
                value
            }
            Pick::Presence => timed::presence(&self.stage.values, digit, policy, ctx)?,
        };
        write_clock_field(state, population, key, &self.stage.field, value, policy)?;
        Ok(Some(()))
    }

    #[implements("FR-226-AC-13", "FR-230-AC-78")]
    fn next_state(
        &mut self,
        policy: &dyn KeyPolicy,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ModelSimState>, ExpansionFailure> {
        if self.holders.is_empty() {
            return Ok(self.state.take());
        }
        let Some(mut current) = self.digits.take() else {
            return Ok(None);
        };
        let Some(state) = self.state.as_ref() else {
            return Ok(None);
        };
        let mut held = copied(state, policy)?;
        for ((population, key), digit) in self.holders.iter().zip(&current) {
            policy.poll()?;
            if holds(&held, population, key, policy)? {
                if self
                    .choose(&mut held, population, key, *digit, policy, ctx)?
                    .is_none()
                {
                    return Ok(None);
                }
            } else {
                held.admit_mutation_memo(policy)?;
                held.reset_key_memo();
            }
        }
        let mut place = current.len();
        while place > 0 {
            policy.poll()?;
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

/// The combinations one stage ranges over its holders in one state, the
/// first holder varying slowest, each built when pulled.
pub(in crate::simulation::model) struct Ordinary<'a> {
    base: Option<ModelSimState>,
    stage: &'a InitialStage,
    range: Option<Range<'a>>,
}

impl Ordinary<'_> {
    /// The next combination under the bounds of `ctx`; a stop ends them.
    #[implements("FR-126-AC-26", "FR-226-AC-9")]
    pub(in crate::simulation::model) fn next_with(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<ModelSimState, ExpansionFailure>> {
        let next = funded(ctx, |policy| {
            if let Some(base) = self.base.take() {
                self.range = Some(Range::new(base, self.stage, Pick::Domain, policy, ctx)?);
            }
            match self.range.as_mut() {
                Some(range) => range.next_state(policy, ctx),
                None => Ok(None),
            }
        });
        if !matches!(next, Ok(Some(_))) {
            self.range = None;
        }
        next.transpose()
    }
}

/// `state` under each combination `stage` ranges over its holders.
#[implements("FR-126-AC-26")]
pub(in crate::simulation::model) const fn ordinary(
    state: ModelSimState,
    stage: &InitialStage,
) -> Ordinary<'_> {
    Ordinary {
        base: Some(state),
        stage,
        range: None,
    }
}

/// Every state of `system`'s bases under every combination of its stages,
/// depth first: `start` sees each base before its combinations and `accept`
/// sees each complete combination with its base, until one is done.
#[implements("FR-226-AC-13", "FR-230-AC-78")]
fn staged<E>(
    system: &ModelSystem<'_>,
    pick: Pick,
    policy: &dyn KeyPolicy,
    ctx: &EvalContext<'_>,
    start: &mut impl FnMut(&ModelSimState) -> Result<(), ExpansionFailure>,
    accept: &mut impl FnMut(&ModelSimState, &ModelSimState) -> Result<Result<(), E>, ExpansionFailure>,
) -> Result<Result<(), E>, ExpansionFailure> {
    let mut levels = Vec::new();
    for original in &system.initial_base {
        policy.poll()?;
        start(original)?;
        let Some(first) = system.initial_stages.first() else {
            if let Err(done) = accept(original, original)? {
                return Ok(Err(done));
            }
            continue;
        };
        reserve(Some(policy), &mut levels, 1)?;
        levels.push(Range::new(
            copied(original, policy)?,
            first,
            pick,
            policy,
            ctx,
        )?);
        while let Some(top) = levels.last_mut() {
            policy.poll()?;
            let Some(next) = top.next_state(policy, ctx)? else {
                levels.pop();
                continue;
            };
            if let Some(stage) = system.initial_stages.get(levels.len()) {
                reserve(Some(policy), &mut levels, 1)?;
                levels.push(Range::new(next, stage, pick, policy, ctx)?);
                continue;
            }
            #[cfg(feature = "test-support")]
            let _ = system.generated_initial.try_update(
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |count| Some(count.saturating_add(1)),
            );
            if let Err(done) = accept(original, &next)? {
                return Ok(Err(done));
            }
        }
    }
    Ok(Ok(()))
}

/// Pull only the first generated state under the diagnostic value
/// constructor, registering each base's shared backing before its copy.
#[implements("FR-226-AC-13")]
pub(in crate::simulation::model) fn first_generated(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
) -> Result<Option<ModelSimState>, ExpansionFailure> {
    constructed(construct, |ctx, admission| {
        let admission = std::cell::RefCell::new(admission);
        let first = funded(ctx, |policy| {
            let found = staged(
                system,
                Pick::Domain,
                policy,
                ctx,
                &mut |original| {
                    admission
                        .borrow_mut()
                        .retain_state_inputs(original.state())
                        .map_err(construction_stop)
                },
                &mut |original, state| {
                    let first = copied(state, policy)?;
                    // `staged` counts a state as it leaves the last stage; a
                    // base with no stage is delivered here.
                    #[cfg(feature = "test-support")]
                    if system.initial_stages.is_empty() {
                        let _ = system.generated_initial.try_update(
                            std::sync::atomic::Ordering::Relaxed,
                            std::sync::atomic::Ordering::Relaxed,
                            |count| Some(count.saturating_add(1)),
                        );
                    }
                    admission
                        .borrow_mut()
                        .adopt_constructed_state(original.state(), first.state())
                        .map_err(construction_stop)?;
                    Ok(Err(first))
                },
            )?;
            Ok(found.err())
        })?;
        Ok(first)
    })
}
