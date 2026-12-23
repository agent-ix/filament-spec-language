// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120: the complete initial-state domain over supplied population keys.
//!
//! Every recipe, state and draw is built under the caller's context: one
//! pull at a time, so a caller can expand between pulls.

use std::{collections::BTreeMap, rc::Rc, sync::Arc};

mod assignment;
mod preparation;
pub(super) mod ranged;

use crate::context::EvalContext;
use crate::simulation::choice::{choose_integer, ChoicePoint};
use crate::simulation::ExpansionFailure;
use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, NonZeroInteger, Value};
use fsl_semantics::model::state::{ModelState, StateObject, StatePopulation};
use ix_trace_rs::implements;

use super::{
    clock_domain::construction_stop,
    domain::{values::Values, Domain, Odometer, TextCache},
    encode,
    walk::{self, DiagnosticValueAdmission, DiagnosticValueConstructor},
    ModelSimState, ModelSystem, BROKEN,
};

/// Keep only supplied keys; absent universes remain population roots requiring a bound.
#[implements("FR-120-AC-37", "FR-120-AC-38")]
pub(super) fn basis(
    populations: &[StatePopulation],
    universes: &BTreeMap<DeclarationKey, Vec<String>>,
    supplied_types: &BTreeMap<(DeclarationKey, String), DeclarationKey>,
) -> Result<ModelSimState, super::AdmissionFailure> {
    let mut states = BTreeMap::new();
    for population in populations {
        let mut objects = BTreeMap::new();
        for key in universes.get(&population.key).into_iter().flatten() {
            let type_identity = supplied_types
                .get(&(population.key.clone(), key.clone()))
                .or(match population.member_types.as_slice() {
                    [only] => Some(only),
                    _ => None,
                })
                .ok_or_else(|| {
                    super::refused(
                        fsl_foundation::Code::InvalidModelBinding,
                        "malformed-declaration",
                        &[
                            ("population", population.key.node.clone()),
                            ("object", key.clone()),
                        ],
                    )
                })?;
            objects.insert(
                Arc::from(key.as_str()),
                Arc::new(StateObject {
                    type_identity: type_identity.clone(),
                    fields: BTreeMap::new(),
                }),
            );
        }
        states.insert(population.key.clone(), Arc::new(objects));
    }
    Ok(ModelSimState::restored(ModelState {
        populations: states,
        extents: Vec::new(),
    }))
}

struct Field {
    population: DeclarationKey,
    object: String,
    field: DeclarationKey,
    optional: bool,
    values: Domain,
}

/// The first stop of a bounded construction, as the expansion's stop.
fn required<T>(values: &mut Values<'_>, value: Option<T>) -> Result<T, ExpansionFailure> {
    values.required(value).map_err(construction_stop)
}

/// Run `build` under the context and admission of the diagnostic value
/// constructor, which records whatever stops it.
#[implements("FR-226-AC-13")]
fn constructed<T>(
    construct: &DiagnosticValueConstructor<'_>,
    mut build: impl FnMut(
        &EvalContext<'_>,
        &mut dyn DiagnosticValueAdmission,
    ) -> Result<Option<T>, ExpansionFailure>,
) -> Result<Option<T>, ExpansionFailure> {
    let mut built = None;
    construct(&mut |ctx, _session, admission| {
        built = Some(build(ctx, admission)?);
        Ok(None)
    })?;
    built.ok_or_else(|| walk::stop(BROKEN))
}

/// A product recipe borrows the skeletal objects until its canonical key is
/// admitted. Only the field values are selected before the state budget check.
pub(super) struct Recipe {
    pub(super) base: Rc<ModelSimState>,
    fields: Rc<Vec<Field>>,
    values: Vec<Value>,
}

impl Recipe {
    /// The recipe's field values layered over its base objects, each copied
    /// under the bounds of `ctx`; `Ok(None)` for a malformed optional value
    /// or a missing object.
    #[implements("FR-120-AC-37", "FR-126-AC-26")]
    pub(super) fn overrides(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<encode::InitialOverrides>, ExpansionFailure> {
        let mut overrides = encode::InitialOverrides::new();
        for (field, value) in self.fields.iter().zip(&self.values) {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let value = if field.optional {
                let Value::Option(value) = value else {
                    return Ok(None);
                };
                let Some(value) = value.payload() else {
                    continue;
                };
                value
            } else {
                value
            };
            if !self
                .base
                .state()
                .populations
                .get(&field.population)
                .is_some_and(|objects| objects.contains_key(field.object.as_str()))
            {
                return Ok(None);
            }
            let value = value
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?;
            overrides
                .entry(field.population.clone())
                .or_default()
                .entry(field.object.clone())
                .or_default()
                .insert(field.field.clone(), value);
        }
        Ok(Some(overrides))
    }

    /// The state the recipe assigns, built under the bounds of `ctx`;
    /// `Ok(None)` when a field cannot be written.
    #[implements("FR-120-AC-37", "FR-126-AC-26", "FR-226-AC-13")]
    pub(super) fn materialize(
        self,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<ModelSimState>, ExpansionFailure> {
        let mut state = assignment::copy(&self.base, ctx)?;
        for (field, value) in self.fields.iter().zip(self.values) {
            if assignment::assign(&mut state, field, value, ctx)?.is_none() {
                return Ok(None);
            }
        }
        Ok(Some(state))
    }
}

/// The value each field's digit selects, in field order; `Ok(None)` past a
/// domain's end.
#[implements("FR-120-AC-37", "FR-226-AC-13")]
fn choices(
    fields: &[Field],
    digits: &[u128],
    ctx: &EvalContext<'_>,
) -> Result<Option<Vec<Value>>, ExpansionFailure> {
    let mut admission = Values::new(ctx);
    let mut values = Vec::new();
    let room = admission.capacity_room(&mut values, fields.len());
    required(&mut admission, room)?;
    for (field, digit) in fields.iter().zip(digits) {
        let polled = admission.poll();
        required(&mut admission, polled)?;
        let Some(value) = field.values.nth(*digit, ctx).map_err(construction_stop)? else {
            return Ok(None);
        };
        let pushed = admission.push(&mut values, value);
        required(&mut admission, pushed)?;
    }
    Ok(Some(values))
}

enum Product {
    Pending,
    Running {
        base: Rc<ModelSimState>,
        fields: Rc<Vec<Field>>,
        assignments: Odometer,
    },
    Done,
}

/// The product recipes, the last field varying fastest, pulled one at a time.
/// The field domains are prepared on the first pull. Sampling and
/// reachability share these domains, including active FR-190 size bounds.
pub(super) struct Recipes<'s, 'a> {
    system: &'s ModelSystem<'a>,
    product: Product,
}

impl Recipes<'_, '_> {
    /// The next recipe under the bounds of `ctx`; a stop ends the recipes.
    #[implements("FR-120-AC-37", "FR-752-AC-12", "FR-126-AC-26")]
    pub(super) fn next_with(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Recipe, ExpansionFailure>> {
        let next = self.pull(ctx);
        if !matches!(next, Ok(Some(_))) {
            self.product = Product::Done;
        }
        next.transpose()
    }

    fn pull(&mut self, ctx: &EvalContext<'_>) -> Result<Option<Recipe>, ExpansionFailure> {
        if matches!(self.product, Product::Pending) {
            let Some((base, fields)) = preparation::prepared(self.system, ctx)? else {
                return Ok(None);
            };
            let mut admission = Values::new(ctx);
            let mut radices = Vec::new();
            let room = admission.capacity_room(&mut radices, fields.len());
            required(&mut admission, room)?;
            for field in &fields {
                let count = field.values.len(ctx).map_err(construction_stop)?;
                let pushed = admission.push(&mut radices, count);
                required(&mut admission, pushed)?;
            }
            self.product = Product::Running {
                base: Rc::new(base),
                fields: Rc::new(fields),
                assignments: Odometer::new(radices),
            };
        }
        let Product::Running {
            base,
            fields,
            assignments,
        } = &mut self.product
        else {
            return Ok(None);
        };
        ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let Some(digits) = assignments.next_digits() else {
            return Ok(None);
        };
        let Some(values) = choices(fields, &digits, ctx)? else {
            return Ok(None);
        };
        Ok(Some(Recipe {
            base: Rc::clone(base),
            fields: Rc::clone(fields),
            values,
        }))
    }
}

/// The recipes of `system`'s complete initial domain.
#[implements("FR-120-AC-37", "FR-752-AC-12", "FR-126-AC-26")]
pub(super) const fn recipes<'s, 'a>(system: &'s ModelSystem<'a>) -> Recipes<'s, 'a> {
    Recipes {
        system,
        product: Product::Pending,
    }
}

/// The states of `system`'s complete initial domain, each materialized from
/// its recipe when pulled.
pub(super) struct States<'s, 'a>(Recipes<'s, 'a>);

impl States<'_, '_> {
    /// The next state under the bounds of `ctx`; a stop ends the states.
    #[implements("FR-120-AC-37", "FR-752-AC-12")]
    pub(super) fn next_with(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<ModelSimState, ExpansionFailure>> {
        let state = match self.0.next_with(ctx)? {
            Ok(recipe) => recipe
                .materialize(ctx)
                .and_then(|state| state.ok_or_else(|| walk::stop(BROKEN))),
            Err(stop) => Err(stop),
        };
        if state.is_err() {
            self.0.product = Product::Done;
        }
        Some(state)
    }
}

#[implements("FR-120-AC-37", "FR-752-AC-12")]
pub(super) const fn states<'s, 'a>(system: &'s ModelSystem<'a>) -> States<'s, 'a> {
    States(recipes(system))
}

/// Pull the first recipe's state under the diagnostic value constructor.
#[implements("FR-226-AC-13")]
pub(super) fn first_with_constructor(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
) -> Result<Option<ModelSimState>, ExpansionFailure> {
    constructed(construct, |ctx, admission| {
        // Register the base's shared backing before any copy of it is made.
        if let Some(original) = system.initial_base.first() {
            admission
                .retain_state_inputs(original.state())
                .map_err(construction_stop)?;
        }
        let Some(recipe) = recipes(system).next_with(ctx).transpose()? else {
            return Ok(None);
        };
        let Some(first) = recipe.materialize(ctx)? else {
            return Ok(None);
        };
        #[cfg(feature = "test-support")]
        let _ = system.generated_initial.try_update(
            std::sync::atomic::Ordering::Relaxed,
            std::sync::atomic::Ordering::Relaxed,
            |count| Some(count.saturating_add(1)),
        );
        let original = system
            .initial_base
            .first()
            .ok_or_else(|| walk::stop(BROKEN))?;
        admission
            .adopt_constructed_state(original.state(), first.state())
            .map_err(construction_stop)?;
        Ok(Some(first))
    })
}

/// Draw one product index without retaining its other states. Integer choice
/// uses the same pinned step-0 draw even when the product exceeds machine size.
#[implements("FR-120-AC-37", "FR-752-AC-12")]
pub(super) fn draw(
    system: &ModelSystem<'_>,
    point: ChoicePoint,
    ctx: &EvalContext<'_>,
) -> Result<Option<ModelSimState>, ExpansionFailure> {
    let Some((mut state, fields)) = preparation::prepared(system, ctx)? else {
        return Ok(None);
    };
    let mut cache = TextCache::default();
    let mut admission = Values::new(ctx);
    let mut counts = Vec::new();
    let room = admission.capacity_room(&mut counts, fields.len());
    required(&mut admission, room)?;
    for field in &fields {
        let Some(count) = field
            .values
            .exact_len_with_cache(&mut cache, ctx)
            .map_err(construction_stop)?
        else {
            return Ok(None);
        };
        let pushed = admission.push(&mut counts, count);
        required(&mut admission, pushed)?;
    }
    let mut total = Integer::one();
    for count in &counts {
        let product = admission.integer_mul(&total, count);
        total = required(&mut admission, product)?;
    }
    let Some((mut index, _)) = choose_integer(point, &total, ctx.bounds(), ctx.builder())
        .map_err(ExpansionFailure::from_stop)?
    else {
        return Ok(None);
    };
    for (field, count) in fields.iter().zip(&counts).rev() {
        let Ok(divisor) = NonZeroInteger::try_from(count) else {
            return Ok(None);
        };
        let parts = admission.integer_div_mod_floor(&index, divisor);
        let (quotient, digit) = required(&mut admission, parts)?;
        let Some(value) = field
            .values
            .nth_exact_with_cache(&digit, &mut cache, ctx)
            .map_err(construction_stop)?
        else {
            return Ok(None);
        };
        if assignment::assign(&mut state, field, value, ctx)?.is_none() {
            return Ok(None);
        }
        index = quotient;
    }
    Ok(Some(state))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context::EvalContext;
    use crate::simulation::model::ModelCheckInput;
    use crate::simulation::sampled::world::{Model, World};
    use crate::simulation::subject::InitialStateRefusal;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn drain(
        mut initials: crate::simulation::model::AdmittedInitials<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Vec<Result<ModelSimState, InitialStateRefusal>> {
        std::iter::from_fn(|| initials.pull(ctx)).collect()
    }

    #[test]
    #[trace("FR-120-AC-37", "FR-126-AC-26", "FR-259-AC-6", "FR-259-AC-7")]
    fn shared_object_storage_keeps_initial_assignments_and_budget_prefix_distinct() {
        let package = "test/shared-initial-domain";
        let world = World::new(&Model {
            package,
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Level", 0, 1)],
            fields: vec![("value", format!("ix://{package}/Level"))],
            operations: Vec::new(),
            body: "invariant Safe using v on M::Cell at current { true }".to_owned(),
            initial: json!({"value": {"integer": "0"}}),
        })
        .with_universe_keys(&["a", "b"]);
        let mut request = world.request_input(ModelCheckInput::source(&world.package), 1_000);
        request.initial.clear();
        let bounds = crate::simulation::test_route::bounds();
        let mut ctx = crate::simulation::test_route::root(&bounds);
        let mut system =
            ModelSystem::new_for_initial_domain(request, &mut ctx).expect("initial domain");
        let base = system.initial_base.first_mut().expect("skeletal base");
        let objects = base
            .state_mut()
            .populations
            .values_mut()
            .next()
            .expect("cells");
        let shared = objects.get("a").expect("a").clone();
        Arc::make_mut(objects).insert(Arc::<str>::from("b"), shared);
        assert!(Arc::ptr_eq(&objects["a"], &objects["b"]));
        let states: Vec<_> = drain(system.generated_initial_for_check(4, None), &ctx)
            .into_iter()
            .collect::<Result<_, _>>()
            .expect("all four assignments fit");
        let value = |state: &ModelSimState, key: &str| {
            let objects = state.state().populations.values().next().expect("cells");
            let Value::Integer(value) = &**objects[key].fields.values().next().expect("value")
            else {
                panic!("integer value")
            };
            let (bounds, storage) = crate::test_support::context();
            crate::test_support::built(value.to_decimal_text(&bounds, &storage)).to_string()
        };
        assert_eq!(
            states
                .iter()
                .map(|state| (value(state, "a"), value(state, "b")))
                .collect::<Vec<_>>(),
            [("0", "0"), ("0", "1"), ("1", "0"), ("1", "1")]
                .map(|(a, b)| (a.to_owned(), b.to_owned()))
        );
        let limited = drain(system.generated_initial_for_check(3, None), &ctx);
        assert_eq!(limited.len(), 4);
        for (entry, full) in limited.iter().take(3).zip(&states) {
            let state = entry.as_ref().expect("admitted prefix");
            assert_eq!(
                (value(state, "a"), value(state, "b")),
                (value(full, "a"), value(full, "b"))
            );
        }
        assert!(matches!(
            limited.last(),
            Some(Err(InitialStateRefusal::OverBudget(3)))
        ));
        let objects = system.initial_base[0]
            .state()
            .populations
            .values()
            .next()
            .expect("base cells");
        assert!(Arc::ptr_eq(&objects["a"], &objects["b"]));
        assert!(objects["a"].fields.is_empty());
        use crate::simulation::{SymmetryClass, SymmetryGroup};
        use filament_semantic_value::identity_limits::IdentityLimits;
        use fsl_foundation::diagnostic::EncodingRefusal;
        let population = system.initial_base[0]
            .state()
            .populations
            .keys()
            .next()
            .expect("cells population")
            .clone();
        let group = SymmetryGroup {
            classes: vec![SymmetryClass {
                population: population.clone(),
                keys: vec!["a".to_owned(), "b".to_owned()],
            }],
        };
        assert!(!group.is_trivial());
        // The first two assignments fill the two distinct slots. (1,0)
        // is symmetric to (0,1), but (1,1) would consume a third slot.
        let distinct = std::cell::Cell::new(0);
        let mut roots = system.generated_initial_for_search(
            2,
            Some(&group),
            IdentityLimits::default(),
            Some(&distinct),
        );
        #[cfg(feature = "test-support")]
        let before = system.generated_initial_count();
        for (index, expected) in states.iter().take(3).enumerate() {
            distinct.set(index);
            let root = roots.pull(&ctx).unwrap().expect("two canonical roots fit");
            assert_eq!(
                (value(&root, "a"), value(&root, "b")),
                (value(expected, "a"), value(expected, "b"))
            );
        }
        assert!(matches!(
            roots.pull(&ctx),
            Some(Err(InitialStateRefusal::OverBudget(2)))
        ));
        assert!(roots.pull(&ctx).is_none());
        #[cfg(feature = "test-support")]
        assert_eq!(system.generated_initial_count() - before, 3);
        let exact = states
            .iter()
            .map(|state| {
                u64::try_from(
                    system
                        .state_key(state, IdentityLimits::default(), &ctx)
                        .expect("complete initial key")
                        .0
                        .len(),
                )
                .expect("small key")
            })
            .max()
            .expect("four initial states");
        for bound in [exact, IdentityLimits::default().input_bytes, u64::MAX] {
            let generated = drain(
                system.generated_initial_for_check_with_identity(
                    4,
                    Some(&group),
                    IdentityLimits { input_bytes: bound },
                ),
                &ctx,
            )
            .into_iter()
            .collect::<Result<Vec<_>, _>>()
            .expect("symmetric initial keys fit the complete allowance");
            assert_eq!(generated.len(), states.len());
        }
        let declaration_bound = u64::try_from(
            encode::declaration_text(
                &population,
                filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
            )
            .expect("complete declaration text")
            .len(),
        )
        .expect("small declaration");
        assert!(declaration_bound < exact);
        for bound in [0, declaration_bound, exact - 1] {
            let bounded = system
                .generated_initial_for_search(
                    2,
                    Some(&group),
                    IdentityLimits { input_bytes: bound },
                    Some(&distinct),
                )
                .pull(&ctx)
                .expect("bounded projection");
            let Err(InitialStateRefusal::Encoding(EncodingRefusal::Limit(limit))) = bounded else {
                panic!("identity refusal precedes comparison with the admitted prefix");
            };
            assert_eq!(limit.setting(), fsl_foundation::Setting::IdentityInputBytes);
            assert_eq!(limit.configured_bound(), bound);
            assert!(limit.actual() > u128::from(bound));
            let denied = system
                .generated_initial_for_check_with_identity(
                    4,
                    Some(&group),
                    IdentityLimits { input_bytes: bound },
                )
                .pull(&ctx)
                .expect("first recipe settles");
            let Err(InitialStateRefusal::Encoding(EncodingRefusal::Limit(limit))) = denied else {
                panic!("symmetry pre-sort and final writer preserve typed identity refusal");
            };
            assert_eq!(limit.setting(), fsl_foundation::Setting::IdentityInputBytes);
            assert_eq!(limit.configured_bound(), bound);
            assert!(limit.actual() > u128::from(bound));
        }
        drop(roots);
        // Feed the same complete assignments as supplied starts. Mapping
        // receives one image per distinct root, but both input occurrences
        // count when the second root is repeated after reaching capacity.
        system.initial_domain = false;
        system.initial_stages.clear();
        system.initial_base = [0, 1, 1, 2].map(|i| states[i].clone()).to_vec();
        #[cfg(feature = "test-support")]
        let before = system.generated_initial_count();
        let mut mapped = system.initial_distinct_for_mapping(2);
        for expected in states.iter().take(2) {
            let state = mapped.pull(&ctx).unwrap().expect("admitted image");
            assert_eq!(
                (value(&state, "a"), value(&state, "b")),
                (value(expected, "a"), value(expected, "b"))
            );
        }
        assert!(matches!(
            mapped.pull(&ctx),
            Some(Err(InitialStateRefusal::OverBudget(2)))
        ));
        assert!(mapped.pull(&ctx).is_none());
        #[cfg(feature = "test-support")]
        assert_eq!(system.generated_initial_count() - before, 3);
    }
}
