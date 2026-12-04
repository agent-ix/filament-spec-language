// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120: the complete initial-state domain over supplied population keys.

use std::{collections::BTreeMap, rc::Rc, sync::Arc};

use crate::simulation::choice::{choose_integer, ChoicePoint};
use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, NonZeroInteger, Value, ValueType};
use fsl_semantics::model::state::{ModelState, StateObject, StatePopulation};
use ix_trace_rs::implements;

use super::{
    domain::{Domain, Odometer, TextCache},
    encode, ModelSimState, ModelSystem,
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

#[implements("FR-120-AC-37", "FR-752-AC-12")]
fn prepared(
    system: &ModelSystem<'_>,
) -> Result<Option<(ModelSimState, Vec<Field>)>, crate::simulation::ExpansionStop> {
    let mut fields = Vec::new();
    let Some(base) = system.initial_base.first() else {
        return Ok(None);
    };
    let references: Vec<_> = base
        .state()
        .populations
        .values()
        .flat_map(|objects| {
            objects.iter().filter_map(|(key, object)| {
                system
                    .model
                    .object_reference(&object.type_identity, key)
                    .ok()
            })
        })
        .collect();
    for (population, objects) in &base.state().populations {
        for (object, row) in objects.iter() {
            for field in system.fields.get(&row.type_identity).into_iter().flatten() {
                let ty = if field.optional {
                    ValueType::option(field.value_type.clone())
                } else {
                    field.value_type.clone()
                };
                let Some(values) = system.value_domain(&ty, &references)? else {
                    return Ok(None);
                };
                fields.push(Field {
                    population: population.clone(),
                    object: object.to_string(),
                    field: field.key.clone(),
                    optional: field.optional,
                    values,
                });
            }
        }
    }
    Ok(Some((base.clone(), fields)))
}

#[implements("FR-120-AC-37", "FR-752-AC-12")]
fn assign(state: &mut ModelSimState, field: &Field, value: Value) -> Option<()> {
    let row = state
        .state_mut()
        .object_mut(&field.population, &field.object)?;
    if field.optional {
        let Value::Option(value) = value else {
            return None;
        };
        if let Some(value) = value.payload() {
            row.fields.insert(field.field.clone(), value.clone());
        }
    } else {
        row.fields.insert(field.field.clone(), value);
    }
    Some(())
}

/// A product recipe borrows the skeletal objects until its canonical key is
/// admitted. Only the field values are selected before the state budget check.
pub(super) struct Recipe {
    pub(super) base: Rc<ModelSimState>,
    fields: Rc<Vec<Field>>,
    values: Vec<Value>,
}

impl Recipe {
    #[implements("FR-120-AC-37", "FR-126-AC-26")]
    pub(super) fn overrides(&self) -> Option<encode::InitialOverrides> {
        let mut overrides = encode::InitialOverrides::new();
        for (field, value) in self.fields.iter().zip(&self.values) {
            let value = if field.optional {
                let Value::Option(value) = value else {
                    return None;
                };
                let Some(value) = value.payload() else {
                    continue;
                };
                value
            } else {
                value
            };
            self.base
                .state()
                .populations
                .get(&field.population)?
                .get(field.object.as_str())?;
            overrides
                .entry(field.population.clone())
                .or_default()
                .entry(field.object.clone())
                .or_default()
                .insert(field.field.clone(), value.clone());
        }
        Some(overrides)
    }

    #[implements("FR-120-AC-37", "FR-126-AC-26")]
    pub(super) fn materialize(self) -> Option<ModelSimState> {
        let mut state = (*self.base).clone();
        for (field, value) in self.fields.iter().zip(self.values) {
            assign(&mut state, field, value)?;
        }
        Some(state)
    }
}

/// Range fields lazily, with the last field varying fastest. Sampling and
/// reachability share these domains, including active FR-190 size bounds.
#[implements("FR-120-AC-37", "FR-752-AC-12", "FR-126-AC-26")]
pub(super) fn recipes(
    system: &ModelSystem<'_>,
) -> Box<dyn Iterator<Item = Result<Recipe, crate::simulation::ExpansionStop>>> {
    let (base, fields) = match prepared(system) {
        Ok(Some(prepared)) => prepared,
        Ok(None) => return Box::new(std::iter::empty()),
        Err(stop) => return Box::new(std::iter::once(Err(stop))),
    };
    let mut assignments = Odometer::new(fields.iter().map(|field| field.values.len()).collect());
    let base = Rc::new(base);
    let fields = Rc::new(fields);
    Box::new(std::iter::from_fn(move || {
        let values = fields
            .iter()
            .zip(assignments.next_digits()?)
            .map(|(field, index)| field.values.nth(index))
            .collect::<Option<_>>()?;
        Some(Ok(Recipe {
            base: Rc::clone(&base),
            fields: Rc::clone(&fields),
            values,
        }))
    }))
}

#[implements("FR-120-AC-37", "FR-752-AC-12")]
pub(super) fn states(
    system: &ModelSystem<'_>,
) -> Box<dyn Iterator<Item = Result<ModelSimState, crate::simulation::ExpansionStop>>> {
    Box::new(recipes(system).map(|recipe| {
        recipe.and_then(|recipe| {
            recipe
                .materialize()
                .ok_or_else(|| super::walk::stop(super::BROKEN))
        })
    }))
}

/// Draw one product index without retaining its other states. Integer choice
/// uses the same pinned step-0 draw even when the product exceeds machine size.
#[implements("FR-120-AC-37", "FR-752-AC-12")]
pub(super) fn draw(
    system: &ModelSystem<'_>,
    point: ChoicePoint,
) -> Result<Option<ModelSimState>, crate::simulation::ExpansionStop> {
    let Some((mut state, fields)) = prepared(system)? else {
        return Ok(None);
    };
    Ok((|| {
        let mut cache = TextCache::default();
        let counts: Vec<_> = fields
            .iter()
            .map(|field| field.values.exact_len_with_cache(&mut cache))
            .collect::<Option<_>>()?;
        let total = counts
            .iter()
            .fold(Integer::one(), |total, count| total.mul(count));
        let (mut index, _) = choose_integer(point, &total)?;
        for (field, count) in fields.iter().zip(counts).rev() {
            let (quotient, digit) = index.div_mod_floor(NonZeroInteger::try_from(&count).ok()?);
            let value = field.values.nth_exact_with_cache(&digit, &mut cache)?;
            assign(&mut state, field, value)?;
            index = quotient;
        }
        Some(state)
    })())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::model::ModelCheckInput;
    use crate::simulation::sampled::world::{Model, World};
    use crate::simulation::subject::InitialStateRefusal;
    use ix_trace_rs::trace;
    use serde_json::json;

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
        let mut system = ModelSystem::new_for_initial_domain(request).expect("initial domain");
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
        let states: Vec<_> = system
            .generated_initial_for_check(4, None)
            .collect::<Result<_, _>>()
            .expect("all four assignments fit");
        let value = |state: &ModelSimState, key: &str| {
            let objects = state.state().populations.values().next().expect("cells");
            let Value::Integer(value) = objects[key].fields.values().next().expect("value") else {
                panic!("integer value")
            };
            value.to_string()
        };
        assert_eq!(
            states
                .iter()
                .map(|state| (value(state, "a"), value(state, "b")))
                .collect::<Vec<_>>(),
            [("0", "0"), ("0", "1"), ("1", "0"), ("1", "1")]
                .map(|(a, b)| (a.to_owned(), b.to_owned()))
        );
        let limited: Vec<_> = system.generated_initial_for_check(3, None).collect();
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
        use crate::simulation::{EncodingRefusal, SymmetryClass, SymmetryGroup};
        use filament_semantic_value::identity_limits::IdentityLimits;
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
        let exact = states
            .iter()
            .map(|state| {
                u64::try_from(
                    system
                        .state_key(state, IdentityLimits::default())
                        .expect("complete initial key")
                        .0
                        .len(),
                )
                .expect("small key")
            })
            .max()
            .expect("four initial states");
        for bound in [exact, IdentityLimits::default().input_bytes, u64::MAX] {
            let generated = system
                .generated_initial_for_check_with_identity(
                    4,
                    Some(&group),
                    IdentityLimits { input_bytes: bound },
                )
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
            let denied = system
                .generated_initial_for_check_with_identity(
                    4,
                    Some(&group),
                    IdentityLimits { input_bytes: bound },
                )
                .next()
                .expect("first recipe settles");
            let Err(InitialStateRefusal::Encoding(EncodingRefusal::Limit(limit))) = denied else {
                panic!("symmetry pre-sort and final writer preserve typed identity refusal");
            };
            assert_eq!(limit.setting(), fsl_foundation::Setting::IdentityInputBytes);
            assert_eq!(limit.configured_bound(), bound);
            assert!(limit.actual() > u128::from(bound));
        }
    }
}
