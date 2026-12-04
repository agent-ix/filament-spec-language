// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned copy/key group orbit exploration over the original model view.

use super::{key, permutation, runs::Runs};
use filament_checked::model::hyper::{CopyGenerator, CopyGroup};
use filament_checked::model::temporal::FormulaNodeId;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::AutomatonError;
use fsl_eval::hyper::{Halt, HyperState, Property};
use fsl_eval::simulation::{EncodingRefusal, ExpansionStop, Permutation};
use std::collections::BTreeSet;

pub(super) struct CopyAction {
    pub(super) variables: Vec<String>,
    pub(super) generators: Vec<CopyGenerator>,
}

impl CopyAction {
    pub(super) fn new<'a>(variables: impl IntoIterator<Item = &'a str>, group: &CopyGroup) -> Self {
        Self {
            variables: variables.into_iter().map(str::to_owned).collect(),
            generators: group.generators().to_vec(),
        }
    }
}

/// A member of an orbit: the state, its key, and where its components came
/// from. Component `k` of the state is component `positions[k]` of the first
/// member, and its keys are the first member's renamed by `renaming`.
struct OrbitMember {
    state: HyperState,
    key: Vec<u8>,
    positions: Vec<usize>,
    renaming: Permutation,
}

impl OrbitMember {
    /// This member after `generator` exchanges its two variables.
    fn after_exchange(&self, generator: &CopyGenerator, state: HyperState, key: Vec<u8>) -> Self {
        let mut positions = self.positions.clone();
        positions.swap(generator.first(), generator.second());
        Self {
            state,
            key,
            positions,
            renaming: self.renaming.clone(),
        }
    }

    /// This member after `generator` renames the keys of every component.
    fn after_renaming(&self, generator: &Permutation, state: HyperState, key: Vec<u8>) -> Self {
        Self {
            state,
            key,
            positions: self.positions.clone(),
            renaming: permutation::compose(generator, &self.renaming),
        }
    }
}

impl Runs<'_, '_> {
    /// The canonical form of `state` under the product of the copy group and
    /// the key symmetry the product was built with, and the permutation that
    /// maps `state` to it (FR-174 "Canonicalisation"): the member of the
    /// orbit with the least key. The permutation moves the trace variables
    /// of [`copy_population`] by the copy swap and the keys of each
    /// population by the diagonal action.
    ///
    /// # Errors
    ///
    /// The stop the exploration engine takes; [`Self::take_halt`] says why.
    pub(super) fn canonicalise(
        &self,
        state: &HyperState,
    ) -> Result<(HyperState, Permutation), ExpansionStop> {
        let mut orbit = vec![OrbitMember {
            key: self.key_bytes(state)?,
            state: state.clone(),
            positions: (0..state.components.len()).collect(),
            renaming: permutation::identity(),
        }];
        let mut seen: BTreeSet<Vec<u8>> = BTreeSet::from([orbit[0].key.clone()]);
        let mut next = 0;
        while let Some(member) = orbit.get(next) {
            let mut found = Vec::new();
            for (index, generator) in self
                .copy_swap
                .iter()
                .flat_map(|swap| swap.generators.iter())
                .enumerate()
            {
                let exchanged = self.exchange(member, index, generator)?;
                if seen.insert(exchanged.key.clone()) {
                    found.push(exchanged);
                }
            }
            for generator in &self.key_generators {
                let renamed = self.rename(member, generator)?;
                if seen.insert(renamed.key.clone()) {
                    found.push(renamed);
                }
            }
            orbit.extend(found);
            next += 1;
        }
        let least = orbit
            .iter()
            .min_by(|left, right| left.key.cmp(&right.key))
            .ok_or_else(|| self.fault("an-orbit-has-a-member"))?;
        let swapped = match &self.copy_swap {
            Some(swap) => permutation::of(
                &permutation::copy_population(),
                least.positions.iter().enumerate().map(|(slot, from)| {
                    (swap.variables[*from].clone(), swap.variables[slot].clone())
                }),
            ),
            None => permutation::identity(),
        };
        Ok((
            least.state.clone(),
            permutation::compose(&swapped, &least.renaming),
        ))
    }

    /// `member` with `generator` applied to the keys of every component.
    fn rename(
        &self,
        member: &OrbitMember,
        generator: &Permutation,
    ) -> Result<OrbitMember, ExpansionStop> {
        let components = self
            .joint
            .systems
            .iter()
            .zip(&member.state.components)
            .map(|(system, component)| system.permute(component, generator))
            .collect::<Result<Vec<_>, _>>()?;
        let property_key = self.property_key(&member.state.property);
        let state = HyperState {
            components,
            property: member.state.property.clone(),
            property_key: Some(std::rc::Rc::new(property_key)),
            unknown_successors: member.state.unknown_successors,
        };
        let key = self.key_bytes(&state)?;
        Ok(member.after_renaming(generator, state, key))
    }

    /// `member` with generator `index` applied: the two variables'
    /// components exchanged and the automaton state renamed to match.
    fn exchange(
        &self,
        member: &OrbitMember,
        index: usize,
        generator: &CopyGenerator,
    ) -> Result<OrbitMember, ExpansionStop> {
        let mut components = member.state.components.clone();
        components.swap(generator.first(), generator.second());
        let property = match &member.state.property {
            Property::After(at) => {
                let exchanged = self.automaton.borrow_mut().exchange(*at, index);
                Property::After(exchanged.map_err(|error| self.automaton_stop(&error))?)
            }
            Property::Dead => Property::Dead,
            Property::Undefined {
                atom,
                cause,
                partner,
            } => Property::Undefined {
                atom: self.exchanged_atom(*atom, generator)?,
                cause: cause.clone(),
                partner: partner.clone(),
            },
            Property::Witnesses(_) | Property::Rejected | Property::MatchUndefined { .. } => {
                return Err(self.fault("a-self-composition-state-has-a-self-composition-property"))
            }
        };
        let property_key = self.property_key(&property);
        let state = HyperState {
            components,
            property,
            property_key: Some(std::rc::Rc::new(property_key)),
            unknown_successors: member.state.unknown_successors,
        };
        let key = self.key_bytes(&state)?;
        Ok(member.after_exchange(generator, state, key))
    }

    /// The atom `generator` takes `atom` to.
    fn exchanged_atom(
        &self,
        atom: FormulaNodeId,
        generator: &CopyGenerator,
    ) -> Result<FormulaNodeId, ExpansionStop> {
        let automaton = self.automaton.borrow();
        let atoms = automaton.atoms();
        atoms
            .iter()
            .position(|known| *known == atom)
            .and_then(|index| generator.atoms().get(index))
            .and_then(|image| atoms.get(*image))
            .copied()
            .ok_or_else(|| self.fault("an-undefined-atom-is-an-atom-of-the-body"))
    }

    /// The atom of the body that reads, in the state whose component `k` is
    /// the stored state's component `positions[k]`, what `atom` reads in the
    /// stored state: the atom to name in a counterexample concretised by
    /// `positions` (FR-174 "Counterexamples and verdicts"). `None` when
    /// `positions` is no element of the copy group.
    pub fn concrete_atom(&self, atom: FormulaNodeId, positions: &[usize]) -> Option<FormulaNodeId> {
        let Some(swap) = &self.copy_swap else {
            return Some(atom);
        };
        let automaton = self.automaton.borrow();
        let atoms = automaton.atoms();
        let stored = atoms.iter().position(|known| *known == atom)?;
        let mut elements = vec![(
            (0..positions.len()).collect::<Vec<_>>(),
            (0..atoms.len()).collect::<Vec<_>>(),
        )];
        let mut seen: BTreeSet<Vec<usize>> = BTreeSet::from([elements[0].0.clone()]);
        let mut next = 0;
        while let Some((held, letters)) = elements.get(next).cloned() {
            if held == positions {
                // Atom `x` of the concrete letters reads atom `letters[x]` of
                // the stored ones.
                let concrete = letters.iter().position(|read| *read == stored)?;
                return atoms.get(concrete).copied();
            }
            for generator in &swap.generators {
                let mut moved = held.clone();
                moved.swap(generator.first(), generator.second());
                if seen.insert(moved.clone()) {
                    let read = generator.atoms().iter().map(|a| letters[*a]).collect();
                    elements.push((moved, read));
                }
            }
            next += 1;
        }
        None
    }

    /// The canonical encoding of `state`'s key: what orders an orbit.
    fn key_bytes(&self, state: &HyperState) -> Result<Vec<u8>, ExpansionStop> {
        let identity = IdentityLimits::default();
        quire_canonical::to_vec(
            &key::of(&self.joint.systems, state, &self.automaton.borrow()),
            quire_canonical::Limits::new(identity.input_bytes),
        )
        .map_err(|error| {
            self.joint
                .record(Halt::Encoding(EncodingRefusal::of(&error, identity)))
        })
    }

    fn automaton_stop(&self, error: &AutomatonError) -> ExpansionStop {
        match error {
            AutomatonError::StateLimit { limit } => self.joint.record(Halt::Automaton(*limit)),
            _ => self.fault("a-reached-automaton-state-exchanges"),
        }
    }

    fn fault(&self, invariant: &'static str) -> ExpansionStop {
        self.joint.record(Halt::Fault(InternalFault::new(
            "hyper-copy-swap",
            invariant,
        )))
    }
}
