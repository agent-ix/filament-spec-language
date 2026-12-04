// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned retention and restoration over native reconstruction storage.

use super::super::automaton::Automaton;
use super::key;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::hyper::{
    HyperReconstruction, HyperState, ModelComponentReconstruction, Property,
    PropertyReconstruction, WitnessMember, WitnessMemberReconstruction, WitnessSet,
};
use fsl_eval::simulation::model::{ModelRestoreError, ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use std::rc::Rc;

fn capture_component(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Result<ModelComponentReconstruction, quire_canonical::Error> {
    if let Some(payload) = system.packed_state(state) {
        return Ok(ModelComponentReconstruction::Packed(payload));
    }
    quire_canonical::to_vec(
        &system.key(state),
        quire_canonical::Limits::new(IdentityLimits::default().input_bytes),
    )
    .map(ModelComponentReconstruction::CanonicalKey)
}

fn restore_component(
    system: &ModelSystem<'_>,
    reconstruction: &ModelComponentReconstruction,
) -> Result<ModelSimState, ModelRestoreError> {
    match reconstruction {
        ModelComponentReconstruction::Packed(payload) => system
            .restore_packed_state(payload)
            .ok_or(ModelRestoreError::Malformed(
                "retained model payload is not recognized by its system",
            ))?
            .map_err(|_| {
                ModelRestoreError::Malformed("retained model payload could not be restored")
            }),
        ModelComponentReconstruction::CanonicalKey(key) => {
            system.restore_state_key_for_reconstruction(key, IdentityLimits::default())
        }
    }
}

pub(super) fn capture(
    systems: &[&ModelSystem<'_>],
    state: &HyperState,
) -> Result<HyperReconstruction, quire_canonical::Error> {
    let components = systems
        .iter()
        .zip(&state.components)
        .map(|(system, component)| capture_component(system, component))
        .collect::<Result<Vec<_>, _>>()?;
    let property = match &state.property {
        Property::Witnesses(witnesses) => {
            let existential = systems.iter().skip(state.components.len());
            let members = witnesses
                .members
                .iter()
                .map(|member| {
                    let components = existential
                        .clone()
                        .zip(&member.states)
                        .map(|(system, component)| capture_component(system, component))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok(WitnessMemberReconstruction {
                        components,
                        automaton: member.automaton,
                        partner: Rc::clone(&member.partner),
                    })
                })
                .collect::<Result<Vec<_>, quire_canonical::Error>>()?;
            PropertyReconstruction::Witnesses(members)
        }
        property => PropertyReconstruction::State(property.clone()),
    };
    Ok(HyperReconstruction {
        components,
        property,
        unknown_successors: state.unknown_successors,
    })
}

pub(super) fn restore(
    reconstruction: &HyperReconstruction,
    systems: &[&ModelSystem<'_>],
    automaton: &Automaton<'_>,
) -> Result<HyperState, ModelRestoreError> {
    let components = systems
        .iter()
        .zip(&reconstruction.components)
        .map(|(system, reconstruction)| restore_component(system, reconstruction))
        .collect::<Result<Vec<_>, _>>()?;
    let property = match &reconstruction.property {
        PropertyReconstruction::State(property) => property.clone(),
        PropertyReconstruction::Witnesses(records) => {
            let existential = systems.iter().skip(reconstruction.components.len());
            let members = records
                .iter()
                .map(|record| {
                    let states = existential
                        .clone()
                        .zip(&record.components)
                        .map(|(system, reconstruction)| restore_component(system, reconstruction))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok(WitnessMember {
                        states,
                        automaton: record.automaton,
                        partner: Rc::clone(&record.partner),
                    })
                })
                .collect::<Result<Vec<_>, ModelRestoreError>>()?;
            Property::Witnesses(WitnessSet { members })
        }
    };
    Ok(key::state(
        components,
        property,
        reconstruction.unknown_successors,
        systems,
        automaton,
    ))
}
