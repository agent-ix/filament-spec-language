// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned assembly of product keys from already stepped native data.

use super::super::automaton::Automaton;
use crate::certificate::resources::CheckerResourceRefusal;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::automaton::{AutomatonError, StateId};
use fsl_eval::hyper::{HyperKey, HyperState, Partner, Property, PropertyKey, WitnessMember};
use fsl_eval::simulation::model::{ModelKey, ModelSimState, ModelSystem};
use fsl_eval::simulation::{StateKey, TransitionSystem};
use std::rc::Rc;

/// An infallible trait boundary must retain an actual resource denial rather
/// than substituting a key that could enter a vertex or evidence set.
pub(super) enum FallibleKey {
    Ready(HyperKey),
    Denied(CheckerResourceRefusal),
}

impl FallibleKey {
    pub(super) fn admitted(self) -> Result<HyperKey, CheckerResourceRefusal> {
        match self {
            Self::Ready(key) => Ok(key),
            Self::Denied(cause) => Err(cause),
        }
    }
}

impl quire_canonical::Encode for FallibleKey {
    fn encode_into<S: quire_canonical::Sink + ?Sized>(
        &self,
        writer: &mut quire_canonical::Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        match self {
            Self::Ready(key) => quire_canonical::Encode::encode_into(key, writer),
            Self::Denied(_) => Err(quire_canonical::Error::Serialize(
                "checker key resource admission denied".into(),
            )),
        }
    }
}

pub(super) fn partner_keys(partner: &Partner) -> &[StateKey] {
    match partner {
        Partner::Initial { state_keys, .. } => state_keys,
        Partner::Step { posts, .. } => posts,
    }
}

pub(super) fn witness_identity(member: &WitnessMember) -> (&[StateKey], usize) {
    (partner_keys(&member.partner), member.automaton.0)
}

pub(super) fn property(
    systems: &[&ModelSystem<'_>],
    state: &HyperState,
    automaton: &Automaton<'_>,
) -> PropertyKey {
    let encode =
        |state: StateId| automaton.engine_key(state, IdentityLimits::default().input_bytes);
    match &state.property {
        Property::After(state) => PropertyKey::After(encode(*state)),
        Property::Dead => PropertyKey::Dead,
        Property::Undefined { .. } => PropertyKey::Undefined,
        Property::Rejected => PropertyKey::Rejected,
        Property::MatchUndefined { .. } => PropertyKey::MatchUndefined,
        Property::Witnesses(set) => {
            let offset = state.components.len();
            let members = set
                .members
                .iter()
                .map(|member| {
                    let keys: Vec<ModelKey> = member
                        .states
                        .iter()
                        .enumerate()
                        .filter_map(|(index, state)| {
                            systems.get(offset + index).map(|system| system.key(state))
                        })
                        .collect();
                    (keys, encode(member.automaton))
                })
                .collect();
            PropertyKey::Witnesses(members)
        }
    }
}

pub(super) fn of(
    systems: &[&ModelSystem<'_>],
    state: &HyperState,
    automaton: &Automaton<'_>,
) -> HyperKey {
    let property = state
        .property_key
        .clone()
        .unwrap_or_else(|| Rc::new(property(systems, state, automaton)));
    HyperKey {
        components: systems
            .iter()
            .zip(&state.components)
            .map(|(system, state)| system.key(state))
            .collect(),
        property,
    }
}

pub(super) fn automaton_error(key: &HyperKey) -> Option<AutomatonError> {
    match &*key.property {
        PropertyKey::After(Err(error)) => Some(*error),
        PropertyKey::Witnesses(members) => members
            .iter()
            .find_map(|(_, key)| key.as_ref().err().copied()),
        PropertyKey::After(Ok(_))
        | PropertyKey::Dead
        | PropertyKey::Undefined
        | PropertyKey::Rejected
        | PropertyKey::MatchUndefined => None,
    }
}

pub(super) fn state(
    components: Vec<ModelSimState>,
    property: Property,
    unknown_successors: bool,
    systems: &[&ModelSystem<'_>],
    automaton: &Automaton<'_>,
) -> HyperState {
    let mut state = HyperState {
        components,
        property,
        property_key: None,
        unknown_successors,
    };
    state.property_key = Some(Rc::new(self::property(systems, &state, automaton)));
    state
}
