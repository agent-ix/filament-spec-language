// SPDX-License-Identifier: AGPL-3.0-or-later
//! A carry reads a full source tuple in the pre-state and writes a
//! destination tuple in the post-state, regardless of physical rank.

use super::super::encode;
use super::*;
use ix_trace_rs::implements;

enum Origin {
    Unreadable,
    Fresh,
    From(Vec<usize>),
}

impl TimedSystem<'_, '_> {
    /// The carries of the collections the step to `post` wrote whole on
    /// `receiver` (FR-230 "Collection-valued writes", FSpec FR-181-AC-25):
    /// each clock of a slot carried from slot `j` of `g` takes the value of
    /// the clock at the same path below slot `j` of `g`, and each clock of a
    /// fresh slot its literal's constant, pushed onto `resets`.
    #[implements("FR-230-AC-78")]
    pub(super) fn written(
        &self,
        receiver: &ObjectReference,
        post: &ModelSimState,
        resets: &mut Vec<(usize, Rational)>,
        (before, after): (&Layout, &Layout),
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Vec<(usize, usize)>, ExpansionStop> {
        let mut carries = Vec::new();
        let Some(effect) = post.reached_by() else {
            return Ok(carries);
        };
        for written in &effect.written {
            for (slot, provenance) in written.provenance.iter().enumerate() {
                match provenance {
                    Provenance::Fresh(clocks) => {
                        // A fresh outer element can contain a complete row of
                        // clocks, including at ranks occupied in the pre-state.
                        if self.has_nested_banks() {
                            for (to, place) in self.places.iter().enumerate() {
                                visit(policy, 1)?;
                                if place.is_nested_bank()
                                    && place.holds(receiver)
                                    && after.slots(place).and_then(|tuple| tuple.first())
                                        == Some(&slot)
                                    && self
                                        .carried_clock(place.clock, &written.field, &written.field)
                                        .is_some()
                                {
                                    let value = clocks
                                        .iter()
                                        .find(|(clock, _)| *clock == place.clock)
                                        .map_or_else(zero, |(_, value)| value.clone());
                                    reserve(policy, resets, 1)?;
                                    resets.push((to, value));
                                }
                            }
                        }
                        for (clock, value) in clocks {
                            if let Some(place) = u64::try_from(slot)
                                .ok()
                                .and_then(|slot| self.place_at(receiver, *clock, &[slot]))
                            {
                                resets.push((place, value.clone()));
                            }
                        }
                    }
                    Provenance::Carried { field, slot: from } => {
                        for (to, place) in self.places.iter().enumerate() {
                            let Some(tuple) = after.slots(place) else {
                                continue;
                            };
                            if !place.holds(receiver) || tuple.first() != Some(&slot) {
                                continue;
                            }
                            let Some(source) =
                                self.carried_clock(place.clock, &written.field, field)
                            else {
                                continue;
                            };
                            let mut slots = Vec::new();
                            reserve(policy, &mut slots, tuple.len())?;
                            for held in std::iter::once(from).chain(&tuple[1..]) {
                                slots.push(u64::try_from(*held).map_err(|_| stop(BROKEN))?);
                            }
                            if let Some(source) =
                                before.find(&self.places, receiver, source, &slots)
                            {
                                reserve(policy, &mut carries, 1)?;
                                carries.push((to, source));
                            } else if place.is_nested_bank() {
                                reserve(policy, resets, 1)?;
                                resets.push((to, zero()));
                            }
                        }
                    }
                }
            }
        }
        Ok(carries)
    }

    /// The clocks of every collection the step to `post` changes and does
    /// not write whole, on every object (FR-120 "collection domains",
    /// FR-120-AC-26): each clock place live at `post` keeps the clock of
    /// the element it is in, read collection by collection along its path.
    /// A sequence slot keeps its position; a set or bag element is matched
    /// to a pre-state element with equal data, one to one in ascending slot
    /// order. A place whose element moved is a carry from the place its
    /// element held; one in an element with no match is fresh, at 0. The
    /// receiver's collections a postcondition writes whole are
    /// [`Self::written`]'s.
    #[implements("FR-230-AC-78")]
    pub(super) fn matched(
        &self,
        receiver: &ObjectReference,
        states: TimedTransitionStates<'_, '_>,
        resets: &mut Vec<(usize, Rational)>,
        carries: &mut Vec<(usize, usize)>,
        (before, after): (&Layout, &Layout),
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<(), ExpansionStop> {
        let TimedTransitionStates { state, post } = states;
        if policy.is_none() && self.has_nested_banks() {
            let cancel = self
                .system
                .plan_cancel_handle()
                .or_else(|| self.system.probability_cancel.clone())
                .unwrap_or_default();
            return initial_nested::funded(
                &mut self.system.evaluation_meter(),
                &cancel,
                |policy| {
                    self.matched(
                        receiver,
                        TimedTransitionStates { state, post },
                        resets,
                        carries,
                        (before, after),
                        Some(policy),
                    )
                },
            );
        }
        let written: Vec<&str> = post
            .reached_by()
            .map(|effect| {
                effect
                    .written
                    .iter()
                    .map(|written| written.field.as_str())
                    .collect()
            })
            .unwrap_or_default();
        let mut index = std::collections::BTreeMap::new();
        for (at, place) in self.places.iter().enumerate() {
            if place.is_nested_bank() {
                visit(policy, 1)?;
            }
            if let Some(tuple) = before.slots(place) {
                if tuple.is_empty() {
                    continue;
                }
                if place.is_nested_bank() {
                    map_entry::<(&ObjectReference, ClockId, &[usize]), usize>(policy, index.len())?;
                }
                index.insert((&place.object, place.clock, tuple), at);
            }
        }
        for (to, place) in self.places.iter().enumerate() {
            if place.is_nested_bank() {
                visit(policy, 1)?;
            }
            let Some(tuple) = after.slots(place) else {
                continue;
            };
            if tuple.is_empty() || (!place.is_nested_bank() && !self.live(place, post)) {
                continue;
            }
            let Some(field) = self.model.and_then(|model| model.clock(place.clock)) else {
                continue;
            };
            if place.holds(receiver)
                && matches!(field.path().first(), Some(ClockPlaceStep::Field(head)) if written.contains(&head.as_str()))
            {
                continue;
            }
            let source = match self.source_slots(place, state, post, tuple, policy)? {
                Origin::From(slots) if slots == tuple && before.slots(place) == Some(tuple) => {
                    continue
                }
                Origin::From(slots) => index
                    .get(&(&place.object, place.clock, slots.as_slice()))
                    .copied(),
                Origin::Fresh => None,
                Origin::Unreadable if place.is_nested_bank() => return Err(stop(BROKEN)),
                Origin::Unreadable => continue,
            };
            match source {
                Some(from) => {
                    reserve(policy, carries, 1)?;
                    carries.push((to, from));
                }
                // A clock that was live and is fresh now; one that was not
                // live is zeroed with every newly live clock.
                None if place.is_nested_bank() || self.live(place, state) => {
                    reserve(policy, resets, 1)?;
                    resets.push((to, zero()));
                }
                None => {}
            }
        }
        Ok(())
    }

    /// The slots of the pre-state element whose clock `place` keeps at
    /// `post`, read collection by collection along the clock's path:
    /// a missing match is distinct from a refused comparison.
    #[implements("FR-230-AC-78")]
    fn source_slots(
        &self,
        place: &ClockPlace,
        state: &ModelSimState,
        post: &ModelSimState,
        tuple: &[usize],
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Origin, ExpansionStop> {
        let Some(field) = self.model.and_then(|model| model.clock(place.clock)) else {
            return Ok(Origin::Unreadable);
        };
        let path = field.path();
        visit(policy, path.len())?;
        let through = path
            .iter()
            .rposition(|step| matches!(step, ClockPlaceStep::Slot(_)))
            .map_or(0, |last| last + 1);
        let Some(ClockPlaceStep::Field(first)) = path.first() else {
            return Ok(Origin::Unreadable);
        };
        let Some(after) = place.stored(post) else {
            return Ok(Origin::Unreadable);
        };
        let Some(before) = place.stored(state) else {
            return Ok(Origin::Fresh);
        };
        fn read<'v>(
            system: &ModelSystem<'_>,
            stored: &'v fsl_semantics::model::state::StateObject,
            first: &str,
        ) -> Option<&'v filament_exact::Value> {
            system
                .fields_of(&stored.type_identity)?
                .iter()
                .find(|declared| declared.name == first)
                .and_then(|declared| stored.fields.get(&declared.key))
        }
        let typing = self.system.typing();
        let Some(mut post_value) = read(self.system, after, first) else {
            return Ok(Origin::Unreadable);
        };
        let mut pre_value = read(self.system, before, first);
        let mut slots = tuple.iter();
        let mut source = Vec::new();
        reserve(policy, &mut source, tuple.len())?;
        let Some(steps) = path.get(1..through) else {
            return Ok(Origin::Unreadable);
        };
        for step in steps {
            match step {
                ClockPlaceStep::Field(name) => {
                    if let Some(component) = typing.component(post_value, name) {
                        post_value = component;
                        pre_value = pre_value.and_then(|value| typing.component(value, name));
                    } else {
                        // The stripped selected clock member is held beside
                        // each record. Its shape follows the outer element
                        // already matched by the ordinary carry walk.
                        let (Some(&to), Some(&from), Some(shape)) = (
                            tuple.first(),
                            source.first(),
                            self.system
                                .selected_record_clock_shape(field, after, policy)?,
                        ) else {
                            return Ok(Origin::Unreadable);
                        };
                        let Some(row) = super::super::clock_size::record_clock_shape_at(shape, to)
                        else {
                            return Ok(Origin::Unreadable);
                        };
                        post_value = row;
                        pre_value = self
                            .system
                            .selected_record_clock_shape(field, before, policy)?
                            .and_then(|shape| {
                                super::super::clock_size::record_clock_shape_at(shape, from)
                            });
                    }
                }
                ClockPlaceStep::Union(case) => {
                    if !is_case(post_value, case) {
                        return Ok(Origin::Unreadable);
                    }
                    pre_value = pre_value.filter(|value| is_case(value, case));
                }
                ClockPlaceStep::Slot(shape) => {
                    let Some(&slot) = slots.next() else {
                        return Ok(Origin::Unreadable);
                    };
                    let Some(pre) = pre_value else {
                        return Ok(Origin::Fresh);
                    };
                    match (pre, post_value) {
                        (
                            filament_exact::Value::Collection(before),
                            filament_exact::Value::Collection(after),
                        ) => {
                            let Some(element) = after.elements().get(slot) else {
                                return Ok(Origin::Unreadable);
                            };
                            let from = if shape.ordered() && !shape.unique() {
                                (slot < before.elements().len()).then_some(slot)
                            } else {
                                self.match_row(before.elements(), after.elements(), slot, policy)?
                            };
                            let Some(from) = from else {
                                return Ok(Origin::Fresh);
                            };
                            source.push(from);
                            post_value = element;
                            pre_value = before.elements().get(from);
                        }
                        // A collection of bare clocks: by position.
                        (
                            filament_exact::Value::Integer(before),
                            filament_exact::Value::Integer(_),
                        ) => {
                            if Integer::from(slot as u64) >= *before {
                                return Ok(Origin::Fresh);
                            }
                            source.push(slot);
                        }
                        _ => return Ok(Origin::Unreadable),
                    }
                }
            }
        }
        Ok(Origin::From(source))
    }

    /// One to one in ascending slot order. Even an already used row costs
    /// one probe. Both sides of an unused pair have the same element type.
    #[implements("FR-230-AC-78")]
    fn match_row(
        &self,
        before: &[Value],
        after: &[Value],
        slot: usize,
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<Option<usize>, ExpansionStop> {
        let mut used = Vec::new();
        visit(policy, before.len())?;
        reserve(policy, &mut used, before.len())?;
        used.resize(before.len(), false);
        for (at, held) in after.iter().enumerate() {
            visit(policy, 1)?;
            let mut found = None;
            let mut held_key = None;
            for (index, candidate) in before.iter().enumerate() {
                visit(policy, 1)?;
                if used[index] {
                    continue;
                }
                let equal = if let Some(policy) = policy {
                    let key = match &held_key {
                        Some(key) => key,
                        None => held_key.insert(policy.row_key(self.system, held)?),
                    };
                    let other = policy.row_key(self.system, candidate)?;
                    policy.compare(key, &other)?.is_eq()
                } else {
                    encode::values_equal(candidate, held)
                };
                if equal {
                    used[index] = true;
                    found = Some(index);
                    break;
                }
            }
            if at == slot {
                return Ok(found);
            }
        }
        Ok(None)
    }
}
