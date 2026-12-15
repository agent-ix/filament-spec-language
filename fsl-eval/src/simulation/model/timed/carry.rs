// SPDX-License-Identifier: AGPL-3.0-or-later
//! A carry reads a full source tuple in the pre-state and writes a
//! destination tuple in the post-state, regardless of physical rank.

use super::super::encode;
use super::*;
use ix_trace_rs::implements;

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
        state: &ModelSimState,
        post: &ModelSimState,
        resets: &mut Vec<(usize, Rational)>,
        carries: &mut Vec<(usize, usize)>,
        (before, after): (&Layout, &Layout),
        policy: Option<&dyn KeyPolicy>,
    ) -> Result<(), ExpansionStop> {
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
            if place.is_nested_bank() {
                visit(policy, field.path().len())?;
                super::local_admission::admit(policy, std::mem::size_of_val(tuple))?;
            }
            let source = match self.source_slots(place, state, post, tuple) {
                Some(Some(slots)) if slots == tuple && before.slots(place) == Some(tuple) => {
                    continue
                }
                Some(Some(slots)) => index
                    .get(&(&place.object, place.clock, slots.as_slice()))
                    .copied(),
                Some(None) => None,
                None if place.is_nested_bank() => return Err(stop(BROKEN)),
                None => continue,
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
    /// `Some(None)` when its element is fresh, `None` when the path cannot
    /// be read.
    #[implements("FR-230-AC-78")]
    fn source_slots(
        &self,
        place: &ClockPlace,
        state: &ModelSimState,
        post: &ModelSimState,
        tuple: &[usize],
    ) -> Option<Option<Vec<usize>>> {
        let field = self.model?.clock(place.clock)?;
        let path = field.path();
        let through = path
            .iter()
            .rposition(|step| matches!(step, ClockPlaceStep::Slot(_)))
            .map_or(0, |last| last + 1);
        let Some(ClockPlaceStep::Field(first)) = path.first() else {
            return None;
        };
        let after = place.stored(post)?;
        let Some(before) = place.stored(state) else {
            return Some(None);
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
        let equal = encode::values_equal;
        let mut post_value = read(self.system, after, first)?;
        let mut pre_value = read(self.system, before, first);
        let mut slots = tuple.iter();
        let mut source = Vec::with_capacity(tuple.len());
        for step in path.get(1..through)? {
            match step {
                ClockPlaceStep::Field(name) => {
                    post_value = typing.component(post_value, name)?;
                    pre_value = pre_value.and_then(|value| typing.component(value, name));
                }
                ClockPlaceStep::Union(case) => {
                    if !is_case(post_value, case) {
                        return None;
                    }
                    pre_value = pre_value.filter(|value| is_case(value, case));
                }
                ClockPlaceStep::Slot(shape) => {
                    let slot = *slots.next()?;
                    let Some(pre) = pre_value else {
                        return Some(None);
                    };
                    match (pre, post_value) {
                        (
                            filament_exact::Value::Collection(before),
                            filament_exact::Value::Collection(after),
                        ) => {
                            let element = after.elements().get(slot)?;
                            let from = if shape.ordered() && !shape.unique() {
                                (slot < before.elements().len()).then_some(slot)
                            } else {
                                // One to one, in ascending slot order.
                                let mut used = vec![false; before.elements().len()];
                                let mut found = None;
                                for (at, held) in after.elements().iter().enumerate() {
                                    let matched = before.elements().iter().enumerate().position(
                                        |(index, candidate)| !used[index] && equal(candidate, held),
                                    );
                                    if let Some(index) = matched {
                                        used[index] = true;
                                    }
                                    if at == slot {
                                        found = matched;
                                        break;
                                    }
                                }
                                found
                            };
                            let Some(from) = from else {
                                return Some(None);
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
                                return Some(None);
                            }
                            source.push(slot);
                        }
                        _ => return None,
                    }
                }
            }
        }
        Some(Some(source))
    }
}
