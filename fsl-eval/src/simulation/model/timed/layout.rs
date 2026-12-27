// SPDX-License-Identifier: AGPL-3.0-or-later
//! A physical clock index is stable. Its nested coordinates belong to a
//! particular discrete state and are enumerated in full path order.

use super::super::{encode, key_budget::KeyScope, ModelKeyError};
use super::*;
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;

impl ClockPlace {
    #[implements("FR-230-AC-78")]
    pub(super) fn is_nested_bank(&self) -> bool {
        self.bank.is_some()
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn append_bank(
        &self,
        places: &mut Vec<Self>,
        start: usize,
        limit: std::num::NonZeroU64,
        ctx: &EvalContext<'_>,
    ) -> Result<(), TimedSubjectRefusal> {
        initial_nested::funded(ctx, |policy| {
            // Admit the whole bank before the first reservation. Even an
            // empty initial state has this many physical clock positions.
            policy.poll()?;
            let count = usize::try_from(limit.get())
                .map_err(|_| policy.fail(ModelKeyError::SizeOverflow))?;
            reserve(Some(policy), places, count)?;
            for rank in 0..count {
                policy.poll()?;
                places.push(Self {
                    bank: Some((start, rank)),
                    ..self.clone()
                });
            }
            Ok(())
        })
        .map_err(|stop| {
            if stop.allocation_requested().is_some() {
                return crate::simulation::NotSimulated::native_construction(stop).into();
            }
            if let Err(filament_exact::Stop::Cancelled { cause }) = ctx.bounds().poll() {
                return TimedSubjectRefusal::Cancelled(cause);
            }
            TimedSubjectRefusal::Construction(stop)
        })
    }
}

/// Coordinates for open nested banks only. Ordinary places always use
/// their original slots, including while the owning object is absent.
#[derive(Default)]
pub(super) struct Layout(Vec<Option<Vec<usize>>>);

impl Layout {
    /// A Clock argument denotes its original path even if a preceding row
    /// becomes empty and that argument's physical position changes.
    #[implements("FR-230-AC-78")]
    pub(super) fn destination(
        &self,
        places: &[ClockPlace],
        at: usize,
        after: &Layout,
    ) -> Option<usize> {
        let place = places.get(at)?;
        let Some((start, _)) = place.bank else {
            return Some(at);
        };
        let source = self.slots(place)?;
        places[start..]
            .iter()
            .take_while(|candidate| candidate.bank.is_some_and(|(bank, _)| bank == start))
            .position(|candidate| after.slots(candidate) == Some(source))
            .map(|offset| start + offset)
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn slots<'p>(&'p self, place: &'p ClockPlace) -> Option<&'p [usize]> {
        match place.bank {
            None => Some(&place.slots),
            Some((start, rank)) => self.0.get(start + rank)?.as_deref(),
        }
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn find(
        &self,
        places: &[ClockPlace],
        object: &ObjectReference,
        clock: ClockId,
        slots: &[u64],
    ) -> Option<usize> {
        places.iter().position(|place| {
            place.clock == clock
                && place.holds(object)
                && self.slots(place).is_some_and(|tuple| {
                    tuple.len() == slots.len()
                        && tuple
                            .iter()
                            .zip(slots)
                            .all(|(at, wanted)| u64::try_from(*at) == Ok(*wanted))
                })
        })
    }
}

impl TimedSystem<'_, '_> {
    /// Prepare this timed subject's exact clock candidates under the proof's resource owners.
    ///
    /// # Errors
    /// The native domain refusal or the original caller's resource stop.
    pub fn prepare_clock_place_references(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<super::super::ProofClockPlaces, super::super::ClockDomainRefusal> {
        self.system
            .prepare_clock_references(Some(&self.clock_selectors), bounds, storage)
    }

    /// Share the original timed subject's prepared clock references for its admitted selectors.
    /// An unprepared domain returns `None`.
    ///
    /// # Errors
    /// An existing admission refusal or the caller's original stop.
    pub fn retained_clock_place_references(
        &self,
        bounds: &filament_exact::Bounds,
    ) -> Result<
        Option<std::sync::Arc<Vec<filament_exact::ClockPlaceReference>>>,
        super::super::ClockDomainRefusal,
    > {
        self.system
            .retained_clock_reference_candidates(Some(&self.clock_selectors), bounds)
    }

    /// Original operation key and checked signature for each effective
    /// application. A declaration inherited by several types can occur again.
    #[implements("FR-244-AC-9")]
    pub fn source_signatures(
        &self,
    ) -> impl Iterator<
        Item = (
            &DeclarationKey,
            &filament_checked::model::operation::OperationDeclaration,
        ),
    > {
        self.system()
            .applications
            .values()
            .flatten()
            .map(|application| (&application.key, application.declaration))
    }

    /// Whether some clock coordinates must be resolved in a discrete state.
    #[implements("FR-230-AC-78")]
    pub fn has_nested_banks(&self) -> bool {
        self.holders.iter().any(ClockPlace::is_nested_bank)
    }

    /// Physical representative of a nested owner/template bank, if any.
    #[implements("FR-230-AC-78")]
    pub fn bank_start(&self, index: usize) -> Option<usize> {
        Some(self.places.get(index)?.bank?.0)
    }

    /// Walk one path with a cursor per level. Empty rows advance the
    /// parent's cursor without producing any tuple or consuming a rank.
    #[implements("FR-230-AC-78")]
    pub(super) fn nested_slots(
        &self,
        holder: &ClockPlace,
        state: &ModelState,
        funded: &dyn KeyPolicy,
        mut receive: impl FnMut(&[usize]) -> Result<bool, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let policy = Some(funded);
        visit(policy)?;
        let Some(stored) = holder
            .stored_in_policy(state, policy)?
            .filter(|stored| self.owner_type_matches(&holder.object, stored))
        else {
            return Ok(());
        };
        let field = self
            .model()
            .clock(holder.clock)
            .ok_or_else(|| stop(BROKEN))?;
        if let Some(shape) = self
            .system
            .selected_record_clock_shape(field, stored, policy)?
        {
            return super::super::clock_size::held_clock_slots(shape, policy, receive);
        }
        let Some((ClockPlaceStep::Field(first), path)) = field.path().split_first() else {
            return Err(stop(BROKEN));
        };
        let mut root = None;
        for declared in self
            .system
            .fields_of(&stored.type_identity)
            .ok_or_else(|| stop(BROKEN))?
        {
            visit(policy)?;
            if declared.name == *first {
                root = stored.fields.get(&declared.key);
                break;
            }
        }
        let Some(root) = root else { return Ok(()) };
        visit(policy)?;
        let end = path
            .iter()
            .rposition(|step| matches!(step, ClockPlaceStep::Slot(_) | ClockPlaceStep::Union(_)))
            .ok_or_else(|| stop(BROKEN))?;
        let mut slots = Vec::new();
        let mut stack = Vec::new();
        reserve(policy, &mut slots, end + 1)?;
        reserve(policy, &mut stack, end + 2)?;
        stack.push((&**root, 0_usize, 0_usize, 0_usize));
        let typing = self.system.typing();
        while let Some((value, depth, next, prefix)) = stack.pop() {
            visit(policy)?;
            slots.truncate(prefix);
            if depth > end {
                if (!field.presence_bit() || matches!(value, Value::Boolean(true)))
                    && !receive(&slots)?
                {
                    break;
                }
                continue;
            }
            match &path[depth] {
                ClockPlaceStep::Field(name) => {
                    if let Some(child) = component(&typing, value, name, funded)? {
                        stack.push((child, depth + 1, 0, prefix));
                    }
                }
                ClockPlaceStep::Union(case) => {
                    if is_case(value, case) {
                        stack.push((value, depth + 1, 0, prefix));
                    }
                }
                ClockPlaceStep::Slot(shape) => {
                    let (count, children) = match value {
                        Value::Collection(values) => {
                            (values.elements().len(), Some(values.elements()))
                        }
                        Value::Integer(count) if depth == end => {
                            let n = count.to_u64().ok_or_else(|| stop(BROKEN))?;
                            (usize::try_from(n).map_err(|_| stop(BROKEN))?, None)
                        }
                        _ => return Err(stop(BROKEN)),
                    };
                    let length = u64::try_from(count).map_err(|_| stop(BROKEN))?;
                    if length < (*shape).min() || (*shape).max().is_some_and(|max| length > max) {
                        return Err(stop(BROKEN));
                    }
                    if next < count {
                        stack.push((value, depth, next + 1, prefix));
                        slots.push(next);
                        stack.push((
                            children.map_or(value, |children| &children[next]),
                            depth + 1,
                            0,
                            prefix + 1,
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    #[implements("FR-230-AC-78")]
    pub(super) fn layout(
        &self,
        state: &ModelSimState,
        funded: &dyn KeyPolicy,
    ) -> Result<Layout, ExpansionFailure> {
        let policy = Some(funded);
        let mut layout = Layout::default();
        if !self.has_nested_banks() {
            return Ok(layout);
        }
        visit(policy)?;
        reserve(policy, &mut layout.0, self.places.len())?;
        layout.0.resize_with(self.places.len(), || None);
        for holder in &self.holders {
            visit(policy)?;
            let Some((start, _)) = holder.bank else {
                continue;
            };
            let mut at = start;
            self.nested_slots(holder, state.state(), funded, |tuple| {
                if self.bank_start(at) != Some(start) {
                    return Err(stop(BROKEN));
                }
                visit(policy)?;
                let mut slots = Vec::new();
                reserve(policy, &mut slots, tuple.len())?;
                slots.extend_from_slice(tuple);
                layout.0[at] = Some(slots);
                at += 1;
                Ok(true)
            })?;
        }
        Ok(layout)
    }

    /// Live positions in physical order, resolving each bank once.
    ///
    /// # Errors
    /// Caller funding, cancellation and over-limit states stop the traversal.
    #[implements("FR-230-AC-78")]
    pub fn live_mask(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<bool>, TimedStop> {
        super::initial_nested::funded(ctx, |policy| {
            if self.count_live(state, policy, true)? > self.max_clocks.get() {
                return Ok(Err(TimedStop::MaxClocks {
                    max_clocks: self.max_clocks.get(),
                }));
            }
            let layout = self.layout(state, policy)?;
            let mut mask = Vec::new();
            reserve(Some(policy), &mut mask, self.places.len())?;
            for place in &self.places {
                visit(Some(policy))?;
                mask.push(if place.is_nested_bank() {
                    layout.slots(place).is_some()
                } else {
                    self.live_in_policy(place, state.state(), policy)?
                });
            }
            Ok(Ok(mask))
        })?
    }

    /// Physical order with no wire row for an inactive nested rank.
    ///
    /// # Errors
    /// Returns the caller's original key admission or cancellation refusal,
    /// or an unsupported shape for an invalid discrete state.
    #[implements("FR-230-AC-78")]
    pub fn resolved_clock_place_identities_with_budget(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Option<Vec<u8>>>, ModelKeyError> {
        let mut names = Vec::new();
        let layout = {
            let scope = KeyScope::new(identity, ctx);
            scope.finish_key(visit(Some(&scope)))?;
            if scope.finish_key(self.count_live(state, &scope, true))? > self.max_clocks.get() {
                return Err(ModelKeyError::Unsupported("excess live clocks"));
            }
            scope.finish_key(reserve(Some(&scope), &mut names, self.places.len()))?;
            scope.finish_key(self.layout(state, &scope))?
        };
        for place in &self.places {
            let Some(slots) = layout.slots(place) else {
                ctx.bounds().poll()?;
                names.push(None);
                continue;
            };
            let field = self
                .model()
                .clock(place.clock)
                .ok_or(ModelKeyError::Unsupported("clock field"))?;
            names.push(Some(encode::bounded::clock_place_bytes(
                &place.object,
                field.field(),
                field.path(),
                slots,
                identity,
                ctx,
            )?));
        }
        Ok(names)
    }
}
