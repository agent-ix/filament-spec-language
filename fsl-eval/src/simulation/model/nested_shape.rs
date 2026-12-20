// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pure sequence rows are discrete counts. No clock value is snapshot data.
use super::{ClockCount, DeclarationKey, ModelCheckInput, StateField, StateModel};
use filament_checked::model::timed::{ClockCollectionShape, ClockPlaceStep};
use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, Integer, IntegerInterval, ValueType,
};
use ix_trace_rs::implements;
use std::{collections::BTreeMap, sync::Arc};

pub(super) struct Rows {
    pub owner: DeclarationKey,
    pub field: DeclarationKey,
    pub inner: ClockCollectionShape,
}

/// Finish the clock count declarations before appending any synthetic
/// fields, so flat and nested holders see the same original declarations.
#[implements("FR-230-AC-78")]
pub(super) fn register(
    input: &ModelCheckInput<'_>,
    model: &StateModel,
    fields: &mut BTreeMap<DeclarationKey, Arc<Vec<StateField>>>,
    counts: &mut Vec<ClockCount>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Vec<Rows>, filament_exact::Stop> {
    use ClockPlaceStep::{Field, Slot};
    let mut rows = Vec::new();
    for clock in input.timed_models.iter().flat_map(|model| model.clocks()) {
        let [Field(name), Slot(outer), Slot(inner)] = clock.path() else {
            continue;
        };
        if clock.presence_bit()
            || [outer, inner]
                .iter()
                .any(|s| !s.ordered() || s.unique() || s.is_map())
        {
            continue;
        }
        let extent = (*outer)
            .max()
            .and_then(|max| CardinalityBound::new((*outer).min(), max).ok());
        let length = match (*inner).max() {
            Some(max) if (*inner).min() <= max => ValueType::Int(IntegerInterval::construct(
                Integer::from((*inner).min()),
                Integer::from(max),
                bounds,
                storage,
            )?),
            _ => ValueType::Integer,
        };
        let value_type = ValueType::collection(
            CollectionType::new(CollectionKind::Sequence, length, extent),
            bounds,
            storage,
        )?;
        for (owner, declared) in fields.iter() {
            let conforms = model
                .type_identity(owner)
                .map(|identity| {
                    input
                        .types
                        .conforms(&identity, clock.owner(), bounds, storage)
                })
                .transpose()?
                .unwrap_or(false);
            if !conforms
                || declared.iter().any(|f| f.key == *clock.field())
                || counts
                    .iter()
                    .any(|(key, f, _, _)| key == owner && f.key == *clock.field())
            {
                continue;
            }
            counts.push((
                owner.clone(),
                StateField {
                    key: clock.field().clone(),
                    name: name.clone(),
                    value_type: filament_exact::StorageBox::admitted(
                        value_type.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                    optional: false,
                },
                (*outer).min(),
                (*outer).max(),
            ));
            rows.push(Rows {
                owner: owner.clone(),
                field: clock.field().clone(),
                inner: *inner,
            });
        }
    }
    for (type_key, field, _, _) in counts {
        if let Some(declared) = fields.get_mut(type_key) {
            Arc::make_mut(declared).push(field.clone());
        }
    }
    Ok(rows)
}
