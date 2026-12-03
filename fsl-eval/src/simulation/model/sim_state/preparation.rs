// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual initial-state copies and native COW, before the original operations.

use super::super::domain::values::Values;
use super::super::{ModelKeyError, ModelKeyExpansionError};
use super::{ModelSimState, ModelStateProvenance};
use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Value};
use fsl_semantics::model::state::{
    visit_state_objects_storage, ModelState, StateMutationAdmission, StateObject, StateObjects,
    StateStorageSink,
};
use ix_trace_rs::implements;
use std::sync::Arc;

/// Select which ORIGINAL owned data the next native Clone actually copies.
/// Shared children are handles here; their payload registration is separate.
enum CopyPart {
    Top,
    Population,
    Object,
}
struct Copies<'borrow, 'owner> {
    values: &'borrow mut Values<'owner>,
    part: CopyPart,
}
impl Copies<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), ModelKeyExpansionError> {
        let result = self.values.work(units);
        self.values.required(result)
    }
    #[implements("FR-226-AC-13")]
    fn bytes(&mut self, bytes: usize) -> Result<(), ModelKeyExpansionError> {
        let result = self.values.storage(bytes);
        self.values.required(result)
    }
    #[implements("FR-226-AC-13")]
    fn handle(&mut self) -> Result<(), ModelKeyExpansionError> {
        self.work(1)?;
        self.bytes(8)
    }
}
impl StateStorageSink for Copies<'_, '_> {
    type Error = ModelKeyExpansionError;
    #[implements("FR-226-AC-13")]
    fn enter_population(&mut self, _: &Arc<StateObjects>) -> Result<bool, Self::Error> {
        match self.part {
            CopyPart::Top => {
                self.handle()?;
                Ok(false)
            }
            CopyPart::Population => Ok(true),
            CopyPart::Object => Err(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                super::super::BROKEN,
            ))),
        }
    }
    #[implements("FR-226-AC-13")]
    fn enter_object_key(&mut self, _: &Arc<str>) -> Result<bool, Self::Error> {
        self.handle()?;
        Ok(false)
    }
    #[implements("FR-226-AC-13")]
    fn enter_object(&mut self, _: &Arc<StateObject>) -> Result<bool, Self::Error> {
        self.handle()?;
        Ok(false)
    }
    #[implements("FR-226-AC-13")]
    fn value(&mut self, value: &Value) -> Result<(), Self::Error> {
        self.values
            .budget
            .retain_value_input(value)
            .map_err(|_| ModelKeyError::Denied.into())
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self, reference: &ObjectReference) -> Result<(), Self::Error> {
        self.values
            .budget
            .retain_reference_input(reference)
            .map_err(|_| ModelKeyError::Denied.into())
    }
    #[implements("FR-226-AC-13")]
    fn entries(&mut self, len: usize, entry_bytes: usize) -> Result<(), Self::Error> {
        self.bytes(
            len.checked_mul(entry_bytes)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )
    }
    #[implements("FR-226-AC-13")]
    fn owned_text(&mut self, text: &String) -> Result<(), Self::Error> {
        let result = self.values.text_room(text);
        self.values.required(result)
    }
    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.work(1)
    }
}

pub(super) struct Mutation<'borrow, 'owner>(pub(super) &'borrow mut Values<'owner>);
impl Mutation<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn object_lookup(
        &mut self,
        objects: &StateObjects,
        key: &str,
        lookups: usize,
    ) -> Result<(), ModelKeyExpansionError> {
        let mut copies = Copies {
            values: self.0,
            part: CopyPart::Population,
        };
        copies.visit()?;
        let mut keys = objects.keys();
        loop {
            copies.visit()?;
            let Some(previous) = keys.next() else {
                break;
            };
            let bytes = key
                .len()
                .checked_add(previous.len())
                .and_then(|n| n.checked_add(1))
                .and_then(|n| n.checked_mul(lookups))
                .ok_or(ModelKeyError::SizeOverflow)?;
            copies.work(u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?)?;
        }
        Ok(())
    }
}
impl StateMutationAdmission for Mutation<'_, '_> {
    type Error = ModelKeyExpansionError;
    #[implements("FR-226-AC-13")]
    fn before_population_lookup(
        &mut self,
        state: &ModelState,
        population: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        let mut copies = Copies {
            values: self.0,
            part: CopyPart::Top,
        };
        copies.visit()?;
        let mut keys = state.populations.keys();
        loop {
            copies.visit()?;
            let Some(key) = keys.next() else {
                break;
            };
            // One original BTree lookup compares each visited native key at
            // most once. Fund both actual byte strings before that lookup.
            let bytes = population
                .package
                .len()
                .checked_add(population.node.len())
                .and_then(|n| n.checked_add(key.package.len()))
                .and_then(|n| n.checked_add(key.node.len()))
                .and_then(|n| n.checked_add(2))
                .ok_or(ModelKeyError::SizeOverflow)?;
            copies.work(u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn before_object_lookup(
        &mut self,
        objects: &StateObjects,
        key: &str,
    ) -> Result<(), Self::Error> {
        self.object_lookup(objects, key, 2)
    }

    #[implements("FR-226-AC-13")]
    fn before_population(&mut self, objects: &Arc<StateObjects>) -> Result<(), Self::Error> {
        let mut copies = Copies {
            values: self.0,
            part: CopyPart::Population,
        };
        copies.work(1)?;
        // Registered originals have a stable ledger strong pin. New parents
        // remain private to this serial builder until its final adoption;
        // an external weak upgrade cannot race this native COW decision.
        if Arc::strong_count(objects) > 1 {
            copies.bytes(256)?;
            copies.bytes(8)?;
            visit_state_objects_storage(objects, &mut copies)?;
        } else if Arc::weak_count(objects) != 0 {
            // Native weak-only detachment moves the original map; it does
            // not clone its keys, entries, children or retained payload.
            copies.bytes(256)?;
            copies.bytes(8)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn before_object(&mut self, object: &Arc<StateObject>) -> Result<(), Self::Error> {
        let mut copies = Copies {
            values: self.0,
            part: CopyPart::Object,
        };
        copies.work(1)?;
        if Arc::strong_count(object) > 1 {
            copies.bytes(256)?;
            copies.bytes(8)?;
            object.visit_retained_storage(&mut copies)?;
        } else if Arc::weak_count(object) != 0 {
            copies.bytes(256)?;
            copies.bytes(8)?;
        }
        Ok(())
    }
}

impl ModelSimState {
    /// Prepare the exact native initial-state Clone; no arbitrary reached
    /// state's StepEffect is discarded or treated as an initial producer.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn clone_initial_with_values(
        &self,
        values: &mut Values<'_>,
    ) -> Result<Self, ModelKeyExpansionError> {
        match &self.provenance {
            ModelStateProvenance::Anchored {
                effect: Some(_), ..
            }
            | ModelStateProvenance::RestoredFromKey { effect: Some(_) } => {
                return Err(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                    super::super::BROKEN,
                )));
            }
            ModelStateProvenance::Anchored { effect: None, .. }
            | ModelStateProvenance::RestoredFromKey { effect: None } => {}
        }
        if self.origin_indices.is_none() && self.origin_writes.is_some() {
            return Err(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                super::super::BROKEN,
            )));
        }
        let mut copies = Copies {
            values,
            part: CopyPart::Top,
        };
        self.state.visit_retained_storage(&mut copies)?;
        let state = self.state.clone();
        if let ModelStateProvenance::Anchored { anchor, .. } = &self.provenance {
            copies.work(1)?;
            copies.owned_text(&anchor.name)?;
        }
        let provenance = self.provenance.clone();
        // Registration lends the actual payload/pins only. The original
        // owner clone below supplies its own Work and outgoing reference8.
        let origin_indices = match &self.origin_indices {
            Some(indices) => {
                copies
                    .values
                    .budget
                    .retain_state_origin_inputs(indices, self.origin_writes.as_ref())?;
                Some(
                    indices
                        .try_clone_with_budget(copies.values.budget)
                        .map_err(|_| ModelKeyError::Denied)?,
                )
            }
            None => None,
        };
        let origin_writes = match &self.origin_writes {
            Some(writes) => {
                copies.handle()?;
                Some(Arc::clone(writes))
            }
            None => None,
        };
        // SAME native field order as Clone; the struct is the moved result,
        // never an invented newly allocated Value/Arc/header charge.
        copies.handle()?;
        Ok(Self {
            state,
            provenance,
            origin_indices,
            origin_writes,
            canonical_key: Arc::clone(&self.canonical_key),
        })
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn reset_key_memo_with_values(
        &mut self,
        values: &mut Values<'_>,
    ) -> Result<(), ModelKeyExpansionError> {
        let mut copies = Copies {
            values,
            part: CopyPart::Top,
        };
        copies.work(1)?;
        copies.bytes(256)?;
        copies.bytes(8)?;
        // SAME original reset, after the actual new memo admission.
        self.reset_key_memo();
        Ok(())
    }
}

pub(super) trait Choice {
    type Error;
    fn reset(&mut self, state: &mut ModelSimState) -> Result<(), Self::Error>;
    fn object_mut<'a>(
        &mut self,
        state: &'a mut ModelState,
        population: &DeclarationKey,
        object: &str,
    ) -> Result<Option<&'a mut StateObject>, Self::Error>;
    fn prepare_write(
        &mut self,
        row: &StateObject,
        field: &DeclarationKey,
        present: bool,
    ) -> Result<(), Self::Error>;
    fn shadow(
        &mut self,
        state: &mut ModelSimState,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(), Self::Error>;
}
pub(super) struct PlainChoice;
impl Choice for PlainChoice {
    type Error = std::convert::Infallible;
    fn reset(&mut self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        state.reset_key_memo();
        Ok(())
    }
    fn object_mut<'a>(
        &mut self,
        state: &'a mut ModelState,
        population: &DeclarationKey,
        object: &str,
    ) -> Result<Option<&'a mut StateObject>, Self::Error> {
        Ok(state.object_mut(population, object))
    }
    fn prepare_write(
        &mut self,
        _: &StateObject,
        _: &DeclarationKey,
        _: bool,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
    fn shadow(
        &mut self,
        state: &mut ModelSimState,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        state.shadow_field(population, object, field);
        Ok(())
    }
}

struct FundedChoice<'borrow, 'model, 'constructor> {
    system: &'borrow super::super::ModelSystem<'model>,
    construct: &'borrow super::super::walk::DiagnosticValueConstructor<'constructor>,
}
impl StateMutationAdmission for FundedChoice<'_, '_, '_> {
    type Error = crate::simulation::expansion::ExpansionStop;
    #[implements("FR-226-AC-13")]
    fn before_population_lookup(
        &mut self,
        state: &ModelState,
        population: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        super::super::walk::prepare_native_values(self.system, self.construct, &mut |values| {
            Mutation(values).before_population_lookup(state, population)
        })
    }
    #[implements("FR-226-AC-13")]
    fn before_object_lookup(
        &mut self,
        objects: &StateObjects,
        key: &str,
    ) -> Result<(), Self::Error> {
        super::super::walk::prepare_native_values(self.system, self.construct, &mut |values| {
            Mutation(values).before_object_lookup(objects, key)
        })
    }
    #[implements("FR-226-AC-13")]
    fn before_population(&mut self, objects: &Arc<StateObjects>) -> Result<(), Self::Error> {
        super::super::walk::prepare_native_values(self.system, self.construct, &mut |values| {
            Mutation(values).before_population(objects)
        })
    }
    #[implements("FR-226-AC-13")]
    fn before_object(&mut self, object: &Arc<StateObject>) -> Result<(), Self::Error> {
        super::super::walk::prepare_native_values(self.system, self.construct, &mut |values| {
            Mutation(values).before_object(object)
        })
    }
}
impl Choice for FundedChoice<'_, '_, '_> {
    type Error = crate::simulation::expansion::ExpansionStop;
    #[implements("FR-226-AC-13")]
    fn reset(&mut self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        super::super::walk::prepare_native_values(self.system, self.construct, &mut |values| {
            state.reset_key_memo_with_values(values)
        })
    }
    #[implements("FR-226-AC-13")]
    fn object_mut<'a>(
        &mut self,
        state: &'a mut ModelState,
        population: &DeclarationKey,
        object: &str,
    ) -> Result<Option<&'a mut StateObject>, Self::Error> {
        state.object_mut_with_admission(population, object, self)
    }
    #[implements("FR-226-AC-13")]
    fn prepare_write(
        &mut self,
        row: &StateObject,
        field: &DeclarationKey,
        present: bool,
    ) -> Result<(), Self::Error> {
        super::super::walk::prepare_native_values(self.system, self.construct, &mut |values| {
            let mut copies = Copies {
                values,
                part: CopyPart::Object,
            };
            copies.visit()?;
            let mut keys = row.fields.keys();
            loop {
                copies.visit()?;
                let Some(previous) = keys.next() else {
                    break;
                };
                let bytes = field
                    .package
                    .len()
                    .checked_add(field.node.len())
                    .and_then(|n| n.checked_add(previous.package.len()))
                    .and_then(|n| n.checked_add(previous.node.len()))
                    .and_then(|n| n.checked_add(2))
                    .and_then(|n| n.checked_mul(if present { 2 } else { 1 }))
                    .ok_or(ModelKeyError::SizeOverflow)?;
                copies.work(u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?)?;
            }
            if present {
                let new = !row.fields.contains_key(field);
                if new {
                    copies.bytes(256)?;
                }
                copies.declaration(field)?;
            }
            Ok(())
        })
    }
    #[implements("FR-226-AC-13")]
    fn shadow(
        &mut self,
        state: &mut ModelSimState,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        if state.origin_indices.is_none() {
            return Ok(());
        }
        let writes = super::super::walk::prepare_native_values(
            self.system,
            self.construct,
            &mut |values| {
                values.budget.construct_state_origin_writes(
                    state.origin_writes.as_ref(),
                    &mut |budget| {
                        construct_writes(
                            state.origin_writes.as_ref(),
                            population,
                            object,
                            field,
                            budget,
                        )
                    },
                )
            },
        )?;
        state.origin_writes = Some(writes);
        Ok(())
    }
}

impl ModelSimState {
    /// SAME detach-before-chooser recipe. Metadata loans end before nth, so
    /// the native chooser never recursively borrows its own construction owner.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn choose_field_with_constructor(
        &mut self,
        system: &super::super::ModelSystem<'_>,
        construct: &super::super::walk::DiagnosticValueConstructor<'_>,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
        choose: impl FnOnce() -> Result<
            Option<Option<Value>>,
            crate::simulation::expansion::ExpansionStop,
        >,
    ) -> Result<Option<()>, crate::simulation::expansion::ExpansionStop> {
        self.choose_field_using(
            population,
            object,
            field,
            &mut FundedChoice { system, construct },
            choose,
        )
    }
}

trait MaskAdmission {
    type Error;
    fn new_root(&mut self) -> Result<(), Self::Error>;
    fn cow(
        &mut self,
        writes: &Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
    ) -> Result<(), Self::Error>;
    fn row(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(DeclarationKey, String, DeclarationKey), Self::Error>;
    fn insert(
        &mut self,
        writes: &fsl_semantics::model::object_environment::ReferenceOriginWrites,
        row: &(DeclarationKey, String, DeclarationKey),
    ) -> Result<(), Self::Error>;
}
struct PlainMask;
impl MaskAdmission for PlainMask {
    type Error = std::convert::Infallible;
    fn new_root(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn cow(
        &mut self,
        _: &Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
    fn row(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(DeclarationKey, String, DeclarationKey), Self::Error> {
        Ok((population.clone(), object.to_owned(), field.clone()))
    }
    fn insert(
        &mut self,
        _: &fsl_semantics::model::object_environment::ReferenceOriginWrites,
        _: &(DeclarationKey, String, DeclarationKey),
    ) -> Result<(), Self::Error> {
        Ok(())
    }
}
#[implements("FR-226-AC-13")]
fn shadow_using<A: MaskAdmission>(
    writes: &mut Option<Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
    population: &DeclarationKey,
    object: &str,
    field: &DeclarationKey,
    admission: &mut A,
) -> Result<(), A::Error> {
    if writes.is_none() {
        admission.new_root()?;
        *writes = Some(Arc::new(
            fsl_semantics::model::object_environment::ReferenceOriginWrites::new(),
        ));
    }
    if let Some(writes) = writes {
        admission.cow(writes)?;
        let writes = Arc::make_mut(writes);
        let row = admission.row(population, object, field)?;
        admission.insert(writes, &row)?;
        writes.insert(row);
    }
    Ok(())
}
#[implements("FR-226-AC-9")]
pub(super) fn shadow_plain(
    writes: &mut Option<Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
    population: &DeclarationKey,
    object: &str,
    field: &DeclarationKey,
) {
    match shadow_using(writes, population, object, field, &mut PlainMask) {
        Ok(()) => {}
        Err(never) => match never {},
    }
}
struct FundedMask<'a>(&'a mut dyn fsl_foundation::budget::DiagnosticPreparationBudget);
impl FundedMask<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, work: u64) -> Result<(), ModelKeyExpansionError> {
        self.0.work(work).map_err(|_| ModelKeyError::Denied.into())
    }
    #[implements("FR-226-AC-13")]
    fn bytes(&mut self, bytes: usize) -> Result<(), ModelKeyExpansionError> {
        self.0
            .reserve(bytes)
            .map_err(|_| ModelKeyError::Denied.into())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<(), ModelKeyExpansionError> {
        self.work(u64::try_from(text.len()).map_err(|_| ModelKeyError::SizeOverflow)?)?;
        self.bytes(text.len())
    }
    #[implements("FR-226-AC-13")]
    fn declaration(&mut self, key: &DeclarationKey) -> Result<(), ModelKeyExpansionError> {
        self.text(&key.package)?;
        self.text(&key.node)
    }
}
impl MaskAdmission for FundedMask<'_> {
    type Error = ModelKeyExpansionError;
    #[implements("FR-226-AC-13")]
    fn new_root(&mut self) -> Result<(), Self::Error> {
        self.work(1)?;
        self.bytes(256)?;
        self.bytes(8)
    }
    #[implements("FR-226-AC-13")]
    fn cow(
        &mut self,
        writes: &Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
    ) -> Result<(), Self::Error> {
        self.work(1)?;
        if Arc::strong_count(writes) > 1 {
            self.bytes(256)?;
            self.bytes(8)?;
            self.bytes(
                writes
                    .len()
                    .checked_mul(256)
                    .ok_or(ModelKeyError::SizeOverflow)?,
            )?;
            self.work(1)?;
            let mut rows = writes.iter();
            loop {
                self.work(1)?;
                let Some((population, owner, field)) = rows.next() else {
                    break;
                };
                self.declaration(population)?;
                self.text(owner)?;
                self.declaration(field)?;
            }
        } else if Arc::weak_count(writes) != 0 {
            self.bytes(256)?;
            self.bytes(8)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn row(
        &mut self,
        population: &DeclarationKey,
        object: &str,
        field: &DeclarationKey,
    ) -> Result<(DeclarationKey, String, DeclarationKey), Self::Error> {
        self.declaration(population)?;
        self.text(object)?;
        self.declaration(field)?;
        Ok((population.clone(), object.to_owned(), field.clone()))
    }
    #[implements("FR-226-AC-13")]
    fn insert(
        &mut self,
        writes: &fsl_semantics::model::object_environment::ReferenceOriginWrites,
        row: &(DeclarationKey, String, DeclarationKey),
    ) -> Result<(), Self::Error> {
        let (population, object, field) = row;
        let query = population
            .package
            .len()
            .checked_add(population.node.len())
            .and_then(|n| n.checked_add(object.len()))
            .and_then(|n| n.checked_add(field.package.len()))
            .and_then(|n| n.checked_add(field.node.len()))
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.work(1)?;
        let mut rows = writes.iter();
        loop {
            self.work(1)?;
            let Some((population, owner, field)) = rows.next() else {
                break;
            };
            let bytes = query
                .checked_add(population.package.len())
                .and_then(|n| n.checked_add(population.node.len()))
                .and_then(|n| n.checked_add(owner.len()))
                .and_then(|n| n.checked_add(field.package.len()))
                .and_then(|n| n.checked_add(field.node.len()))
                .and_then(|n| n.checked_add(5))
                .and_then(|n| n.checked_mul(2))
                .ok_or(ModelKeyError::SizeOverflow)?;
            self.work(u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?)?;
        }
        let exists = writes.contains(row);
        if !exists {
            self.bytes(256)?;
        }
        Ok(())
    }
}
#[implements("FR-226-AC-13")]
fn construct_writes(
    original: Option<&Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
    population: &DeclarationKey,
    object: &str,
    field: &DeclarationKey,
    budget: &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
) -> Result<
    Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
    ModelKeyExpansionError,
> {
    let mut admission = FundedMask(budget);
    // The immutable original/ledger root stays alive until successful output
    // adoption. This transient native handle is real, not another payload.
    let mut writes = match original {
        Some(original) => {
            admission.work(1)?;
            admission.bytes(8)?;
            Some(Arc::clone(original))
        }
        None => None,
    };
    shadow_using(&mut writes, population, object, field, &mut admission)?;
    writes.ok_or_else(|| {
        ModelKeyExpansionError::Expansion(super::super::walk::stop(super::super::BROKEN))
    })
}

impl ModelSimState {
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn initial_holder_exists(
        &self,
        system: &super::super::ModelSystem<'_>,
        construct: &super::super::walk::DiagnosticValueConstructor<'_>,
        population: &DeclarationKey,
        key: &str,
    ) -> Result<bool, crate::simulation::expansion::ExpansionStop> {
        super::super::walk::prepare_native_values(system, construct, &mut |values| {
            Mutation(values).before_population_lookup(&self.state, population)?;
            let Some(objects) = self.state.populations.get(population) else {
                return Ok(false);
            };
            Mutation(values).object_lookup(objects, key, 1)?;
            Ok(objects.contains_key(key))
        })
    }
}
