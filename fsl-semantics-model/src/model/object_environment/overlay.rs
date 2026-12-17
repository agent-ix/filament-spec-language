// SPDX-License-Identifier: AGPL-3.0-or-later
//! Persistent assigned-field origins over an original admitted metadata base.

use std::convert::Infallible;
use std::sync::Arc;

type OptionalIndexes = (Option<Arc<FieldOriginIndex>>, Option<Arc<FieldOriginIndex>>);

use filament_exact::{EffectiveId, IdentityCopyError, IntegerDecimalBudget, NodeKey};
use filament_semantic_value::declaration::FieldRef;
use fsl_foundation::budget::DiagnosticPreparationBudget;
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use ix_trace_rs::implements;

use super::projection::{copy_text, items};
use super::{
    FieldOriginIndex, ObjectEnvironment, ReferenceOriginIndices, ReferenceOriginLocus,
    ReferenceOriginProjectionError, ReferenceOrigins,
};
use crate::model::observation::ObservationPreparationError;

impl ObjectEnvironment {
    /// Retain actual assigned-field origins above the ORIGINAL admitted
    /// observation's metadata. Only origin indices are taken from `base`;
    /// this candidate's objects, values and closure authority are unchanged.
    ///
    /// Rows come from exact chosen holder population/key/FieldRef records.
    /// Their already owned payload moves into the new flat index; prior delta
    /// entries alone are copied under this caller's admission. The immutable
    /// original base is shared. Empty assignments are retained as explicit
    /// overrides, never discarded or replaced by an earlier target origin.
    ///
    /// # Errors
    /// The original caller denial or native copy/allocation/size refusal,
    /// before the denied map, String, identity or Arc grows.
    #[implements("FR-226-AC-13")]
    pub fn with_field_reference_origin_delta(
        self,
        base: &Self,
        rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<Self, ReferenceOriginProjectionError> {
        let (fields, delta) = delta_using(
            &base.field_origins,
            &base.field_origin_delta,
            rows,
            &mut Primitive(budget),
        )?;
        let mut candidate = self;
        candidate.field_origin_delta = delta;
        candidate.field_origins = fields;
        Ok(candidate)
    }

    /// Install shadows over the exact original admitted index product. This
    /// ordinary native route preserves its infallible metadata copy policy.
    #[implements("FR-226-AC-13")]
    pub(crate) fn with_reference_origin_indices_delta(
        self,
        base: &ReferenceOriginIndices,
        rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
    ) -> Self {
        self.with_reference_origin_indices(base.with_delta(rows))
    }

    /// Share original admitted base/context/catalog roots and move actual
    /// assigned-field rows through the same flat delta engine. The caller
    /// retains the original index payloads in its SAME ledger before this
    /// operation; each actual copied handle remains this operation's expense.
    /// Native field identity copy errors, including Capacity, stay original.
    #[implements("FR-226-AC-13")]
    pub(crate) fn with_reference_origin_indices_delta_with_budget<B>(
        self,
        base: &ReferenceOriginIndices,
        rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
        budget: &mut B,
    ) -> Result<Self, ObservationPreparationError>
    where
        B: DiagnosticPreparationBudget + crate::model::footprint::FootprintBudget + ?Sized,
    {
        Ok(self.with_reference_origin_indices(base.with_delta_with_budget(rows, budget)?))
    }
}

impl ReferenceOriginIndices {
    /// Apply actual native field rows to these same original roots. Context
    /// and population authorities are shared; only the previous flat delta is
    /// copied. Rows never infer provenance from finished Values or equality.
    #[must_use]
    #[implements("FR-226-AC-13")]
    pub fn with_delta(&self, rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>) -> Self {
        let (fields, delta) = match delta_using(&self.fields, &self.delta, rows, &mut Plain) {
            Ok(roots) => roots,
            Err(never) => match never {},
        };
        Self {
            fields,
            delta,
            contexts: self.contexts.clone(),
            populations: Arc::clone(&self.populations),
        }
    }

    /// Apply those original rows through the caller's same retention owner.
    /// Original base/context/catalog payload is registered before this call;
    /// their actual new handles and every new copied delta field remain paid.
    ///
    /// # Errors
    /// The original caller denial/native identity copy/projection failure.
    /// No partially copied product is published and no native cause is cloned.
    #[implements("FR-226-AC-13")]
    pub fn with_delta_with_budget<B>(
        &self,
        rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
        budget: &mut B,
    ) -> Result<Self, ObservationPreparationError>
    where
        B: DiagnosticPreparationBudget + crate::model::footprint::FootprintBudget + ?Sized,
    {
        let mut provision = Funded(budget);
        let (fields, delta) = delta_using(&self.fields, &self.delta, rows, &mut provision)?;
        if self.contexts.is_some() {
            provision.reference()?;
        }
        provision.reference()?;
        Ok(Self {
            fields,
            delta,
            contexts: self.contexts.clone(),
            populations: Arc::clone(&self.populations),
        })
    }
}

/// ONE original flat merge/order/locus policy, with caller-specific copies.
/// Only the previous delta is traversed; the original base is never copied.
#[implements("FR-226-AC-13")]
fn delta_using<P: Provision>(
    base: &Option<Arc<FieldOriginIndex>>,
    previous: &Option<Arc<FieldOriginIndex>>,
    rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
    provision: &mut P,
) -> Result<OptionalIndexes, P::Error> {
    provision.items(rows.len())?;
    if base.is_some() {
        provision.reference()?;
    }
    if rows.is_empty() {
        if previous.is_some() {
            provision.reference()?;
        }
        return Ok((base.clone(), previous.clone()));
    }
    let mut delta = FieldOriginIndex::new();
    if let Some(previous) = previous {
        provision.items(previous.len())?;
        for (population, owners) in previous.iter() {
            provision.items(owners.len())?;
            for (owner, fields) in owners {
                provision.items(fields.len())?;
                for (field, origins) in fields {
                    let population = provision.node(population)?;
                    let owner = provision.text(owner)?;
                    let field = provision.field(field)?;
                    let origins = provision.origins(origins)?;
                    insert(&mut delta, population, owner, field, origins, provision)?;
                }
            }
        }
    }
    for (population, owner, field, mut origins) in rows {
        if !origins.is_empty() {
            let locus_population = provision.node(&population)?;
            let locus_owner = provision.text(&owner)?;
            let locus_field = provision.field(&field)?;
            provision.arc_payload()?;
            origins = origins.with_locus(ReferenceOriginLocus::ObjectField {
                population: locus_population,
                owner: locus_owner,
                field: locus_field,
            });
        }
        insert(&mut delta, population, owner, field, origins, provision)?;
    }
    provision.arc_payload()?;
    let delta = Some(Arc::new(delta));
    Ok((base.clone(), delta))
}

trait Provision {
    type Error;
    fn items(&mut self, len: usize) -> Result<(), Self::Error>;
    fn reference(&mut self) -> Result<(), Self::Error>;
    fn arc_payload(&mut self) -> Result<(), Self::Error>;
    fn entry(&mut self) -> Result<(), Self::Error>;
    fn node(&mut self, node: &NodeKey) -> Result<NodeKey, Self::Error>;
    fn text(&mut self, text: &str) -> Result<String, Self::Error>;
    fn field(&mut self, field: &FieldRef) -> Result<FieldRef, Self::Error>;
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Self::Error>;
    fn population_lookup(
        &mut self,
        index: &FieldOriginIndex,
        key: &NodeKey,
    ) -> Result<(), Self::Error>;
    fn owner_lookup(&mut self, len: usize, key: &str) -> Result<(), Self::Error>;
    fn field_lookup(&mut self, len: usize, key: &FieldRef) -> Result<(), Self::Error>;
}

struct Plain;
impl Provision for Plain {
    type Error = Infallible;
    #[implements("FR-226-AC-13")]
    fn items(&mut self, _: usize) -> Result<(), Infallible> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self) -> Result<(), Infallible> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn arc_payload(&mut self) -> Result<(), Infallible> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn entry(&mut self) -> Result<(), Infallible> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn node(&mut self, node: &NodeKey) -> Result<NodeKey, Infallible> {
        Ok(node.clone())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<String, Infallible> {
        Ok(text.to_owned())
    }
    #[implements("FR-226-AC-13")]
    fn field(&mut self, field: &FieldRef) -> Result<FieldRef, Infallible> {
        Ok(field.clone())
    }
    #[implements("FR-226-AC-13")]
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Infallible> {
        Ok(origins.clone())
    }
    #[implements("FR-226-AC-13")]
    fn population_lookup(&mut self, _: &FieldOriginIndex, _: &NodeKey) -> Result<(), Infallible> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn owner_lookup(&mut self, _: usize, _: &str) -> Result<(), Infallible> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn field_lookup(&mut self, _: usize, _: &FieldRef) -> Result<(), Infallible> {
        Ok(())
    }
}

/// The original public primitive's exact policy/copy/error behavior remains
/// separate from the canonical diagnostic capability. In particular it does
/// not gain authority over input backings from a bare byte reservation.
struct Primitive<'a, B: ?Sized>(&'a mut B);
impl<B: IntegerDecimalBudget + ?Sized> Provision for Primitive<'_, B> {
    type Error = ReferenceOriginProjectionError;
    #[implements("FR-226-AC-13")]
    fn items(&mut self, len: usize) -> Result<(), Self::Error> {
        items(self.0, len)
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self) -> Result<(), Self::Error> {
        admit(self.0, 8)
    }
    #[implements("FR-226-AC-13")]
    fn arc_payload(&mut self) -> Result<(), Self::Error> {
        admit(self.0, 256 + 8)
    }
    #[implements("FR-226-AC-13")]
    fn entry(&mut self) -> Result<(), Self::Error> {
        admit(self.0, 256)
    }
    #[implements("FR-226-AC-13")]
    fn node(&mut self, node: &NodeKey) -> Result<NodeKey, Self::Error> {
        self.reference()?;
        Ok(node.clone())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<String, Self::Error> {
        copy_text(text, self.0)
    }
    #[implements("FR-226-AC-13")]
    fn field(&mut self, field: &FieldRef) -> Result<FieldRef, Self::Error> {
        copy_field(field, self.0)
    }
    #[implements("FR-226-AC-13")]
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Self::Error> {
        if origins.backing.is_some() {
            self.reference()?;
        }
        if origins.locus.is_some() {
            self.reference()?;
        }
        Ok(origins.clone())
    }
    #[implements("FR-226-AC-13")]
    fn population_lookup(
        &mut self,
        index: &FieldOriginIndex,
        key: &NodeKey,
    ) -> Result<(), Self::Error> {
        let work = key_work(key, self.0)?;
        comparisons(self.0, index.len(), work)
    }
    #[implements("FR-226-AC-13")]
    fn owner_lookup(&mut self, len: usize, key: &str) -> Result<(), Self::Error> {
        comparisons(self.0, len, key.len())
    }
    #[implements("FR-226-AC-13")]
    fn field_lookup(&mut self, len: usize, key: &FieldRef) -> Result<(), Self::Error> {
        field_comparisons(self.0, len, key)
    }
}

struct Funded<'a, B: ?Sized>(&'a mut B);
impl<B: DiagnosticPreparationBudget + crate::model::footprint::FootprintBudget + ?Sized> Provision
    for Funded<'_, B>
{
    type Error = ObservationPreparationError;
    #[implements("FR-226-AC-13")]
    fn items(&mut self, len: usize) -> Result<(), Self::Error> {
        Ok(items(self.0, len)?)
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self) -> Result<(), Self::Error> {
        self.0
            .work(1)
            .map_err(|_| ObservationPreparationError::Denied)?;
        Ok(admit(self.0, 8)?)
    }
    #[implements("FR-226-AC-13")]
    fn arc_payload(&mut self) -> Result<(), Self::Error> {
        self.0
            .work(1)
            .map_err(|_| ObservationPreparationError::Denied)?;
        Ok(admit(self.0, 256 + 8)?)
    }
    #[implements("FR-226-AC-13")]
    fn entry(&mut self) -> Result<(), Self::Error> {
        Ok(admit(self.0, 256)?)
    }
    #[implements("FR-226-AC-13")]
    fn node(&mut self, node: &NodeKey) -> Result<NodeKey, Self::Error> {
        self.0
            .retain_node_input(node)
            .map_err(|_| ObservationPreparationError::Denied)?;
        self.reference()?;
        Ok(node.clone())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<String, Self::Error> {
        copy_text_prepared(text, self.0)
    }
    #[implements("FR-226-AC-13")]
    fn field(&mut self, field: &FieldRef) -> Result<FieldRef, Self::Error> {
        copy_field_identity_parts_with_budget(&field.owner, &field.name, self.0)
    }
    #[implements("FR-226-AC-13")]
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Self::Error> {
        origins
            .try_clone_with_budget(self.0)
            .map_err(|_| ObservationPreparationError::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn population_lookup(
        &mut self,
        index: &FieldOriginIndex,
        key: &NodeKey,
    ) -> Result<(), Self::Error> {
        items(self.0, index.len())?;
        for candidate in index.keys() {
            self.0
                .admit_node_comparisons(key, candidate, 2)
                .map_err(|_| ObservationPreparationError::Denied)?;
        }
        self.0
            .work(2)
            .map_err(|_| ObservationPreparationError::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn owner_lookup(&mut self, len: usize, key: &str) -> Result<(), Self::Error> {
        Ok(comparisons(self.0, len, key.len())?)
    }
    #[implements("FR-226-AC-13")]
    fn field_lookup(&mut self, len: usize, key: &FieldRef) -> Result<(), Self::Error> {
        Ok(field_comparisons(self.0, len, key)?)
    }
}

/// Copy the SAME native identity/name used by both field projection and the
/// flat delta. The input hook admits its logical owned fields exactly once;
/// the original native copy receives physical permission only. Actual copy
/// dispatch/owner/text work is prepaid from the original flat native recipe.
#[implements("FR-226-AC-13")]
pub(crate) fn copy_field_identity_parts_with_budget(
    owner: &EffectiveId,
    name: &str,
    budget: &mut (impl DiagnosticPreparationBudget + ?Sized),
) -> Result<FieldRef, ObservationPreparationError> {
    budget
        .retain_effective_input(owner)
        .map_err(|_| ObservationPreparationError::Denied)?;
    budget
        .work(1)
        .map_err(|_| ObservationPreparationError::Denied)?;
    for original in owner.owner_chain() {
        let units = u64::try_from(original.package().len())
            .ok()
            .and_then(|n| {
                u64::try_from(original.node().len())
                    .ok()
                    .and_then(|m| n.checked_add(m))
            })
            .and_then(|n| n.checked_add(1))
            .ok_or(ObservationPreparationError::SizeOverflow)?;
        budget
            .work(units)
            .map_err(|_| ObservationPreparationError::Denied)?;
    }
    let owner = owner.try_clone_with(&mut |requested| budget.permit_allocation(requested))?;
    Ok(FieldRef {
        owner,
        name: copy_text_prepared(name, budget)?,
    })
}

#[implements("FR-226-AC-13")]
fn copy_text_prepared(
    text: &str,
    budget: &mut (impl DiagnosticPreparationBudget + ?Sized),
) -> Result<String, ObservationPreparationError> {
    items(budget, text.len())?;
    admit(budget, text.len())?;
    budget
        .permit_allocation(text.len())
        .map_err(|_| ObservationPreparationError::Denied)?;
    let mut copied = String::new();
    copied
        .try_reserve_exact(text.len())
        .map_err(|_| ObservationPreparationError::Allocation {
            requested: text.len(),
        })?;
    copied.push_str(text);
    Ok(copied)
}

#[implements("FR-226-AC-13")]
fn insert<P: Provision>(
    index: &mut FieldOriginIndex,
    population: NodeKey,
    owner: String,
    field: FieldRef,
    origins: ReferenceOrigins,
    provision: &mut P,
) -> Result<(), P::Error> {
    provision.population_lookup(index, &population)?;
    if !index.contains_key(&population) {
        provision.entry()?;
    }
    let owners = index.entry(population).or_default();
    provision.owner_lookup(owners.len(), &owner)?;
    if !owners.contains_key(&owner) {
        provision.entry()?;
    }
    let fields = owners.entry(owner).or_default();
    provision.field_lookup(fields.len(), &field)?;
    if !fields.contains_key(&field) {
        provision.entry()?;
    }
    fields.insert(field, origins);
    Ok(())
}

#[implements("FR-226-AC-13")]
fn field_comparisons(
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    len: usize,
    field: &FieldRef,
) -> Result<(), ReferenceOriginProjectionError> {
    let mut work = field.name.len();
    items(budget, field.owner.owner_chain().len())?;
    for original in field.owner.owner_chain() {
        work = work
            .checked_add(std::mem::size_of_val(original))
            .and_then(|n| n.checked_add(original.package().len()))
            .and_then(|n| n.checked_add(original.node().len()))
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
    }
    comparisons(budget, len, work)
}

#[implements("FR-226-AC-13")]
fn copy_field(
    field: &FieldRef,
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<FieldRef, ReferenceOriginProjectionError> {
    let owner = field
        .owner
        .try_clone_with(&mut |bytes| {
            items(budget, bytes)?;
            admit(budget, bytes)
        })
        .map_err(|error| match error {
            IdentityCopyError::Policy(original) => original,
            IdentityCopyError::Allocation { requested } => {
                ReferenceOriginProjectionError::Allocation { requested }
            }
            IdentityCopyError::Capacity { .. } => ReferenceOriginProjectionError::SizeOverflow,
        })?;
    Ok(FieldRef {
        owner,
        name: copy_text(&field.name, budget)?,
    })
}

#[implements("FR-226-AC-13")]
fn comparisons(
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    len: usize,
    key_work: usize,
) -> Result<(), ReferenceOriginProjectionError> {
    // A linear upper bound funds BOTH contains_key and entry/insert before
    // either search. Text/flat-effective comparisons cannot visit more than
    // the new key's complete structural representation per comparison.
    let units = len
        .checked_add(1)
        .and_then(|n| n.checked_mul(2))
        .and_then(|n| key_work.checked_add(1).and_then(|key| n.checked_mul(key)))
        .and_then(|n| u64::try_from(n).ok())
        .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
    budget
        .work(units)
        .map_err(|_| ReferenceOriginProjectionError::Denied)
}

#[implements("FR-226-AC-13")]
fn key_work(
    key: &NodeKey,
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<usize, ReferenceOriginProjectionError> {
    let mut sink = KeyWork {
        budget,
        structure: 0,
        text: 0,
    };
    project_node_key(key, &mut sink)?;
    sink.structure
        .checked_add(sink.text)
        .and_then(|n| n.checked_mul(sink.structure))
        .ok_or(ReferenceOriginProjectionError::SizeOverflow)
}

struct KeyWork<'budget, B: ?Sized> {
    budget: &'budget mut B,
    structure: usize,
    text: usize,
}

impl<B: IntegerDecimalBudget + ?Sized> NodeIdentitySink for KeyWork<'_, B> {
    type Error = ReferenceOriginProjectionError;
    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.budget
            .work(1)
            .map_err(|_| ReferenceOriginProjectionError::Denied)?;
        // Two structural comparison tokens per projection visit bound the
        // native package/path/ordinal/end recipe. The indexed fallback can
        // revisit a prefix per token: T*(T+owned_text_bytes) bounds it without
        // squaring a single large flat text buffer.
        self.structure = self
            .structure
            .checked_add(2)
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn name(&mut self, _: &'static str) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn ordinal(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        self.text = self
            .text
            .checked_add(text.len())
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn end_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn end_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push_path<'path>(
        &mut self,
        stack: &mut Vec<filament_exact::NodePathIter<'path>>,
        path: filament_exact::NodePathIter<'path>,
    ) -> Result<(), Self::Error> {
        let requested = stack
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(std::mem::size_of::<filament_exact::NodePathIter<'path>>()))
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
        admit(
            self.budget,
            std::mem::size_of::<filament_exact::NodePathIter<'path>>(),
        )?;
        stack
            .try_reserve_exact(1)
            .map_err(|_| ReferenceOriginProjectionError::Allocation { requested })?;
        stack.push(path);
        Ok(())
    }
}

#[implements("FR-226-AC-13")]
fn admit(
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    bytes: usize,
) -> Result<(), ReferenceOriginProjectionError> {
    budget
        .reserve(bytes)
        .map_err(|_| ReferenceOriginProjectionError::Denied)
}
#[cfg(test)]
mod tests {
    use filament_exact::{
        Cancel, Charge, ChargePoint, EffectiveId, Integer, OriginalDeclarationKey, PathSegment,
        Reservation, ReservationDenied, ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    use super::super::ReferenceOccurrence;
    use super::*;

    struct Admission<'owner> {
        owner: &'owner DiagnosticBudget,
        denied: Option<BudgetStop>,
    }
    impl Admission<'_> {
        fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            result.map_err(|stop| {
                if self.denied.is_none() {
                    self.denied = Some(stop);
                }
                ReservationDenied
            })
        }
    }
    impl Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture reservation")),
            )
        }
    }
    impl IntegerDecimalBudget for Admission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
            )
        }
    }
    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units,
            result_units: 64,
            projection_bytes: 1_000_000,
        }
    }
    fn node(name: &str) -> NodeKey {
        NodeKey::new("origin-overlay", vec![PathSegment::Text(name.into())], 0)
            .expect("supplied native key")
    }
    fn field(name: &str) -> FieldRef {
        FieldRef {
            owner: EffectiveId::new(
                None,
                OriginalDeclarationKey::new("origin-overlay", "Holder"),
            ),
            name: name.into(),
        }
    }
    fn origin(population: &NodeKey) -> ReferenceOrigins {
        ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
            path: Vec::new(),
            population: population.clone(),
        }])
    }

    /// Supplied native owner metadata qualifies the index operation. Genuine
    /// post-state/field choice authority belongs to the caller's admission.
    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn rebuilt_candidate_preserves_original_base_and_last_assigned_origin() {
        let holder = node("holder-population");
        let old = node("old-target");
        let chosen = node("chosen-target");
        let final_rhs = node("actual-rhs-target");
        let a = field("a");
        let b = field("b");
        let unchanged = field("unchanged");
        let base = ObjectEnvironment::default().with_field_reference_origins([
            (holder.clone(), "owner".into(), a.clone(), origin(&old)),
            (holder.clone(), "owner".into(), b.clone(), origin(&old)),
            (
                holder.clone(),
                "owner".into(),
                unchanged.clone(),
                origin(&old),
            ),
        ]);
        let rows = vec![
            (
                holder.clone(),
                "owner".into(),
                a.clone(),
                ReferenceOrigins::default(),
            ),
            (holder.clone(), "owner".into(), b.clone(), origin(&chosen)),
            (
                holder.clone(),
                "owner".into(),
                b.clone(),
                origin(&final_rhs),
            ),
        ];
        let candidate = ObjectEnvironment::default();
        let original_objects = candidate.objects() as *const _;
        let owner = DiagnosticBudget::new(100_000, limits(1_000_000), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        let overlaid = candidate
            .with_field_reference_origin_delta(&base, rows, &mut budget)
            .expect("funded native metadata overlay");
        assert!(
            std::ptr::eq(original_objects, overlaid.objects()),
            "candidate closure/value authority is unchanged"
        );
        assert!(overlaid
            .field_reference_origins(&holder, "owner", &a)
            .expect("explicit empty override")
            .is_empty());
        let actual = overlaid
            .field_reference_origins(&holder, "owner", &b)
            .expect("actual final assignment");
        assert_eq!(actual.population(), Some(&final_rhs));
        assert!(
            matches!(actual.locus(),Some(ReferenceOriginLocus::ObjectField{population,owner,field})
            if population == &holder && owner == "owner" && field == &b)
        );
        assert_eq!(
            overlaid
                .field_reference_origins(&holder, "owner", &unchanged)
                .and_then(ReferenceOrigins::population),
            Some(&old)
        );
        assert_eq!(
            base.field_reference_origins(&holder, "owner", &a)
                .and_then(ReferenceOrigins::population),
            Some(&old)
        );
        assert_eq!(
            base.field_reference_origins(&holder, "owner", &b)
                .and_then(ReferenceOrigins::population),
            Some(&old)
        );
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn repeated_overlay_merges_only_previous_delta_and_never_copies_the_original_base() {
        let holder = node("holder");
        let old = node("old");
        let chosen = node("chosen");
        let assigned = field("assigned");
        let mut costs = Vec::new();
        for name in ["b".to_owned(), "unchanged".repeat(128)] {
            let untouched = field(&name);
            let base = ObjectEnvironment::default().with_field_reference_origins([
                (
                    holder.clone(),
                    "owner".into(),
                    assigned.clone(),
                    origin(&old),
                ),
                (
                    holder.clone(),
                    "owner".into(),
                    untouched.clone(),
                    origin(&old),
                ),
            ]);
            let first_rows = vec![(
                holder.clone(),
                "owner".into(),
                assigned.clone(),
                ReferenceOrigins::default(),
            )];
            let owner = DiagnosticBudget::new(100_000, limits(1_000_000), &Cancel::new());
            let mut budget = Admission {
                owner: &owner,
                denied: None,
            };
            let first = ObjectEnvironment::default()
                .with_field_reference_origin_delta(&base, first_rows, &mut budget)
                .expect("first actual assignment");
            costs.push(owner.usage());
            let second_rows = vec![(
                holder.clone(),
                "owner".into(),
                untouched.clone(),
                origin(&chosen),
            )];
            let second = ObjectEnvironment::default()
                .with_field_reference_origin_delta(&first, second_rows, &mut budget)
                .expect("funded previous-delta merge");
            assert!(second
                .field_reference_origins(&holder, "owner", &assigned)
                .expect("earlier empty assignment")
                .is_empty());
            assert_eq!(
                second
                    .field_reference_origins(&holder, "owner", &untouched)
                    .and_then(ReferenceOrigins::population),
                Some(&chosen)
            );
            assert!(Arc::ptr_eq(
                second.field_origins.as_ref().expect("shared original base"),
                base.field_origins.as_ref().expect("original index")
            ));
            let delta = second
                .field_origin_delta
                .as_ref()
                .expect("one flat delta index");
            assert_eq!(
                delta
                    .get(&holder)
                    .expect("holder")
                    .get("owner")
                    .expect("owner")
                    .len(),
                2
            );
        }
        assert_eq!(
            costs[0], costs[1],
            "the unrelated original base field text is shared without inspection/copy"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn unchanged_base_reference_has_exact_zero_and_eight_byte_bounds() {
        let holder = node("holder");
        let f = field("field");
        let base = ObjectEnvironment::default().with_field_reference_origins([(
            holder.clone(),
            "owner".into(),
            f.clone(),
            origin(&node("target")),
        )]);
        for bound in [0, 7, 8, 9] {
            let owner = DiagnosticBudget::new(bound, limits(64), &Cancel::new());
            let mut budget = Admission {
                owner: &owner,
                denied: None,
            };
            let result = ObjectEnvironment::default().with_field_reference_origin_delta(
                &base,
                Vec::new(),
                &mut budget,
            );
            if bound < 8 {
                assert!(matches!(
                    result,
                    Err(ReferenceOriginProjectionError::Denied)
                ));
                assert!(
                    matches!(budget.denied,Some(BudgetStop::Limit(stop)) if stop.setting()==Setting::AnalysisRetainedBytes && stop.configured_bound()==bound)
                );
                assert_eq!(owner.usage().retained_bytes, 0);
            } else {
                let shared = result.expect("one exact shared base reference");
                assert_eq!(owner.usage().retained_bytes, 8);
                assert!(Arc::ptr_eq(
                    shared.field_origins.as_ref().expect("shared"),
                    base.field_origins.as_ref().expect("base")
                ));
            }
        }
        let empty = ObjectEnvironment::default();
        let owner = DiagnosticBudget::new(0, limits(64), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        assert!(ObjectEnvironment::default()
            .with_field_reference_origin_delta(&empty, Vec::new(), &mut budget)
            .is_ok());
        assert_eq!(owner.usage().retained_bytes, 0);
    }
    /// Supplied native facts exercise the ORIGINAL ordinary index engine;
    /// custody/field-population production is qualified by its actual caller.
    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn ordinary_custody_delta_shares_original_roots_and_preserves_empty_last_writes() {
        let holder = node("actual-holder");
        let old = node("original-target");
        let chosen = node("chosen-target");
        let field_a = field("a");
        let field_b = field("b");
        let environment = ObjectEnvironment::default().with_field_reference_origins([
            (holder.clone(), "o".into(), field_a.clone(), origin(&old)),
            (holder.clone(), "o".into(), field_b.clone(), origin(&old)),
        ]);
        let base = environment.into_reference_origin_indices();
        let first = ObjectEnvironment::default().with_reference_origin_indices_delta(
            &base,
            vec![(holder.clone(), "o".into(), field_a.clone(), origin(&chosen))],
        );
        let first = first.into_reference_origin_indices();
        let overlaid = ObjectEnvironment::default().with_reference_origin_indices_delta(
            &first,
            vec![
                (holder.clone(), "o".into(), field_a.clone(), origin(&chosen)),
                (
                    holder.clone(),
                    "o".into(),
                    field_a.clone(),
                    ReferenceOrigins::default(),
                ),
            ],
        );
        assert!(Arc::ptr_eq(
            overlaid.field_origins.as_ref().expect("original base"),
            base.fields.as_ref().expect("base")
        ));
        assert!(Arc::ptr_eq(
            &overlaid.population_provenance,
            &base.populations
        ));
        assert!(
            overlaid.context_origins.is_none(),
            "genuine context absence remains absent"
        );
        assert!(overlaid
            .field_reference_origins(&holder, "o", &field_a)
            .expect("explicit shadow")
            .is_empty());
        assert_eq!(
            overlaid
                .field_reference_origins(&holder, "o", &field_b)
                .and_then(ReferenceOrigins::population),
            Some(&old)
        );
        assert_eq!(
            base.field_reference_origins(&holder, "o", &field_a)
                .and_then(ReferenceOrigins::population),
            Some(&old)
        );
        assert_eq!(
            first
                .field_reference_origins(&holder, "o", &field_a)
                .and_then(ReferenceOrigins::population),
            Some(&chosen)
        );
        assert_eq!(
            overlaid
                .field_origin_delta
                .as_ref()
                .expect("one flat delta")
                .get(&holder)
                .expect("holder")
                .get("o")
                .expect("object")
                .len(),
            1
        );
    }

    /// This standalone native EffectiveId owns only its flat chain/text,
    /// with no shared type/node backing. The fixture derives its exact logical
    /// initialization from the REAL native copier before measurement, then
    /// lends the actual request owner to the production copier. This does not
    /// stand in for the H retainer or claim first-observation authority.
    struct FieldAdmission<'a> {
        base: Admission<'a>,
        expected: &'a EffectiveId,
        logical_effective: usize,
        physical: usize,
        fail_allocation: bool,
    }
    impl Reservation for FieldAdmission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.base.reserve(bytes)
        }
    }
    impl IntegerDecimalBudget for FieldAdmission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.base.work(units)
        }
    }
    impl DiagnosticPreparationBudget for FieldAdmission<'_> {
        fn construct_type_input(
            &mut self,
            _: &mut dyn FnMut(
                &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
            ) -> Result<
                filament_exact::ValueType,
                filament_exact::ReservationDenied,
            >,
        ) -> Result<filament_exact::ValueType, filament_exact::ReservationDenied> {
            unreachable!("this fixture never invokes an original fresh descriptor factory")
        }
        fn retain_effective_input(
            &mut self,
            identity: &EffectiveId,
        ) -> Result<(), ReservationDenied> {
            assert!(
                std::ptr::eq(identity, self.expected),
                "the original borrowed identity reaches admission"
            );
            self.reserve(self.logical_effective)
        }
        fn permit_allocation(&mut self, requested: usize) -> Result<(), ReservationDenied> {
            self.work(0)?;
            self.physical += 1;
            if self.fail_allocation {
                self.fail_allocation = false;
                fsv_failing_allocator::arm(0);
            }
            // requested is physical permission, never another retained debit.
            assert!(requested != 0, "fixture native buffers are nonempty");
            Ok(())
        }
        fn retain_value_input(
            &mut self,
            _: &filament_exact::Value,
        ) -> Result<(), ReservationDenied> {
            panic!("field copier has no Value input")
        }
        fn retain_reference_input(
            &mut self,
            _: &filament_exact::ObjectReference,
        ) -> Result<(), ReservationDenied> {
            panic!("field copier has no reference input")
        }
        fn retain_enum_members_input(
            &mut self,
            _: &filament_semantic_value::enumeration::EnumMemberIndex,
        ) -> Result<(), filament_exact::ReservationDenied> {
            unreachable!("this exact native component does not copy an equality enum index")
        }

        fn retain_type_input(
            &mut self,
            _: &filament_exact::ValueType,
        ) -> Result<(), ReservationDenied> {
            panic!("field copier has no type input")
        }
        fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
            panic!("field copier has no NodeKey input")
        }
        fn retain_unit_input(
            &mut self,
            _: &filament_exact::UnitId,
        ) -> Result<(), ReservationDenied> {
            panic!("field copier has no unit input")
        }
        fn construct_node_input(
            &mut self,
            _: &mut dyn FnMut(
                &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
            ) -> Result<
                NodeKey,
                filament_exact::NodeKeyConstructionError<ReservationDenied>,
            >,
        ) -> Result<NodeKey, filament_exact::NodeKeyConstructionError<ReservationDenied>> {
            panic!("field copier constructs no node")
        }
    }
    fn field_fixture() -> (EffectiveId, usize, u64) {
        let owner = EffectiveId::new(
            Some(EffectiveId::new(
                None,
                OriginalDeclarationKey::new("p🌱", "outer"),
            )),
            OriginalDeclarationKey::new("p🌱", "inner"),
        );
        let mut logical = 0usize;
        let mut work = 0u64;
        let copied = owner
            .try_clone_with_funding(&mut |request| {
                match request {
                    filament_exact::ValueFundingRequest::Work { units } => work += units,
                    filament_exact::ValueFundingRequest::InitializePayload {
                        retention: filament_exact::ValueRetention::Temporary,
                        initialized_bytes,
                    } => {
                        work += u64::try_from(initialized_bytes)
                            .expect("fixture temporary text work fits its counter")
                    }
                    filament_exact::ValueFundingRequest::InitializePayload {
                        retention: filament_exact::ValueRetention::Kept,
                        initialized_bytes,
                    } => logical += initialized_bytes,
                    filament_exact::ValueFundingRequest::Reserve { .. } => {}
                    filament_exact::ValueFundingRequest::InitializeInteger { .. } => {
                        panic!("native EffectiveId has no numeric buffer")
                    }
                }
                Ok::<_, Infallible>(())
            })
            .expect("REAL native copy event oracle outside measured action");
        assert_eq!(copied, owner);
        (owner, logical, work)
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn prepared_field_copy_preserves_native_data_and_exact_work_storage_boundaries() {
        let (identity, logical, native_work) = field_fixture();
        let name = "f🌱";
        let storage = u64::try_from(logical + name.len()).expect("fixture logical lengths");
        let work = native_work + u64::try_from(name.len()).expect("fixture text") + 1;
        for memory in [0, storage - 1, storage, storage + 1] {
            let owner = DiagnosticBudget::new(memory, limits(work + 1), &Cancel::new());
            let mut budget = FieldAdmission {
                base: Admission {
                    owner: &owner,
                    denied: None,
                },
                expected: &identity,
                logical_effective: logical,
                physical: 0,
                fail_allocation: false,
            };
            let actual = copy_field_identity_parts_with_budget(&identity, name, &mut budget);
            if memory < storage {
                assert!(matches!(
                    actual,
                    Err(ObservationPreparationError::Denied
                        | ObservationPreparationError::Origins(
                            ReferenceOriginProjectionError::Denied
                        ))
                ));
                assert!(
                    matches!(budget.base.denied, Some(BudgetStop::Limit(original)) if original.setting()==Setting::AnalysisRetainedBytes && original.configured_bound()==memory)
                );
                assert!(owner.usage().retained_bytes <= memory);
                if memory == 0 {
                    assert_eq!(budget.physical, 0);
                }
            } else {
                let actual = actual.expect("actual original metadata copy");
                assert_eq!(actual.owner, identity);
                assert_eq!(actual.name, name);
                assert_eq!(
                    owner.usage().retained_bytes,
                    storage,
                    "physical requests do not duplicate initialized payload"
                );
                assert_eq!(
                    owner.usage().work_units,
                    work,
                    "native fixed dispatch/per-owner work is included exactly once"
                );
            }
        }
        for units in [0, work - 1, work, work + 1] {
            let owner = DiagnosticBudget::new(storage, limits(units), &Cancel::new());
            let mut budget = FieldAdmission {
                base: Admission {
                    owner: &owner,
                    denied: None,
                },
                expected: &identity,
                logical_effective: logical,
                physical: 0,
                fail_allocation: false,
            };
            let result = copy_field_identity_parts_with_budget(&identity, name, &mut budget);
            assert_eq!(result.is_ok(), units >= work);
            if units < work {
                assert!(matches!(
                    budget.base.denied,
                    Some(BudgetStop::Accounting(_))
                ));
                assert!(owner.usage().work_units <= units);
            }
        }
        let owner = DiagnosticBudget::new(storage, limits(work), &Cancel::new());
        owner.cancel(filament_exact::CancelCause::Requested);
        let mut budget = FieldAdmission {
            base: Admission {
                owner: &owner,
                denied: None,
            },
            expected: &identity,
            logical_effective: logical,
            physical: 0,
            fail_allocation: false,
        };
        assert!(matches!(
            copy_field_identity_parts_with_budget(&identity, name, &mut budget),
            Err(ObservationPreparationError::Denied)
        ));
        assert!(matches!(
            budget.base.denied,
            Some(BudgetStop::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ));
        assert_eq!(budget.physical, 0);
    }

    #[cfg(not(feature = "allocation-counter-tests"))]
    #[trace("FR-226-AC-13")]
    #[test]
    fn prepared_field_copy_keeps_original_native_allocation_request_and_owner_prefix() {
        let (identity, logical, work) = field_fixture();
        let owner = DiagnosticBudget::new(100_000, limits(work + 100), &Cancel::new());
        let mut budget = FieldAdmission {
            base: Admission {
                owner: &owner,
                denied: None,
            },
            expected: &identity,
            logical_effective: logical,
            physical: 0,
            fail_allocation: true,
        };
        let actual = copy_field_identity_parts_with_budget(&identity, "name", &mut budget);
        let failed = fsv_failing_allocator::disarm()
            .expect("original native identity buffer allocation failed");
        assert!(
            matches!(actual, Err(ObservationPreparationError::IdentityCopy(IdentityCopyError::Allocation{requested})) if requested == failed)
        );
        assert!(
            budget.base.denied.is_none(),
            "allocator failure does not mint a quota cause"
        );
        assert_eq!(budget.physical, 1);
        assert_eq!(
            owner.usage().retained_bytes,
            u64::try_from(logical).expect("fixture logical prefix")
        );
    }
}
