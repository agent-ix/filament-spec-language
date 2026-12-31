// SPDX-License-Identifier: AGPL-3.0-or-later
//! Persistent assigned-field origins over an original admitted metadata base.

use std::convert::Infallible;
use std::sync::Arc;

type OptionalIndexes = (Option<Arc<FieldOriginIndex>>, Option<Arc<FieldOriginIndex>>);

use filament_exact::{Bounds, EffectiveId, NodeKey, StorageBudget};
use filament_semantic_value::declaration::FieldRef;
use ix_trace_rs::implements;

use super::projection::{copy_text, OriginAdmission};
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
    /// The caller's cancellation or storage stop, or a native
    /// allocation/size refusal, before the denied map, String or Arc grows.
    #[implements("FR-226-AC-13")]
    pub fn with_field_reference_origin_delta(
        self,
        base: &Self,
        rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ReferenceOriginProjectionError> {
        let (fields, delta) = delta_using(
            &base.field_origins,
            &base.field_origin_delta,
            rows,
            &mut Admitted(&mut OriginAdmission::new(bounds, storage)?),
        )?;
        let mut candidate = self;
        candidate.field_origin_delta = delta;
        candidate.field_origins = fields;
        Ok(candidate)
    }

    /// Share original admitted base/context/catalog roots and move actual
    /// assigned-field rows through the same flat delta engine, admitting each
    /// copied entry under the caller's bounds and storage owner.
    #[implements("FR-226-AC-13")]
    pub(crate) fn with_reference_origin_indices_delta_with_budget(
        self,
        base: &ReferenceOriginIndices,
        rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ObservationPreparationError> {
        Ok(self.with_reference_origin_indices(base.with_delta_with_budget(rows, bounds, storage)?))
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

    /// Apply those original rows under the caller's bounds and storage owner.
    /// Every new copied delta entry, text and handle is admitted first.
    ///
    /// # Errors
    /// The caller's cancellation or storage stop, or a native allocation or
    /// size refusal. No partially copied product is published.
    #[implements("FR-226-AC-13")]
    pub fn with_delta_with_budget(
        &self,
        rows: Vec<(NodeKey, String, FieldRef, ReferenceOrigins)>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ObservationPreparationError> {
        let admission = &mut OriginAdmission::new(bounds, storage)?;
        let mut provision = Admitted(admission);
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
    provision.step()?;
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
        for (population, owners) in previous.iter() {
            for (owner, fields) in owners {
                for (field, origins) in fields {
                    provision.step()?;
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
        provision.step()?;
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
    fn step(&mut self) -> Result<(), Self::Error>;
    fn reference(&mut self) -> Result<(), Self::Error>;
    fn arc_payload(&mut self) -> Result<(), Self::Error>;
    fn entry(&mut self) -> Result<(), Self::Error>;
    fn node(&mut self, node: &NodeKey) -> Result<NodeKey, Self::Error>;
    fn text(&mut self, text: &str) -> Result<String, Self::Error>;
    fn field(&mut self, field: &FieldRef) -> Result<FieldRef, Self::Error>;
    fn origins(&mut self, origins: &ReferenceOrigins) -> Result<ReferenceOrigins, Self::Error>;
}

struct Plain;
impl Provision for Plain {
    type Error = Infallible;
    #[implements("FR-226-AC-13")]
    fn step(&mut self) -> Result<(), Infallible> {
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
}

/// Copies admitted under the caller's bounds and storage owner: each new
/// handle, map entry, shared root and owned text is reserved before it grows.
struct Admitted<'a, 'b>(&'a mut OriginAdmission<'b>);
impl Provision for Admitted<'_, '_> {
    type Error = ReferenceOriginProjectionError;
    #[implements("FR-226-AC-13")]
    fn step(&mut self) -> Result<(), Self::Error> {
        Ok(self.0.poll()?)
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self) -> Result<(), Self::Error> {
        Ok(self.0.reserve(8)?)
    }
    #[implements("FR-226-AC-13")]
    fn arc_payload(&mut self) -> Result<(), Self::Error> {
        Ok(self.0.reserve(256 + 8)?)
    }
    #[implements("FR-226-AC-13")]
    fn entry(&mut self) -> Result<(), Self::Error> {
        Ok(self.0.reserve(256)?)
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
        copy_field(&field.owner, &field.name, self.0)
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
}

/// Copy the SAME native identity/name used by both field projection and the
/// flat delta, under the caller's bounds and storage owner. The identity is
/// a shallow share; the name is owned text admitted before it is allocated.
///
/// # Errors
/// The caller's cancellation or storage stop, or a native allocation refusal.
#[implements("FR-226-AC-13")]
pub(crate) fn copy_field_identity_parts_with_budget(
    owner: &EffectiveId,
    name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<FieldRef, ObservationPreparationError> {
    Ok(copy_field(
        owner,
        name,
        &mut OriginAdmission::new(bounds, storage)?,
    )?)
}

#[implements("FR-226-AC-13")]
fn copy_field(
    owner: &EffectiveId,
    name: &str,
    admission: &mut OriginAdmission<'_>,
) -> Result<FieldRef, ReferenceOriginProjectionError> {
    admission.reserve(8)?;
    Ok(FieldRef {
        owner: owner.clone(),
        name: copy_text(name, admission)?,
    })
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
    provision.step()?;
    if !index.contains_key(&population) {
        provision.entry()?;
    }
    let owners = index.entry(population).or_default();
    if !owners.contains_key(&owner) {
        provision.entry()?;
    }
    let fields = owners.entry(owner).or_default();
    if !fields.contains_key(&field) {
        provision.entry()?;
    }
    fields.insert(field, origins);
    Ok(())
}
#[cfg(test)]
mod tests {
    use filament_exact::{
        CancelCause, Needed, OriginalDeclarationKey, PathSegment, PhysicalStop, Stop, StorageClass,
    };
    use fsl_semantics_value::test_context::{context, node_key};
    use ix_trace_rs::trace;

    use super::super::ReferenceOccurrence;
    use super::*;

    /// Test bounds and a workspace owner of `bound` live bytes.
    fn owner(bound: u64) -> (Bounds, StorageBudget) {
        let (bounds, _) = context();
        (bounds, StorageBudget::new(StorageClass::Workspace, bound))
    }
    fn node(name: &str) -> NodeKey {
        node_key("origin-overlay", vec![PathSegment::Text(name.into())], 0)
            .expect("supplied native key")
    }
    fn holder_identity() -> EffectiveId {
        let (bounds, storage) = context();
        let original = OriginalDeclarationKey::construct(
            "origin-overlay".into(),
            "Holder".into(),
            &bounds,
            &storage,
        )
        .expect("test declaration key");
        EffectiveId::construct(None, original, &bounds, &storage).expect("test identity")
    }
    fn field(name: &str) -> FieldRef {
        FieldRef {
            owner: holder_identity(),
            name: name.into(),
        }
    }
    fn origin(population: &NodeKey) -> ReferenceOrigins {
        ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
            path: Vec::new(),
            population: population.clone(),
        }])
    }

    #[trace("FR-1074-AC-2")]
    #[test]
    fn scalar_memo_equivalence_requires_the_same_explicit_empty_assignments() {
        let holder = node("holder");
        let base = ObjectEnvironment::default().into_reference_origin_indices();
        let row = |name, origins| (holder.clone(), "owner".into(), field(name), origins);
        let empty = || row("field", ReferenceOrigins::default());
        let left = base.with_delta(vec![empty()]);
        let right = base.with_delta(vec![empty()]);
        assert!(!left.shares_storage_with(&right));
        assert!(left.same_empty_origin_assignments(&right));
        assert!(!left.same_empty_origin_assignments(&base));
        assert!(!left.same_empty_origin_assignments(
            &base.with_delta(vec![row("another-field", ReferenceOrigins::default())])
        ));
        assert!(!left.same_empty_origin_assignments(
            &base.with_delta(vec![row("field", origin(&node("target")))])
        ));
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
        let (bounds, storage) = owner(100_000);
        let overlaid = candidate
            .with_field_reference_origin_delta(&base, rows, &bounds, &storage)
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
            let (bounds, storage) = owner(100_000);
            let first = ObjectEnvironment::default()
                .with_field_reference_origin_delta(&base, first_rows, &bounds, &storage)
                .expect("first actual assignment");
            let second_rows = vec![(
                holder.clone(),
                "owner".into(),
                untouched.clone(),
                origin(&chosen),
            )];
            let second = ObjectEnvironment::default()
                .with_field_reference_origin_delta(&first, second_rows, &bounds, &storage)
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
            let (bounds, storage) = owner(bound);
            let result = ObjectEnvironment::default().with_field_reference_origin_delta(
                &base,
                Vec::new(),
                &bounds,
                &storage,
            );
            if bound < 8 {
                assert!(matches!(
                    result,
                    Err(ReferenceOriginProjectionError::Stopped(Stop::Physical(
                        PhysicalStop::WorkspaceLimit { bound: denied, .. }
                    ))) if denied == bound
                ));
            } else {
                let shared = result.expect("one exact shared base reference");
                assert!(Arc::ptr_eq(
                    shared.field_origins.as_ref().expect("shared"),
                    base.field_origins.as_ref().expect("base")
                ));
            }
        }
        let empty = ObjectEnvironment::default();
        let (bounds, storage) = owner(0);
        assert!(ObjectEnvironment::default()
            .with_field_reference_origin_delta(&empty, Vec::new(), &bounds, &storage)
            .is_ok());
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
        let (bounds, storage) = fsl_semantics_value::test_context::context();
        let first = ObjectEnvironment::default()
            .with_reference_origin_indices_delta_with_budget(
                &base,
                vec![(holder.clone(), "o".into(), field_a.clone(), origin(&chosen))],
                &bounds,
                &storage,
            )
            .unwrap();
        let first = first.into_reference_origin_indices();
        let overlaid = ObjectEnvironment::default()
            .with_reference_origin_indices_delta_with_budget(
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
            &bounds,
            &storage,
        )
        .unwrap();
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

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn prepared_field_copy_shares_the_identity_and_admits_the_name() {
        let identity = holder_identity();
        let name = "f🌱";
        let exact = 8 + u64::try_from(name.len()).expect("fixture name");
        for bound in [0, exact - 1, exact, exact + 1] {
            let (bounds, storage) = owner(bound);
            let actual = copy_field_identity_parts_with_budget(&identity, name, &bounds, &storage);
            if bound < exact {
                let requested = if bound < 8 { 8 } else { exact };
                assert!(matches!(
                    actual,
                    Err(ObservationPreparationError::Origins(
                        ReferenceOriginProjectionError::Stopped(Stop::Physical(
                            PhysicalStop::WorkspaceLimit { bound: denied, requested: Needed::Exact(needed), .. }
                        ))
                    )) if denied == bound && needed == requested
                ));
            } else {
                let actual = actual.expect("actual original metadata copy");
                assert_eq!(actual.owner, identity);
                assert_eq!(actual.name, name);
            }
            assert_eq!(storage.live(), 0);
        }
        let (bounds, storage) = owner(exact);
        bounds.cancel().cancel(CancelCause::Requested);
        assert!(matches!(
            copy_field_identity_parts_with_budget(&identity, name, &bounds, &storage),
            Err(ObservationPreparationError::Origins(
                ReferenceOriginProjectionError::Stopped(Stop::Cancelled {
                    cause: CancelCause::Requested
                })
            ))
        ));
    }
}
