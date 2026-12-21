// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission-funded copies of actual selected native reference occurrences.

use std::mem::size_of;

use filament_exact::{
    length_amount, Bounds, CollectionKind, Needed, PhysicalStop, Stop, StorageBudget, StorageLease,
};
use filament_semantic_value::admission::PathStep;

use super::{
    OriginPrefix, ReferenceOccurrence, ReferenceOriginBuilder, ReferenceOriginPrefix,
    ReferenceOrigins,
};

/// Why original reference occurrences could not be copied.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReferenceOriginProjectionError {
    /// The caller's bounds or storage owner stopped the copy: cancellation,
    /// a deadline or the storage bound.
    #[error("reference-origin copying stopped: {0:?}")]
    Stopped(Stop),
    /// A native output/path/text reservation failed after caller admission.
    #[error("reference-origin storage allocation failed: {requested} bytes")]
    Allocation {
        /// Complete requested output block, independent of allocator capacity.
        requested: usize,
    },
    /// A logical size cannot be represented by the platform.
    #[error("reference-origin storage size overflow")]
    SizeOverflow,
    /// The original selected subtree contains a canonicalized Set/Bag marker.
    /// The prefix is the actual immutable arena position, never a source
    /// occurrence, wire locus, guessed ordinal or reconstructed path.
    #[error("reference origins unavailable at {prefix:?}: {collection:?}")]
    Unavailable {
        /// The original unavailable collection kind.
        collection: CollectionKind,
        /// The original marker in this input's still-borrowed backing.
        prefix: ReferenceOriginPrefix,
    },
    /// Public builders can be given a prefix from another builder. Refuse a
    /// missing or nondecreasing parent link rather than looping or inventing
    /// a relative path through that malformed metadata.
    #[error("invalid native reference-origin prefix {prefix:?}")]
    InvalidPrefix {
        /// The actual prefix whose private backing link was invalid.
        prefix: ReferenceOriginPrefix,
    },
}

impl From<Stop> for ReferenceOriginProjectionError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The caller's bounds and one storage lease that grows with every byte an
/// origin copy admits before allocating it. The lease is released when the
/// copy returns, so the storage bound limits the copy's peak workspace.
pub(crate) struct OriginAdmission<'a> {
    bounds: &'a Bounds,
    lease: StorageLease,
}

impl<'a> OriginAdmission<'a> {
    /// Admission under `bounds`, charging `storage`.
    ///
    /// # Errors
    /// The storage owner's stop.
    pub(crate) fn new(bounds: &'a Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            bounds,
            lease: storage.reserve(0)?,
        })
    }

    /// Poll the caller's cancellation and deadline before one more step.
    ///
    /// # Errors
    /// The cancellation stop.
    pub(crate) fn poll(&self) -> Result<(), Stop> {
        self.bounds.poll()
    }

    /// Admit `bytes` more live storage before the allocation that needs them.
    ///
    /// # Errors
    /// Cancellation, or the storage owner's bound.
    pub(crate) fn reserve(&mut self, bytes: usize) -> Result<(), Stop> {
        self.bounds.poll()?;
        let total = self
            .lease
            .bytes()
            .checked_add(length_amount(bytes))
            .ok_or(Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))?;
        self.lease.resize(total)
    }
}

impl ReferenceOrigins {
    /// Move caller-owned exact occurrences into the existing native builder,
    /// admitting every NEW prefix/index entry, duplicated field String and
    /// immutable backing Arc before growth. Source occurrence/path/native-key
    /// allocations already belong to the caller; moving them neither copies
    /// their payload nor refunds their original admission.
    ///
    /// This is the ordinary constructor's data model and last-fact-wins rule.
    /// It adds no inferred occurrences, normalization, allowance or byte claim.
    /// A diagnostic owner that adopts this construction must pin the actual
    /// returned backing and preserve the same ownership of moved input data.
    ///
    /// # Errors
    /// The first original caller denial, native Vec/String allocation refusal,
    /// or representational size overflow. No partially built origins escape.
    pub fn try_from_occurrences_with(
        references: Vec<ReferenceOccurrence>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ReferenceOriginProjectionError> {
        let budget = &mut OriginAdmission::new(bounds, storage)?;
        budget.poll()?;
        let mut builder = ReferenceOriginBuilder::default();
        for occurrence in references {
            let mut prefix = builder.root();
            budget.poll()?;
            for step in occurrence.path {
                prefix = builder.try_enter_with(prefix, step, budget)?;
            }
            budget.poll()?;
            if !builder.references.contains_key(&prefix) {
                budget.reserve(256)?;
            }
            // Transfer the already owned raw NodeKey handle. No new Arc
            // reference is cloned here, so the raw reference is not billed twice.
            builder.reference(prefix, occurrence.population);
        }
        budget.poll()?;
        if !builder.references.is_empty() {
            // The immutable payload entry and the returned strong reference.
            // finish uses the ORIGINAL owner's native Arc constructor.
            budget.reserve(256 + 8)?;
        }
        Ok(builder.finish())
    }

    /// Copy only exact reference facts below this view's actual selected
    /// prefix, with typed paths relative to that prefix. References follow
    /// their original prefix-arena append order: native admission enters that
    /// arena in value-walk order. No lexical field sorting, numeric index
    /// normalization, membership join or Value reconstruction occurs here.
    ///
    /// The caller already retains the source backing/native keys. This call
    /// admits its new reference list, path slots, owned field text and shallow
    /// population-key references before copying or growing them. An unavailable
    /// marker is returned allocation-free before any partial reference list is
    /// materialized; it is not evidence that an unrelated lazy read is blocked.
    /// A consumer must preserve the original metadata until native read demand
    /// determines availability, never turn this error into an eager item refusal.
    ///
    /// # Errors
    /// The first caller/native storage refusal, original typed unavailability,
    /// or invalid private ancestry. No partially copied list is returned.
    pub fn try_selected_occurrences(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<ReferenceOccurrence>, ReferenceOriginProjectionError> {
        let budget = &mut OriginAdmission::new(bounds, storage)?;
        budget.poll()?;
        if let Some(collection) = self.blocked {
            return Err(ReferenceOriginProjectionError::Unavailable {
                collection,
                prefix: self.prefix,
            });
        }
        let Some(backing) = &self.backing else {
            return Ok(Vec::new());
        };
        validate(backing, self.prefix, budget)?;

        // Check actual affected subtrees before allocating any output. An
        // unavailable sibling outside this selection has no bearing on it.
        budget.poll()?;
        for (&prefix, &collection) in &backing.unavailable {
            if relative_depth(backing, self.prefix, prefix, budget)?.is_some() {
                return Err(ReferenceOriginProjectionError::Unavailable { collection, prefix });
            }
        }

        let mut count = 0_usize;
        budget.poll()?;
        for &prefix in backing.references.keys() {
            if relative_depth(backing, self.prefix, prefix, budget)?.is_some() {
                count = count
                    .checked_add(1)
                    .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
            }
        }
        let mut references = reserve::<ReferenceOccurrence>(budget, count)?;
        budget.poll()?;
        for (&prefix, population) in &backing.references {
            let Some(depth) = relative_depth(backing, self.prefix, prefix, budget)? else {
                continue;
            };
            let path = copy_path(backing, self.prefix, prefix, depth, budget)?;
            // Native NodeKey::clone is shallow. The source/retention owner
            // already funds its payload; this output owes its new reference.
            budget.reserve(8)?;
            references.push(ReferenceOccurrence {
                path,
                population: population.clone(),
            });
        }
        Ok(references)
    }
}

impl ReferenceOriginBuilder {
    fn try_enter_with(
        &mut self,
        parent: ReferenceOriginPrefix,
        step: PathStep,
        budget: &mut OriginAdmission<'_>,
    ) -> Result<ReferenceOriginPrefix, ReferenceOriginProjectionError> {
        budget.poll()?;
        if let Some(prefix) = self.child(parent, &step) {
            return Ok(prefix);
        }
        let next = self
            .prefixes
            .len()
            .checked_add(1)
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
        let requested = next
            .checked_mul(size_of::<OriginPrefix>())
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
        budget.reserve(size_of::<OriginPrefix>())?;
        self.prefixes
            .try_reserve_exact(1)
            .map_err(|_| ReferenceOriginProjectionError::Allocation { requested })?;
        let prefix = ReferenceOriginPrefix(next);
        match &step {
            PathStep::Field(name) => {
                if !self.fields.contains_key(&parent) {
                    budget.reserve(256)?;
                }
                budget.reserve(256)?;
                let indexed = copy_text(name, budget)?;
                self.fields
                    .entry(parent)
                    .or_default()
                    .insert(indexed, prefix);
            }
            PathStep::OptionValue => {
                budget.reserve(256)?;
                self.options.insert(parent, prefix);
            }
            PathStep::Index(index) => {
                if !self.indices.contains_key(&parent) {
                    budget.reserve(256)?;
                }
                budget.reserve(256)?;
                self.indices
                    .entry(parent)
                    .or_default()
                    .insert(*index, prefix);
            }
        }
        self.prefixes.push(OriginPrefix { parent, step });
        Ok(prefix)
    }
}

fn validate(
    backing: &ReferenceOriginBuilder,
    prefix: ReferenceOriginPrefix,
    budget: &mut OriginAdmission<'_>,
) -> Result<(), ReferenceOriginProjectionError> {
    budget.poll()?;
    if prefix.0 != 0 {
        let Some(node) = backing.prefixes.get(prefix.0 - 1) else {
            return Err(ReferenceOriginProjectionError::InvalidPrefix { prefix });
        };
        if node.parent.0 >= prefix.0 {
            return Err(ReferenceOriginProjectionError::InvalidPrefix { prefix });
        }
    }
    Ok(())
}

fn relative_depth(
    backing: &ReferenceOriginBuilder,
    selected: ReferenceOriginPrefix,
    mut prefix: ReferenceOriginPrefix,
    budget: &mut OriginAdmission<'_>,
) -> Result<Option<usize>, ReferenceOriginProjectionError> {
    let mut depth = 0_usize;
    loop {
        budget.poll()?;
        if prefix == selected {
            return Ok(Some(depth));
        }
        if prefix.0 == 0 {
            return Ok(None);
        }
        let Some(node) = backing.prefixes.get(prefix.0 - 1) else {
            return Err(ReferenceOriginProjectionError::InvalidPrefix { prefix });
        };
        if node.parent.0 >= prefix.0 {
            return Err(ReferenceOriginProjectionError::InvalidPrefix { prefix });
        }
        prefix = node.parent;
        depth = depth
            .checked_add(1)
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
    }
}

fn copy_path(
    backing: &ReferenceOriginBuilder,
    selected: ReferenceOriginPrefix,
    mut prefix: ReferenceOriginPrefix,
    depth: usize,
    budget: &mut OriginAdmission<'_>,
) -> Result<Vec<PathStep>, ReferenceOriginProjectionError> {
    let mut path = reserve::<PathStep>(budget, depth)?;
    while prefix != selected {
        budget.poll()?;
        // relative_depth proved this exact immutable chain before allocation.
        let Some(index) = prefix.0.checked_sub(1) else {
            return Err(ReferenceOriginProjectionError::InvalidPrefix { prefix });
        };
        let Some(node) = backing.prefixes.get(index) else {
            return Err(ReferenceOriginProjectionError::InvalidPrefix { prefix });
        };
        let step = match &node.step {
            PathStep::Field(name) => PathStep::Field(copy_text(name, budget)?),
            PathStep::OptionValue => PathStep::OptionValue,
            PathStep::Index(index) => PathStep::Index(*index),
        };
        path.push(step);
        prefix = node.parent;
    }
    budget.poll()?;
    path.reverse();
    Ok(path)
}

pub(super) fn copy_text(
    text: &str,
    budget: &mut OriginAdmission<'_>,
) -> Result<String, ReferenceOriginProjectionError> {
    budget.poll()?;
    budget.reserve(text.len())?;
    let mut copied = String::new();
    copied.try_reserve_exact(text.len()).map_err(|_| {
        ReferenceOriginProjectionError::Allocation {
            requested: text.len(),
        }
    })?;
    copied.push_str(text);
    Ok(copied)
}

fn reserve<T>(
    budget: &mut OriginAdmission<'_>,
    len: usize,
) -> Result<Vec<T>, ReferenceOriginProjectionError> {
    let requested = len
        .checked_mul(size_of::<T>())
        .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
    let mut values = Vec::new();
    if len != 0 {
        budget.reserve(requested)?;
        values
            .try_reserve_exact(len)
            .map_err(|_| ReferenceOriginProjectionError::Allocation { requested })?;
    }
    Ok(values)
}

#[cfg(test)]
mod tests {
    use filament_exact::{CancelCause, NodeKey, PathSegment, StorageClass};
    use fsl_semantics_value::test_context::{context, node_key};
    use ix_trace_rs::trace;

    use super::*;

    /// Test bounds and a workspace owner of `bound` live bytes.
    fn owner(bound: u64) -> (Bounds, StorageBudget) {
        let (bounds, _) = context();
        (bounds, StorageBudget::new(StorageClass::Workspace, bound))
    }

    fn workspace_limit(bound: u64, requested: u64) -> ReferenceOriginProjectionError {
        ReferenceOriginProjectionError::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Workspace,
            bound,
            requested: Needed::Exact(requested),
        }))
    }

    fn population(name: &str) -> NodeKey {
        node_key(
            "native-origin-copy",
            vec![PathSegment::Text(name.into())],
            2,
        )
        .expect("supplied original population identity")
    }

    fn scalar(population: &NodeKey) -> ReferenceOrigins {
        ReferenceOrigins::from_occurrences(vec![ReferenceOccurrence {
            path: Vec::new(),
            population: population.clone(),
        }])
    }

    /// Explicit native metadata construction qualifies copying, not a source
    /// observation's authentication or an H producer's population authority.
    #[trace("FR-226-AC-13")]
    #[test]
    fn copies_only_selected_relative_typed_paths_in_original_append_order() {
        let first = population("first");
        let second = population("second");
        let mut builder = ReferenceOriginBuilder::default();
        let z = builder.enter(builder.root(), PathStep::Field("z".into()));
        let option = builder.enter(z, PathStep::OptionValue);
        let element = builder.enter(option, PathStep::Index(7));
        builder.reference(element, first.clone());
        let a = builder.enter(builder.root(), PathStep::Field("a".into()));
        builder.reference(a, second.clone());
        let original = builder.finish();
        let (bounds, storage) = owner(100_000);
        let all = original
            .try_selected_occurrences(&bounds, &storage)
            .expect("admitted exact facts");
        assert_eq!(
            all,
            vec![
                ReferenceOccurrence {
                    path: vec![
                        PathStep::Field("z".into()),
                        PathStep::OptionValue,
                        PathStep::Index(7)
                    ],
                    population: first.clone()
                },
                ReferenceOccurrence {
                    path: vec![PathStep::Field("a".into())],
                    population: second
                },
            ],
            "recorded native admission order is preserved, not lexical field order"
        );
        assert_eq!(
            all[0].population.package().as_ptr(),
            first.package().as_ptr(),
            "population output is a shallow reference to the actual key"
        );
        let selected = original.select(&PathStep::Field("z".into()));
        let copied = selected
            .try_selected_occurrences(&bounds, &storage)
            .expect("relative facts");
        assert_eq!(
            copied,
            vec![ReferenceOccurrence {
                path: vec![PathStep::OptionValue, PathStep::Index(7)],
                population: first,
            }]
        );
        assert!(original
            .select(&PathStep::Field("missing".into()))
            .try_selected_occurrences(&bounds, &storage)
            .expect("empty supplied metadata")
            .is_empty());
        assert_eq!(original.occurrence_count(), 2);
        assert_eq!(storage.live(), 0, "the copy's workspace is released");
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn unavailable_sibling_does_not_block_a_known_selection_or_become_empty_facts() {
        let key = population("known");
        let mut builder = ReferenceOriginBuilder::default();
        let known = builder.enter(builder.root(), PathStep::Field("known".into()));
        builder.reference(known, key.clone());
        let blocked = builder.enter(builder.root(), PathStep::Field("blocked".into()));
        builder.unavailable(blocked, CollectionKind::Set);
        let original = builder.finish();
        // No storage at all: the marker is found before any output allocation.
        let (bounds, empty) = owner(0);
        assert_eq!(
            original.try_selected_occurrences(&bounds, &empty),
            Err(ReferenceOriginProjectionError::Unavailable {
                collection: CollectionKind::Set,
                prefix: blocked
            })
        );
        let (bounds, storage) = owner(100_000);
        assert_eq!(
            original
                .select(&PathStep::Field("known".into()))
                .try_selected_occurrences(&bounds, &storage)
                .expect("unrelated lazy subtree"),
            vec![ReferenceOccurrence {
                path: Vec::new(),
                population: key
            }]
        );
        let blocked_view = original.select(&PathStep::Field("blocked".into()));
        assert_eq!(
            blocked_view.try_selected_occurrences(&bounds, &storage),
            Err(ReferenceOriginProjectionError::Unavailable {
                collection: CollectionKind::Set,
                prefix: blocked
            })
        );
        assert_eq!(
            blocked_view.unavailable_selection(),
            Some(CollectionKind::Set)
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn scalar_copy_has_exact_list_reference_storage_bound() {
        let key = population("scalar");
        let original = scalar(&key);
        // Exactly one output record and one new shallow native-key reference;
        // the scalar occurrence has no relative path or owned text to copy.
        let record = u64::try_from(size_of::<ReferenceOccurrence>()).expect("record size");
        let exact = record + 8;
        for bound in [0, exact - 1, exact, exact + 1] {
            let (bounds, storage) = owner(bound);
            let result = original.try_selected_occurrences(&bounds, &storage);
            if bound >= exact {
                assert_eq!(
                    result.expect("exact admitted output"),
                    vec![ReferenceOccurrence {
                        path: Vec::new(),
                        population: key.clone()
                    }]
                );
            } else {
                let requested = if bound < record { record } else { exact };
                assert_eq!(result, Err(workspace_limit(bound, requested)));
            }
            assert_eq!(storage.live(), 0);
            assert_eq!(original.population(), Some(&key));
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn cancellation_and_invalid_foreign_prefixes_do_not_become_guessed_paths() {
        let key = population("scalar");
        let original = scalar(&key);
        let (bounds, storage) = owner(4096);
        bounds.cancel().cancel(CancelCause::Requested);
        assert_eq!(
            original.try_selected_occurrences(&bounds, &storage),
            Err(ReferenceOriginProjectionError::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        );
        assert_eq!(storage.live(), 0);

        let mut other = ReferenceOriginBuilder::default();
        let foreign = other.enter(other.root(), PathStep::OptionValue);
        let mut malformed = ReferenceOriginBuilder::default();
        let actual = malformed.enter(foreign, PathStep::OptionValue);
        malformed.reference(actual, key);
        let malformed = malformed.finish();
        let (bounds, storage) = owner(4096);
        assert_eq!(
            malformed.try_selected_occurrences(&bounds, &storage),
            Err(ReferenceOriginProjectionError::InvalidPrefix { prefix: actual })
        );
        assert_eq!(storage.live(), 0);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_budgeted_constructor_preserves_prefix_reuse_and_original_paths() {
        let first = population("first");
        let second = population("second");
        let field = "native-field".repeat(16);
        let supplied = vec![
            ReferenceOccurrence {
                path: vec![
                    PathStep::Field(field.clone()),
                    PathStep::OptionValue,
                    PathStep::Index(0),
                ],
                population: first.clone(),
            },
            ReferenceOccurrence {
                path: vec![
                    PathStep::Field(field.clone()),
                    PathStep::OptionValue,
                    PathStep::Index(1),
                ],
                population: second.clone(),
            },
        ];
        let ordinary = ReferenceOrigins::from_occurrences(supplied.clone());
        let (bounds, storage) = owner(100_000);
        let constructed =
            ReferenceOrigins::try_from_occurrences_with(supplied.clone(), &bounds, &storage)
                .expect("admitted original native builder");
        assert_eq!(
            constructed.prefix_count(),
            4,
            "shared ancestors are not duplicated"
        );
        assert_eq!(constructed.prefix_count(), ordinary.prefix_count());
        assert_eq!(
            constructed
                .try_selected_occurrences(&bounds, &storage)
                .expect("exact constructed facts"),
            supplied
        );
        assert_eq!(
            constructed.population_at_path(&[
                PathStep::Field(field),
                PathStep::OptionValue,
                PathStep::Index(1)
            ]),
            Some(&second)
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn new_scalar_backing_is_admitted_before_native_entry_and_arc_creation() {
        // One new map entry256, immutable backing256 and output Arc8. The
        // already owned raw native-key handle MOVES; it is not cloned.
        let exact = 256 + 256 + 8;
        let key = population("scalar");
        for bound in [0, exact - 1, exact, exact + 1] {
            let (bounds, storage) = owner(bound);
            let result = ReferenceOrigins::try_from_occurrences_with(
                vec![ReferenceOccurrence {
                    path: Vec::new(),
                    population: key.clone(),
                }],
                &bounds,
                &storage,
            );
            if bound >= exact {
                assert_eq!(
                    result.expect("exact admitted backing").population(),
                    Some(&key)
                );
            } else {
                let requested = if bound < 256 { 256 } else { exact };
                assert_eq!(result.err(), Some(workspace_limit(bound, requested)));
            }
            assert_eq!(storage.live(), 0);
        }
        let (bounds, storage) = owner(0);
        assert!(
            ReferenceOrigins::try_from_occurrences_with(Vec::new(), &bounds, &storage)
                .expect("no backing allocation owed")
                .is_empty()
        );
    }
}
