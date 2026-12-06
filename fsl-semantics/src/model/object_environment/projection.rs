// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission-funded copies of actual selected native reference occurrences.

use std::mem::size_of;

use filament_exact::{CollectionKind, IntegerDecimalBudget};
use filament_semantic_value::admission::PathStep;

use super::{
    OriginPrefix, ReferenceOccurrence, ReferenceOriginBuilder, ReferenceOriginPrefix,
    ReferenceOrigins,
};

/// Why original reference occurrences could not be copied. Caller admission
/// keeps its original typed work/storage/cancellation cause when Denied is
/// returned; this operation creates neither a budget nor a replacement cause.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReferenceOriginProjectionError {
    /// The caller refused work or storage before the denied operation.
    #[error("reference-origin copying denied by caller admission")]
    Denied,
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
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<Self, ReferenceOriginProjectionError> {
        items(budget, references.len())?;
        let mut builder = ReferenceOriginBuilder::default();
        for occurrence in references {
            let mut prefix = builder.root();
            items(budget, occurrence.path.len())?;
            for step in occurrence.path {
                prefix = builder.try_enter_with(prefix, step, budget)?;
            }
            // Scalar-key tree comparison/insert is bounded by two complete
            // linear scans. Admit it before even checking the existing key.
            let work_units = u64::try_from(builder.references.len())
                .ok()
                .and_then(|n| n.checked_add(1))
                .and_then(|n| n.checked_mul(2))
                .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
            work(budget, work_units)?;
            if !builder.references.contains_key(&prefix) {
                budget
                    .reserve(256)
                    .map_err(|_| ReferenceOriginProjectionError::Denied)?;
            }
            // Transfer the already owned raw NodeKey handle. No new Arc
            // reference is cloned here, so the raw reference is not billed twice.
            builder.reference(prefix, occurrence.population);
        }
        work(budget, 1)?;
        if !builder.references.is_empty() {
            // The immutable payload entry and the returned strong reference.
            // finish uses the ORIGINAL owner's native Arc constructor.
            budget
                .reserve(256 + 8)
                .map_err(|_| ReferenceOriginProjectionError::Denied)?;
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
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<Vec<ReferenceOccurrence>, ReferenceOriginProjectionError> {
        work(budget, 1)?;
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
        items(budget, backing.unavailable.len())?;
        for (&prefix, &collection) in &backing.unavailable {
            if relative_depth(backing, self.prefix, prefix, budget)?.is_some() {
                return Err(ReferenceOriginProjectionError::Unavailable { collection, prefix });
            }
        }

        let mut count = 0_usize;
        items(budget, backing.references.len())?;
        for &prefix in backing.references.keys() {
            if relative_depth(backing, self.prefix, prefix, budget)?.is_some() {
                count = count
                    .checked_add(1)
                    .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
            }
        }
        let mut references = reserve::<ReferenceOccurrence>(budget, count)?;
        items(budget, backing.references.len())?;
        for (&prefix, population) in &backing.references {
            let Some(depth) = relative_depth(backing, self.prefix, prefix, budget)? else {
                continue;
            };
            let path = copy_path(backing, self.prefix, prefix, depth, budget)?;
            // Native NodeKey::clone is shallow. The source/retention owner
            // already funds its payload; this output owes its new reference.
            budget
                .reserve(8)
                .map_err(|_| ReferenceOriginProjectionError::Denied)?;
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
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<ReferenceOriginPrefix, ReferenceOriginProjectionError> {
        let text_units = match &step {
            PathStep::Field(name) => name.len().checked_add(1),
            PathStep::OptionValue | PathStep::Index(_) => Some(1),
        }
        .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
        // At most eight outer/inner key lookups/inserts below; each tree has
        // <=prefix_count+1 comparisons in a linear upper bound. A field-key
        // comparison visits <=new_name.len()+1 bytes. No native map operation
        // runs before this work admission, including the reuse lookup.
        let units = self
            .prefixes
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(text_units))
            .and_then(|n| n.checked_mul(8))
            .and_then(|n| u64::try_from(n).ok())
            .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
        work(budget, units)?;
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
        budget
            .reserve(size_of::<OriginPrefix>())
            .map_err(|_| ReferenceOriginProjectionError::Denied)?;
        self.prefixes
            .try_reserve_exact(1)
            .map_err(|_| ReferenceOriginProjectionError::Allocation { requested })?;
        let prefix = ReferenceOriginPrefix(next);
        match &step {
            PathStep::Field(name) => {
                if !self.fields.contains_key(&parent) {
                    budget
                        .reserve(256)
                        .map_err(|_| ReferenceOriginProjectionError::Denied)?;
                }
                budget
                    .reserve(256)
                    .map_err(|_| ReferenceOriginProjectionError::Denied)?;
                let indexed = copy_text(name, budget)?;
                self.fields
                    .entry(parent)
                    .or_default()
                    .insert(indexed, prefix);
            }
            PathStep::OptionValue => {
                budget
                    .reserve(256)
                    .map_err(|_| ReferenceOriginProjectionError::Denied)?;
                self.options.insert(parent, prefix);
            }
            PathStep::Index(index) => {
                if !self.indices.contains_key(&parent) {
                    budget
                        .reserve(256)
                        .map_err(|_| ReferenceOriginProjectionError::Denied)?;
                }
                budget
                    .reserve(256)
                    .map_err(|_| ReferenceOriginProjectionError::Denied)?;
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
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<(), ReferenceOriginProjectionError> {
    work(budget, 1)?;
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
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<Option<usize>, ReferenceOriginProjectionError> {
    let mut depth = 0_usize;
    loop {
        work(budget, 1)?;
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
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<Vec<PathStep>, ReferenceOriginProjectionError> {
    let mut path = reserve::<PathStep>(budget, depth)?;
    while prefix != selected {
        work(budget, 1)?;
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
    items(budget, path.len())?;
    path.reverse();
    Ok(path)
}

pub(super) fn copy_text(
    text: &str,
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<String, ReferenceOriginProjectionError> {
    items(budget, text.len())?;
    budget
        .reserve(text.len())
        .map_err(|_| ReferenceOriginProjectionError::Denied)?;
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
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    len: usize,
) -> Result<Vec<T>, ReferenceOriginProjectionError> {
    let requested = len
        .checked_mul(size_of::<T>())
        .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
    let mut values = Vec::new();
    if len != 0 {
        budget
            .reserve(requested)
            .map_err(|_| ReferenceOriginProjectionError::Denied)?;
        values
            .try_reserve_exact(len)
            .map_err(|_| ReferenceOriginProjectionError::Allocation { requested })?;
    }
    Ok(values)
}

pub(super) fn items(
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    len: usize,
) -> Result<(), ReferenceOriginProjectionError> {
    let units = u64::try_from(len)
        .ok()
        .and_then(|n| n.checked_add(1))
        .ok_or(ReferenceOriginProjectionError::SizeOverflow)?;
    work(budget, units)
}

fn work(
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    units: u64,
) -> Result<(), ReferenceOriginProjectionError> {
    budget
        .work(units)
        .map_err(|_| ReferenceOriginProjectionError::Denied)
}
#[cfg(test)]
mod tests {
    use filament_exact::{
        Cancel, CancelCause, Charge, ChargePoint, Integer, LimitKind, NodeKey, PathSegment,
        Reservation, ReservationDenied, ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    use super::*;

    // Borrow the actual owner. The first original cause stays here when the
    // shared native budget trait returns its payload-free Denied marker.
    struct Admission<'owner> {
        owner: &'owner DiagnosticBudget,
        denied: Option<BudgetStop>,
    }

    impl Admission<'_> {
        fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            match result {
                Ok(()) => Ok(()),
                Err(stop) => {
                    if self.denied.is_none() {
                        self.denied = Some(stop);
                    }
                    Err(ReservationDenied)
                }
            }
        }
    }

    impl Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture reservation size")),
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

    fn population(name: &str) -> NodeKey {
        NodeKey::new(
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
        let owner = DiagnosticBudget::new(100_000, limits(100_000), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        let all = original
            .try_selected_occurrences(&mut budget)
            .expect("funded exact facts");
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
            "population output is a funded shallow reference to the actual key"
        );
        let selected = original.select(&PathStep::Field("z".into()));
        let copied = selected
            .try_selected_occurrences(&mut budget)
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
            .try_selected_occurrences(&mut budget)
            .expect("empty supplied metadata")
            .is_empty());
        assert_eq!(original.occurrence_count(), 2);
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
        let owner = DiagnosticBudget::new(100_000, limits(4096), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        let before = owner.usage().retained_bytes;
        assert_eq!(
            original.try_selected_occurrences(&mut budget),
            Err(ReferenceOriginProjectionError::Unavailable {
                collection: CollectionKind::Set,
                prefix: blocked
            })
        );
        assert_eq!(
            owner.usage().retained_bytes,
            before,
            "no partial list/path allocation after discovering the native marker"
        );
        assert_eq!(
            original
                .select(&PathStep::Field("known".into()))
                .try_selected_occurrences(&mut budget)
                .expect("unrelated lazy subtree"),
            vec![ReferenceOccurrence {
                path: Vec::new(),
                population: key
            }]
        );
        let blocked_view = original.select(&PathStep::Field("blocked".into()));
        assert_eq!(
            blocked_view.try_selected_occurrences(&mut budget),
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
    fn scalar_copy_has_exact_zero_and_list_reference_bounds() {
        let key = population("scalar");
        let original = scalar(&key);
        // Exactly one output record and one new shallow native-key reference;
        // the scalar occurrence has no relative path or owned text to copy.
        let exact = u64::try_from(size_of::<ReferenceOccurrence>()).expect("record size") + 8;
        for bound in [0, exact - 1, exact, exact + 1] {
            let request = Cancel::new();
            let _request_polls = request.count_charges();
            let owner = DiagnosticBudget::new(bound, limits(64), &request);
            let mut budget = Admission {
                owner: &owner,
                denied: None,
            };
            let result = original.try_selected_occurrences(&mut budget);
            if bound >= exact {
                assert_eq!(
                    result.expect("exact funded output"),
                    vec![ReferenceOccurrence {
                        path: Vec::new(),
                        population: key.clone()
                    }]
                );
                assert_eq!(owner.usage().retained_bytes, exact);
                assert_eq!(budget.denied, None);
            } else {
                assert_eq!(result, Err(ReferenceOriginProjectionError::Denied));
                assert_eq!(
                    budget.denied,
                    Some(BudgetStop::Limit(LimitExceeded::new(
                        Setting::AnalysisRetainedBytes,
                        bound,
                        if bound == 0 {
                            (exact - 8).into()
                        } else {
                            exact.into()
                        },
                    )))
                );
            }
            assert_eq!(request.charges(), 0);
            assert_eq!(original.population(), Some(&key));
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn owner_denials_and_invalid_foreign_prefixes_do_not_become_guessed_paths() {
        let key = population("scalar");
        let original = scalar(&key);
        let owner = DiagnosticBudget::new(4096, limits(0), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        assert_eq!(
            original.try_selected_occurrences(&mut budget),
            Err(ReferenceOriginProjectionError::Denied)
        );
        assert!(
            matches!(budget.denied, Some(BudgetStop::Accounting(record)) if record.limit_kind == LimitKind::WorkUnits && record.limit == 0 && record.consumed == 0)
        );
        assert_eq!(owner.usage().retained_bytes, 0);

        let request = Cancel::new();
        request.cancel(CancelCause::Requested);
        let owner = DiagnosticBudget::new(4096, limits(64), &request);
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        assert_eq!(
            original.try_selected_occurrences(&mut budget),
            Err(ReferenceOriginProjectionError::Denied)
        );
        assert_eq!(
            budget.denied,
            Some(BudgetStop::Cancelled(CancelCause::Requested))
        );

        let mut other = ReferenceOriginBuilder::default();
        let foreign = other.enter(other.root(), PathStep::OptionValue);
        let mut malformed = ReferenceOriginBuilder::default();
        let actual = malformed.enter(foreign, PathStep::OptionValue);
        malformed.reference(actual, key);
        let malformed = malformed.finish();
        let owner = DiagnosticBudget::new(4096, limits(64), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        assert_eq!(
            malformed.try_selected_occurrences(&mut budget),
            Err(ReferenceOriginProjectionError::InvalidPrefix { prefix: actual })
        );
        assert_eq!(owner.usage().retained_bytes, 0);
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
        let owner = DiagnosticBudget::new(100_000, limits(100_000), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        let constructed =
            ReferenceOrigins::try_from_occurrences_with(supplied.clone(), &mut budget)
                .expect("budgeted original native builder");
        assert_eq!(
            constructed.prefix_count(),
            4,
            "shared ancestors are not duplicated"
        );
        assert_eq!(constructed.prefix_count(), ordinary.prefix_count());
        assert_eq!(
            constructed
                .try_selected_occurrences(&mut budget)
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
        assert_eq!(budget.denied, None);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn new_scalar_backing_is_funded_before_native_entry_and_arc_creation() {
        // One new map entry256, immutable backing256 and output Arc8. The
        // already owned raw native-key handle MOVES; it is not cloned/billed.
        let exact = 256 + 256 + 8;
        let key = population("scalar");
        for bound in [0, exact - 1, exact, exact + 1] {
            let owner = DiagnosticBudget::new(bound, limits(64), &Cancel::new());
            let mut budget = Admission {
                owner: &owner,
                denied: None,
            };
            let result = ReferenceOrigins::try_from_occurrences_with(
                vec![ReferenceOccurrence {
                    path: Vec::new(),
                    population: key.clone(),
                }],
                &mut budget,
            );
            if bound >= exact {
                assert_eq!(
                    result.expect("exact funded backing").population(),
                    Some(&key)
                );
                assert_eq!(owner.usage().retained_bytes, exact);
            } else {
                assert!(matches!(
                    result,
                    Err(ReferenceOriginProjectionError::Denied)
                ));
                assert_eq!(
                    budget.denied,
                    Some(BudgetStop::Limit(LimitExceeded::new(
                        Setting::AnalysisRetainedBytes,
                        bound,
                        if bound == 0 { 256 } else { u128::from(exact) },
                    )))
                );
            }
        }
        let owner = DiagnosticBudget::new(0, limits(64), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        assert!(
            ReferenceOrigins::try_from_occurrences_with(Vec::new(), &mut budget)
                .expect("no backing allocation owed")
                .is_empty()
        );
        assert_eq!(owner.usage().retained_bytes, 0);
    }
}
