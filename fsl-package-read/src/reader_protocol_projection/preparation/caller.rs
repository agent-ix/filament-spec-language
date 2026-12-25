// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the actual preparation owner without storing another allowance.

use ix_trace_rs::implements;

use std::cell::RefCell;

use crate::input_preparation::InputPreparation;
use crate::wire_id::{WireGraph, WireGraphPreparationError};
use filament_contract_model::{CheckedNodeId, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, EffectiveId, NodeKey, Stop, StorageBudget, UnitId, ValueType};
use fsl_foundation::budget::DiagnosticBudget;

use crate::bare_slot::BareProtocolPreparationError;

use super::id_order::{Budgeted, NodeOrders};

mod input;
pub(crate) use input::with_input;

/// A private unwinding marker. The original error is moved into PreparationCaller,
/// never rendered, cloned, or replaced by this marker at the paid boundary.
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct AdmissionStopped;

/// The original reader borrows this private operation interface. Its concrete
/// implementation owns no allowance or copy receipt: it lends the caller's
/// value bounds, cancellation handle and live storage owner.
/// Keeping the interface borrowed also lets TypeReader use the same owner
/// while the enclosing builder retains its work lists.
pub trait ReaderProvision {
    /// The caller's value bounds and cancellation handle.
    fn bounds(&self) -> &Bounds;
    /// The caller's live storage owner.
    fn storage_budget(&self) -> &StorageBudget;
    fn take_failure(&self) -> Option<BareProtocolPreparationError>;
    #[implements("FR-226-AC-13")]
    fn stopped(&self) -> BareProtocolPreparationError {
        self.take_failure().unwrap_or_else(|| {
            fsl_foundation::budget::DiagnosticStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-package-preparation",
                    "an-admission-marker-retains-its-original-cause",
                ),
            )
            .into()
        })
    }
    fn fail(&self, original: BareProtocolPreparationError) -> AdmissionStopped;
    /// Record the caller's original stop and unwind.
    #[implements("FR-226-AC-13")]
    fn stop(&self, original: Stop) -> AdmissionStopped {
        self.fail(WireGraphPreparationError::from(original).into())
    }
    /// Observe cancellation before the next step of a native allocation.
    fn permit_allocation(&self, requested: usize) -> Result<(), AdmissionStopped>;
    /// Observe cancellation before the next traversal step.
    fn work(&self, units: usize) -> Result<(), AdmissionStopped>;
    /// Reserve `bytes` of retained storage from the caller's live owner.
    fn storage(&self, bytes: usize) -> Result<(), AdmissionStopped>;
    fn allocation(
        &self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), AdmissionStopped>;
    fn overflow(&self) -> AdmissionStopped;
    fn text(&self, original: &str) -> Result<String, AdmissionStopped>;
    fn equality_refusal(
        &self,
        index: &super::super::WireIndex<'_>,
        root: &CheckedNodeId,
    ) -> Result<Option<crate::equality_file::EqualityWitnessRefusal>, AdmissionStopped>;
    fn integer_u64(&self, value: &filament_exact::Integer)
        -> Result<Option<u64>, AdmissionStopped>;
    fn declaration_index(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        node: &CheckedNodeId,
        form: &str,
    ) -> Result<Option<usize>, AdmissionStopped>;
    fn parse_integer(
        &self,
        text: &str,
    ) -> Result<Option<filament_exact::Integer>, AdmissionStopped>;
    fn literal_read<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, AdmissionStopped>;
    fn literal_value(
        &self,
        value: filament_contract_model::CheckedLiteralValue<'_>,
        type_id: &CheckedNodeId,
        index: &super::super::WireIndex<'_>,
    ) -> Result<Option<filament_exact::Value>, AdmissionStopped>;
    fn check(&self) -> Result<(), AdmissionStopped>;
    fn structural_key<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'a CheckedNodeId>, AdmissionStopped>;
    fn object_fields<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelObjectFields<'a>, AdmissionStopped>;
    fn record_fields<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelRecordFields<'a>, AdmissionStopped>;
    fn member_type<'a>(
        &self,
        reader: filament_contract_model::CheckedMemberTypeReader<'a>,
    ) -> Result<filament_contract_model::CheckedMemberTypeView<'a>, AdmissionStopped>;
    fn node_kind(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<filament_contract_model::CheckedNodeKind>, AdmissionStopped>;
    fn references<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Vec<&'a CheckedNodeId>, AdmissionStopped>;
    fn binders<'a>(
        &self,
        admitted: &'a filament_contract_model::CheckedPackageV2,
        scope: &filament_contract_model::CheckedTerm,
        name: Option<&str>,
    ) -> Result<Vec<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped>;
    /// The node `id` names in `package`.
    fn node<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped>;
    fn copy_id(&self, id: &CheckedNodeId) -> Result<CheckedNodeId, AdmissionStopped>;
    fn compare_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, AdmissionStopped>;
    fn key(&self, graph: &WireGraph, id: &CheckedNodeId) -> Result<NodeKey, AdmissionStopped>;
    fn compare_keys(
        &self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, AdmissionStopped>;
    fn admit_key_index(&self, key: &NodeKey, entries: usize) -> Result<(), AdmissionStopped>;
    fn retain_key_input(&self, key: &NodeKey) -> Result<(), AdmissionStopped>;
    fn admit_key_copy(&self, key: &NodeKey) -> Result<(), AdmissionStopped>;
    fn copy_key(&self, key: &NodeKey) -> Result<NodeKey, AdmissionStopped>;
    fn effective_equal(
        &self,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, AdmissionStopped>;
    fn copy_effective(&self, identity: &EffectiveId) -> Result<EffectiveId, AdmissionStopped>;
    fn admit_unit_copy(&self, unit: &UnitId) -> Result<(), AdmissionStopped>;
    fn admit_integer_copy(&self, value: &filament_exact::Integer) -> Result<(), AdmissionStopped>;
    fn copy_unit(&self, unit: &UnitId) -> Result<UnitId, AdmissionStopped>;
    fn construct_type_input(
        &self,
        build: &mut dyn FnMut() -> Result<ValueType, Stop>,
    ) -> Result<ValueType, AdmissionStopped>;
    fn admit_type_copy(&self, value: &ValueType) -> Result<(), AdmissionStopped>;
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, AdmissionStopped>;
}

/// The coordinate a diagnostic or paid reader preparation charges.
pub(crate) fn reader_locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "reader_preparation",
    }
}

/// A loan of the actual invocation's bounds, cancellation handle and live
/// storage owner. Diagnostic callers lend their diagnostic grant; native model
/// readers lend their input preparation's owner. RefCell permits original
/// read-only lookup methods to reserve their copies without mutating
/// semantic reader state. Reserved bytes return to the owner when it drops.
pub struct PreparationCaller<'a> {
    preparation: RefCell<InputPreparation<'a>>,
    failure: RefCell<Option<BareProtocolPreparationError>>,
    nodes: NodeOrders,
}

impl<'a> PreparationCaller<'a> {
    /// Borrow a diagnostic grant's bounds and workspace owner.
    #[implements("FR-226-AC-13")]
    pub fn new(budget: &'a DiagnosticBudget) -> Self {
        Self::borrowing(budget.bounds(), budget.workspace())
    }

    /// Borrow the caller's original bounds and live storage owner.
    #[implements("FR-226-AC-13")]
    pub fn borrowing(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self {
            preparation: RefCell::new(InputPreparation::new(bounds, storage, reader_locus())),
            failure: RefCell::new(None),
            nodes: NodeOrders::default(),
        }
    }
}

impl<'a> PreparationCaller<'a> {
    #[implements("FR-226-AC-13")]
    pub fn take_failure(&self) -> Option<BareProtocolPreparationError> {
        self.failure.borrow_mut().take()
    }

    #[implements("FR-226-AC-13")]
    pub(crate) fn admitted<T>(
        &self,
        run: impl FnOnce(&mut InputPreparation<'a>) -> Result<T, BareProtocolPreparationError>,
    ) -> Result<T, AdmissionStopped> {
        // A failed Option-returning lookup may unwind through an existing
        // semantic helper. No later copy, comparison or growth is permitted
        // before the paid entry moves the original failure out of this slot.
        if self.failure.borrow().is_some() {
            return Err(AdmissionStopped);
        }
        let result = run(&mut self.preparation.borrow_mut());
        match result {
            Ok(value) => Ok(value),
            Err(original) => {
                *self.failure.borrow_mut() = Some(original);
                Err(AdmissionStopped)
            }
        }
    }

    #[implements("FR-226-AC-13")]
    fn stopped_with<T>(&self, result: Result<T, Stop>) -> Result<T, AdmissionStopped> {
        result.map_err(|stop| ReaderProvision::stop(self, stop))
    }
}

impl ReaderProvision for PreparationCaller<'_> {
    fn bounds(&self) -> &Bounds {
        // The loan's bounds outlive every borrow of this caller.
        let preparation = self.preparation.borrow();
        preparation.bounds()
    }
    fn storage_budget(&self) -> &StorageBudget {
        let preparation = self.preparation.borrow();
        preparation.storage_owner()
    }
    #[implements("FR-226-AC-13")]
    fn take_failure(&self) -> Option<BareProtocolPreparationError> {
        PreparationCaller::take_failure(self)
    }

    #[implements("FR-226-AC-13")]
    fn fail(&self, original: BareProtocolPreparationError) -> AdmissionStopped {
        let mut failure = self.failure.borrow_mut();
        if failure.is_none() {
            *failure = Some(original);
        }
        AdmissionStopped
    }
    #[implements("FR-226-AC-13")]
    fn permit_allocation(&self, _requested: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|preparation| Ok(preparation.poll().map_err(WireGraphPreparationError::from)?))
    }
    #[implements("FR-226-AC-13")]
    fn work(&self, _units: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|preparation| Ok(preparation.poll().map_err(WireGraphPreparationError::from)?))
    }
    #[implements("FR-226-AC-13")]
    fn storage(&self, bytes: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(preparation
                .reserve_bytes(bytes as u128)
                .map_err(WireGraphPreparationError::from)?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn allocation(
        &self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), AdmissionStopped> {
        self.admitted(|_| Ok(result.map_err(WireGraphPreparationError::Allocation)?))
    }
    #[implements("FR-226-AC-13")]
    fn overflow(&self) -> AdmissionStopped {
        self.admitted::<()>(|_| Err(WireGraphPreparationError::SizeOverflow.into()))
            .expect_err("the original size error is stored")
    }
    #[implements("FR-226-AC-13")]
    fn text(&self, original: &str) -> Result<String, AdmissionStopped> {
        self.storage(original.len())?;
        let mut copied = String::new();
        self.allocation(copied.try_reserve_exact(original.len()))?;
        copied.push_str(original);
        Ok(copied)
    }
    #[implements("FR-226-AC-13")]
    fn equality_refusal(
        &self,
        index: &super::super::WireIndex<'_>,
        root: &CheckedNodeId,
    ) -> Result<Option<crate::equality_file::EqualityWitnessRefusal>, AdmissionStopped> {
        self.admitted(|preparation| {
            let bounds = preparation.bounds();
            let storage = preparation.storage_owner();
            Ok(index.equality_refusal_with(root, preparation, &self.nodes, bounds, storage)?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn integer_u64(
        &self,
        value: &filament_exact::Integer,
    ) -> Result<Option<u64>, AdmissionStopped> {
        self.work(1)?;
        if value.is_negative() || value.magnitude_bits() > u64::from(u64::BITS) {
            return Ok(None);
        }
        // Exact's canonical Integer constructors store every value in this
        // range inline, so the native conversion allocates nothing.
        Ok(value.to_u64())
    }
    #[implements("FR-226-AC-13")]
    fn declaration_index(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        node: &CheckedNodeId,
        form: &str,
    ) -> Result<Option<usize>, AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(crate::bare_term::declaration_index_with(
                package,
                node,
                form,
                preparation,
            )?)
        })
    }
    #[implements("FR-226-AC-13")]
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn parse_integer(
        &self,
        text: &str,
    ) -> Result<Option<filament_exact::Integer>, AdmissionStopped> {
        parse_integer(self, text)
    }
    #[implements("FR-226-AC-13")]
    fn literal_read<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, AdmissionStopped> {
        literal_read(self, term)
    }
    #[implements("FR-226-AC-13")]
    fn check(&self) -> Result<(), AdmissionStopped> {
        if self.failure.borrow().is_some() {
            Err(AdmissionStopped)
        } else {
            Ok(())
        }
    }
    #[implements("FR-226-AC-13")]
    fn literal_value(
        &self,
        value: filament_contract_model::CheckedLiteralValue<'_>,
        type_id: &CheckedNodeId,
        index: &super::super::WireIndex<'_>,
    ) -> Result<Option<filament_exact::Value>, AdmissionStopped> {
        self.check()?;
        let result = super::super::literal_value_using(value, type_id, index, Some(self));
        self.check()?;
        match result {
            Some(Ok(value)) => Ok(Some(value)),
            Some(Err(stop)) => Err(ReaderProvision::stop(self, stop)),
            None => Ok(None),
        }
    }
    #[implements("FR-226-AC-13")]
    fn structural_key<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'a CheckedNodeId>, AdmissionStopped> {
        structural_key(self, package, id)
    }
    #[implements("FR-226-AC-13")]
    fn object_fields<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelObjectFields<'a>, AdmissionStopped>
    {
        package
            .model_object_fields_with_budget(id, &mut super::body::Traversal(self), field_locus("reader_object_fields"))
            .map_err(|original| field_error(self, original))
    }
    #[implements("FR-226-AC-13")]
    fn record_fields<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelRecordFields<'a>, AdmissionStopped>
    {
        package
            .model_record_fields_with_budget(id, &mut super::body::Traversal(self), field_locus("reader_record_fields"))
            .map_err(|original| field_error(self, original))
    }
    #[implements("FR-226-AC-13")]
    fn member_type<'a>(
        &self,
        reader: filament_contract_model::CheckedMemberTypeReader<'a>,
    ) -> Result<filament_contract_model::CheckedMemberTypeView<'a>, AdmissionStopped> {
        member_type(self, reader)
    }
    #[implements("FR-226-AC-13")]
    fn node_kind(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<filament_contract_model::CheckedNodeKind>, AdmissionStopped> {
        node_kind(self, package, id)
    }
    #[implements("FR-226-AC-13")]
    fn references<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Vec<&'a CheckedNodeId>, AdmissionStopped> {
        self.admitted(|preparation| Ok(references_with(term, preparation)?))
    }
    #[implements("FR-226-AC-13")]
    fn binders<'a>(
        &self,
        admitted: &'a filament_contract_model::CheckedPackageV2,
        scope: &filament_contract_model::CheckedTerm,
        name: Option<&str>,
    ) -> Result<Vec<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(binders_with(admitted, scope, name, &self.nodes, preparation)?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn node<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped> {
        self.admitted(|preparation| Ok(self.nodes.node(package, id, &mut Budgeted(preparation))?))
    }
    #[implements("FR-226-AC-13")]
    fn copy_id(&self, id: &CheckedNodeId) -> Result<CheckedNodeId, AdmissionStopped> {
        self.admitted(|preparation| Ok(crate::wire_id::try_clone_node_id_with(id, preparation)?))
    }
    #[implements("FR-226-AC-13")]
    fn compare_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, AdmissionStopped> {
        self.admitted(|preparation| Ok(super::compare_node_ids(left, right, preparation)?))
    }
    #[implements("FR-226-AC-13")]
    fn key(&self, graph: &WireGraph, id: &CheckedNodeId) -> Result<NodeKey, AdmissionStopped> {
        self.admitted(|preparation| Ok(graph.try_key_with(id, preparation)?))
    }
    #[implements("FR-226-AC-13")]
    fn compare_keys(
        &self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(crate::wire_id::compare_node_keys_native(left, right, preparation)
                .map_err(native_wire)?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn admit_key_index(&self, key: &NodeKey, entries: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(crate::wire_id::admit_node_key_comparisons_with(
                key,
                entries,
                preparation,
            )?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn admit_key_copy(&self, key: &NodeKey) -> Result<(), AdmissionStopped> {
        self.retain_key_input(key)?;
        self.storage(std::mem::size_of::<NodeKey>())
    }

    #[implements("FR-226-AC-13")]
    fn retain_key_input(&self, _key: &NodeKey) -> Result<(), AdmissionStopped> {
        // The structural key and its backing remain in the index; a copy
        // shares them.
        self.work(1)
    }
    #[implements("FR-226-AC-13")]
    fn copy_key(&self, key: &NodeKey) -> Result<NodeKey, AdmissionStopped> {
        self.admit_key_copy(key)?;
        Ok(key.clone())
    }
    #[implements("FR-226-AC-13")]
    fn effective_equal(
        &self,
        left: &EffectiveId,
        right: &EffectiveId,
    ) -> Result<bool, AdmissionStopped> {
        // EffectiveId owns a flat chain; derived Eq only reads its slices.
        self.work(1)?;
        Ok(left == right)
    }
    #[implements("FR-226-AC-13")]
    fn copy_effective(&self, identity: &EffectiveId) -> Result<EffectiveId, AdmissionStopped> {
        self.admitted(|preparation| {
            crate::native_row::effective(preparation, reader_locus(), identity)
                .map_err(WireGraphPreparationError::from)?;
            // The copy shares the identity's admitted chain owner.
            Ok(identity.clone())
        })
    }
    #[implements("FR-226-AC-13")]
    fn copy_unit(&self, unit: &UnitId) -> Result<UnitId, AdmissionStopped> {
        self.admit_unit_copy(unit)?;
        // The copy shares the unit's admitted node and term owners.
        Ok(unit.clone())
    }

    #[implements("FR-226-AC-13")]
    fn admit_unit_copy(&self, unit: &UnitId) -> Result<(), AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(crate::native_row::unit(preparation, reader_locus(), unit)
                .map_err(WireGraphPreparationError::from)?)
        })
    }

    #[implements("FR-226-AC-13")]
    fn admit_integer_copy(&self, value: &filament_exact::Integer) -> Result<(), AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(crate::native_row::integer(preparation, reader_locus(), value)
                .map_err(WireGraphPreparationError::from)?)
        })
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn construct_type_input(
        &self,
        build: &mut dyn FnMut() -> Result<ValueType, Stop>,
    ) -> Result<ValueType, AdmissionStopped> {
        self.work(1)?;
        self.stopped_with(build())
    }
    #[implements("FR-226-AC-13")]
    fn admit_type_copy(&self, value: &ValueType) -> Result<(), AdmissionStopped> {
        self.admitted(|preparation| {
            Ok(crate::native_row::value_type(preparation, reader_locus(), value)
                .map_err(WireGraphPreparationError::from)?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, AdmissionStopped> {
        self.check()?;
        self.stopped_with(value.checked_copy(self.bounds(), self.storage_budget()))
    }
}

/// Parse canonical integer text under the caller's bounds and storage owner.
/// A non-canonical spelling is no projection.
#[implements("FR-226-AC-13")]
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn parse_integer(
    caller: &dyn ReaderProvision,
    text: &str,
) -> Result<Option<filament_exact::Integer>, AdmissionStopped> {
    caller.check()?;
    match filament_exact::Integer::parse_canonical(text, caller.bounds(), caller.storage_budget()) {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(filament_exact::SemanticStop::IntegerSpelling)) => Ok(None),
        Err(stop) => Err(caller.stop(stop)),
    }
}

fn field_locus(form: &'static str) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form,
    }
}

/// Read a literal term under the caller's bounds and storage owner.
#[implements("FR-226-AC-13")]
pub(super) fn literal_read<'a>(
    caller: &dyn ReaderProvision,
    term: &'a filament_contract_model::CheckedTerm,
) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, AdmissionStopped> {
    caller.check()?;
    term.literal_read(caller.bounds(), caller.storage_budget())
        .map_err(|stop| caller.stop(stop))
}

#[implements("FR-226-AC-13")]
pub(super) fn structural_key<'a>(
    caller: &dyn ReaderProvision,
    package: &'a filament_contract_model::CheckedPackageV2,
    id: &CheckedNodeId,
) -> Result<Option<&'a CheckedNodeId>, AdmissionStopped> {
    match package.structural_key_with_budget(
        id,
        &mut super::body::Traversal(caller),
        field_locus("reader_structural_key"),
    ) {
        Ok(key) => Ok(key),
        Err(filament_contract_model::CheckedNodeComparisonError::Budget(stop)) => {
            Err(caller.stop(stop))
        }
        Err(filament_contract_model::CheckedNodeComparisonError::Allocation {
            requested,
            source,
        }) => Err(caller.fail(WireGraphPreparationError::NativeAllocation { requested, source }.into())),
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn node_kind(
    caller: &dyn ReaderProvision,
    package: &filament_contract_model::CheckedPackageV2,
    id: &CheckedNodeId,
) -> Result<Option<filament_contract_model::CheckedNodeKind>, AdmissionStopped> {
    match package.node_kind_with_budget(
        id,
        &mut super::body::Traversal(caller),
        field_locus("reader_node_kind"),
    ) {
        Ok(kind) => Ok(kind),
        Err(filament_contract_model::CheckedNodeComparisonError::Budget(stop)) => {
            Err(caller.stop(stop))
        }
        Err(filament_contract_model::CheckedNodeComparisonError::Allocation {
            requested,
            source,
        }) => Err(caller.fail(WireGraphPreparationError::NativeAllocation { requested, source }.into())),
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn member_type<'a>(
    caller: &dyn ReaderProvision,
    reader: filament_contract_model::CheckedMemberTypeReader<'a>,
) -> Result<filament_contract_model::CheckedMemberTypeView<'a>, AdmissionStopped> {
    reader
        .read(
            &mut super::body::Traversal(caller),
            field_locus("reader_field_member_type"),
        )
        .map_err(|stop| caller.stop(stop))
}

#[implements("FR-226-AC-13")]
pub(super) fn field_error(
    caller: &dyn ReaderProvision,
    original: filament_contract_model::CheckedModelFieldReadError<Stop>,
) -> AdmissionStopped {
    use filament_contract_model::{
        CheckedModelFieldReadError as Error, CheckedNodeComparisonError as Compare,
    };
    let original = match original {
        Error::Budget(stop) | Error::Compare(Compare::Budget(stop)) => return caller.stop(stop),
        Error::Object(original) => Error::Object(original),
        Error::Record(original) => Error::Record(original),
        Error::Compare(Compare::Allocation { requested, source }) => {
            Error::Compare(Compare::Allocation { requested, source })
        }
        Error::AmbiguousObjectField(name) => Error::AmbiguousObjectField(name),
        Error::AmbiguousRecordField(name) => Error::AmbiguousRecordField(name),
        Error::MissingDeclaringNode { field_identity } => {
            Error::MissingDeclaringNode { field_identity }
        }
        Error::AmbiguousDeclaringNode { field_identity } => {
            Error::AmbiguousDeclaringNode { field_identity }
        }
    };
    caller.fail(WireGraphPreparationError::Fields(original).into())
}

/// Move the original first cause before accepting any translated refusal.
#[implements("FR-226-AC-13")]
pub(crate) fn preparation_finish<T>(
    caller: &dyn ReaderProvision,
    result: Result<T, BareProtocolPreparationError>,
) -> Result<T, BareProtocolPreparationError> {
    match caller.take_failure() {
        Some(original) => Err(original),
        None => result,
    }
}

/// The references of `term`, each retained entry reserved from `preparation`.
#[implements("FR-226-AC-13")]
pub(super) fn references_with<'a>(
    term: &'a filament_contract_model::CheckedTerm,
    preparation: &mut InputPreparation<'_>,
) -> Result<Vec<&'a CheckedNodeId>, WireGraphPreparationError> {
    let mut references = Vec::new();
    let bounds = preparation.bounds();
    let storage = preparation.storage_owner();
    crate::wire_id::visit_node_references_with(term, bounds, storage, &mut |id| {
        preparation.reserve_bytes(std::mem::size_of::<&CheckedNodeId>() as u128)?;
        references.try_reserve(1).map_err(|_| {
            Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Exact(
                    std::mem::size_of::<&CheckedNodeId>() as u64,
                ),
            })
        })?;
        references.push(id);
        Ok(())
    })
    .map_err(|original| match original {
        filament_contract_model::CheckedReferenceTraversalError::Budget(stop) => {
            WireGraphPreparationError::from(stop)
        }
        filament_contract_model::CheckedReferenceTraversalError::Allocation { requested } => {
            WireGraphPreparationError::References(
                filament_contract_model::CheckedReferenceTraversalError::Allocation { requested },
            )
        }
    })?;
    Ok(references)
}

/// The parameter nodes `scope` introduces, optionally only those named
/// `name`, in node order; each retained entry is reserved from `preparation`.
/// `nodes` finds the nodes the walk reaches.
#[implements("FR-226-AC-13")]
pub(super) fn binders_with<'a>(
    admitted: &'a filament_contract_model::CheckedPackageV2,
    scope: &filament_contract_model::CheckedTerm,
    name: Option<&str>,
    nodes: &NodeOrders,
    preparation: &mut InputPreparation<'_>,
) -> Result<Vec<&'a filament_contract_model::CheckedSemanticNodeV2>, WireGraphPreparationError> {
    let mut found: Vec<&filament_contract_model::CheckedSemanticNodeV2> = Vec::new();
        crate::introduced_binders::reach_term_with(
            &mut |id: &CheckedNodeId, preparation: &mut InputPreparation<'_>| {
                nodes.node(admitted, id, &mut Budgeted(preparation))
            },
            scope,
            name,
            &mut |node: &'a filament_contract_model::CheckedSemanticNodeV2,
                 preparation: &mut InputPreparation<'_>| {
                if let Some(wanted) = name {
                    // The name filter reads a Text-bearing name member;
                    // its payload is borrowed by the native reader.
                    preparation.poll()?;
                    let Some(parameter) = super::super::parameter_name(
                        &node.body,
                        preparation.bounds(),
                        preparation.storage_owner(),
                    )?
                    else {
                        return Ok(());
                    };
                    if parameter != wanted {
                        return Ok(());
                    }
                }
                let (mut at, mut end) = (0, found.len());
                while at < end {
                    preparation.poll()?;
                    let middle = at + (end - at) / 2;
                    match super::compare_node_ids(
                        &found[middle].node_id,
                        &node.node_id,
                        preparation,
                    )? {
                        std::cmp::Ordering::Equal => return Ok(()),
                        std::cmp::Ordering::Greater => end = middle,
                        std::cmp::Ordering::Less => at = middle + 1,
                    }
                }
                preparation.reserve_bytes(std::mem::size_of::<
                    &filament_contract_model::CheckedSemanticNodeV2,
                >() as u128)?;
                found.try_reserve(1)?;
                found.insert(at, node);
                Ok::<_, WireGraphPreparationError>(())
            },
            preparation,
        )?;
    Ok(found)
}

/// A native structural comparison failure as the preparation failure it is;
/// the caller's stop stays a stop.
fn native_wire(
    original: crate::wire_id::NativeWireGraphError<Stop>,
) -> WireGraphPreparationError {
    use crate::wire_id::NativeWireGraphError as Native;
    match original {
        Native::Funding(stop) => WireGraphPreparationError::Stopped(stop),
        Native::Wire(original) => WireGraphPreparationError::Wire(original),
        Native::Preparation(original) => original,
        Native::Allocation(original) => WireGraphPreparationError::Allocation(original),
        Native::NativeAllocation { requested, source } => {
            WireGraphPreparationError::NativeAllocation { requested, source }
        }
        Native::SizeOverflow => WireGraphPreparationError::SizeOverflow,
    }
}
