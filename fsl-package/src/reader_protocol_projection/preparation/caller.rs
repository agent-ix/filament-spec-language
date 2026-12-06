// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the actual preparation owner without storing another allowance.

use ix_trace_rs::implements;

use std::cell::RefCell;

use filament_contract_model::CheckedNodeId;
use filament_exact::{
    EffectiveId, IntegerDecimalBudget, Meter, NodeKey, Reservation, ReservationDenied, UnitId,
    ValueType,
};
use fsl_foundation::budget::DiagnosticPreparationBudget;
use fsl_semantics::check::wire_id::{WireGraph, WireGraphPreparationError};

use crate::bare_slot::BareProtocolPreparationError;

/// A private unwinding marker. The original error is moved into PreparationCaller,
/// never rendered, cloned, or replaced by this marker at the paid boundary.
#[derive(Clone, Copy)]
pub(crate) struct AdmissionStopped;

/// The original reader borrows this private operation interface. Its concrete
/// implementation owns no allowance, retained-data ledger or copy receipt.
/// Keeping the interface borrowed also lets TypeReader use the same owner
/// while the enclosing builder retains its work lists.
pub(crate) trait ReaderProvision {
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
    fn permit_allocation(&self, requested: usize) -> Result<(), AdmissionStopped>;
    fn work(&self, units: usize) -> Result<(), AdmissionStopped>;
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
        build: &mut dyn FnMut(
            &mut dyn DiagnosticPreparationBudget,
        ) -> Result<ValueType, filament_exact::ReservationDenied>,
    ) -> Result<ValueType, AdmissionStopped>;
    fn retain_enum_members_input(
        &self,
        members: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), AdmissionStopped>;
    fn admit_type_copy(&self, value: &ValueType) -> Result<(), AdmissionStopped>;
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, AdmissionStopped>;
}

/// Both capabilities come from the actual invocation. The meter is retained
/// here for the original literal kernels; no default/session meter is minted.
/// RefCell permits original read-only lookup methods to admit their native
/// comparison and copy work without mutating semantic reader state.
pub(crate) struct PreparationCaller<'a> {
    budget: RefCell<&'a mut dyn DiagnosticPreparationBudget>,
    failure: RefCell<Option<BareProtocolPreparationError>>,
    pub(super) meter: RefCell<&'a mut Meter>,
}

impl<'a> PreparationCaller<'a> {
    #[implements("FR-226-AC-13")]
    pub(crate) fn new(
        budget: &'a mut dyn DiagnosticPreparationBudget,
        meter: &'a mut Meter,
    ) -> Self {
        Self {
            budget: RefCell::new(budget),
            failure: RefCell::new(None),
            meter: RefCell::new(meter),
        }
    }

    #[implements("FR-226-AC-13")]
    pub(crate) fn take_failure(&self) -> Option<BareProtocolPreparationError> {
        self.failure.borrow_mut().take()
    }

    #[implements("FR-226-AC-13")]
    pub(crate) fn admitted<T>(
        &self,
        run: impl FnOnce(
            &mut dyn DiagnosticPreparationBudget,
        ) -> Result<T, BareProtocolPreparationError>,
    ) -> Result<T, AdmissionStopped> {
        // A failed Option-returning lookup may unwind through an existing
        // semantic helper. No later copy, comparison or growth is permitted
        // before the paid entry moves the original failure out of this slot.
        if self.failure.borrow().is_some() {
            return Err(AdmissionStopped);
        }
        let result = run(&mut **self.budget.borrow_mut());
        match result {
            Ok(value) => Ok(value),
            Err(original) => {
                *self.failure.borrow_mut() = Some(original);
                Err(AdmissionStopped)
            }
        }
    }
}

impl ReaderProvision for PreparationCaller<'_> {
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
    fn permit_allocation(&self, requested: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            budget
                .permit_allocation(requested)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            Ok(())
        })
    }
    #[implements("FR-226-AC-13")]
    fn work(&self, units: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            let units =
                u64::try_from(units).map_err(|_| WireGraphPreparationError::SizeOverflow)?;
            budget
                .work(units)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            Ok(())
        })
    }
    #[implements("FR-226-AC-13")]
    fn storage(&self, bytes: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            budget
                .reserve(bytes)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            Ok(())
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
            .err()
            .expect("the original size error is stored")
    }
    #[implements("FR-226-AC-13")]
    fn text(&self, original: &str) -> Result<String, AdmissionStopped> {
        self.work(original.len())?;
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
        self.admitted(|budget| Ok(index.equality_refusal_with(root, budget)?))
    }
    #[implements("FR-226-AC-13")]
    fn integer_u64(
        &self,
        value: &filament_exact::Integer,
    ) -> Result<Option<u64>, AdmissionStopped> {
        self.work(1)?;
        if value.is_negative() {
            return Ok(None);
        }
        self.work(1)?;
        if value.magnitude_bits() > u64::from(u64::BITS) {
            return Ok(None);
        }
        // Exact's original canonical Integer constructors store every value
        // in this range in an inline native representation (from_limbs and
        // from_big_normalized). The native conversion therefore cannot enter
        // its Large/as_big lazy-image branch after these exact range checks.
        self.work(1)?;
        Ok(value.to_u64())
    }
    #[implements("FR-226-AC-13")]
    fn declaration_index(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        node: &CheckedNodeId,
        form: &str,
    ) -> Result<Option<usize>, AdmissionStopped> {
        self.admitted(|budget| {
            Ok(crate::bare_term::declaration_index_with(
                package, node, form, budget,
            )?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn parse_integer(
        &self,
        text: &str,
    ) -> Result<Option<filament_exact::Integer>, AdmissionStopped> {
        use filament_exact::{Integer, IntegerParseError};
        self.work(1)?;
        let digits = u128::try_from(text.len()).map_err(|_| self.overflow())?;
        // The original reserved parser consumes at most ceil(10d/3) bits.
        // Each decimal digit cannot visit more than ceil(bits/32) limbs;
        // grouping digits by nineteen only decreases these visits. Pay the
        // separate canonical-byte scan too, before invoking that native parser.
        let limbs = digits
            .checked_mul(10)
            .map(|bits| bits.div_ceil(3).div_ceil(32).max(1))
            .ok_or_else(|| self.overflow())?;
        let work = digits
            .checked_mul(limbs)
            .and_then(|work| usize::try_from(work).ok())
            .ok_or_else(|| self.overflow())?;
        self.work(text.len())?;
        self.work(work)?;
        match Integer::parse_reserved(text, &mut super::rational::LimbReservation(self)) {
            Ok(value) => Ok(Some(value)),
            Err(IntegerParseError::NonCanonical(_)) => Ok(None),
            Err(IntegerParseError::Reserve(filament_exact::IntegerReserveError::Denied)) => {
                Err(AdmissionStopped)
            }
            Err(IntegerParseError::Reserve(original)) => {
                Err(self.fail(WireGraphPreparationError::Integer(original).into()))
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn literal_read<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, AdmissionStopped> {
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "reader_literal",
        };
        match term.literal_read_with_budget(&mut super::body::Traversal(self), locus) {
            Ok(read) => Ok(read),
            Err(filament_contract_model::CheckedLiteralReadError::Budget(_)) => {
                Err(AdmissionStopped)
            }
            Err(filament_contract_model::CheckedLiteralReadError::Integer(original)) => Err(self
                .fail(
                    WireGraphPreparationError::Literal(
                        filament_contract_model::CheckedLiteralReadError::Integer(original),
                    )
                    .into(),
                )),
            Err(filament_contract_model::CheckedLiteralReadError::Buffer { requested }) => {
                Err(self.fail(
                    WireGraphPreparationError::Literal(
                        filament_contract_model::CheckedLiteralReadError::Buffer { requested },
                    )
                    .into(),
                ))
            }
        }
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
        let result = super::super::literal_value_using(
            value,
            type_id,
            index,
            Some(&mut **self.meter.borrow_mut()),
            Some(self),
        );
        self.check()?;
        match result {
            Some(Ok(value)) => Ok(Some(value)),
            Some(Err(original)) => Err(self.fail(original.into())),
            None => Ok(None),
        }
    }
    #[implements("FR-226-AC-13")]
    fn structural_key<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'a CheckedNodeId>, AdmissionStopped> {
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "reader_structural_key",
        };
        match package.structural_key_with_budget(id, &mut super::body::Traversal(self), locus) {
            Ok(key) => Ok(key),
            Err(filament_contract_model::CheckedNodeComparisonError::Budget(_)) => {
                Err(AdmissionStopped)
            }
            Err(filament_contract_model::CheckedNodeComparisonError::Allocation {
                requested,
                source,
            }) => {
                Err(self
                    .fail(WireGraphPreparationError::NativeAllocation { requested, source }.into()))
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn object_fields<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelObjectFields<'a>, AdmissionStopped>
    {
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "reader_object_fields",
        };
        package
            .model_object_fields_with_budget(id, &mut super::body::Traversal(self), locus)
            .map_err(|original| field_error(self, original))
    }
    #[implements("FR-226-AC-13")]
    fn record_fields<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<filament_contract_model::CheckedBorrowedModelRecordFields<'a>, AdmissionStopped>
    {
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "reader_record_fields",
        };
        package
            .model_record_fields_with_budget(id, &mut super::body::Traversal(self), locus)
            .map_err(|original| field_error(self, original))
    }
    #[implements("FR-226-AC-13")]
    fn member_type<'a>(
        &self,
        reader: filament_contract_model::CheckedMemberTypeReader<'a>,
    ) -> Result<filament_contract_model::CheckedMemberTypeView<'a>, AdmissionStopped> {
        reader.read(
            &mut super::body::Traversal(self),
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "reader_field_member_type",
            },
        )
    }
    #[implements("FR-226-AC-13")]
    fn node_kind(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<filament_contract_model::CheckedNodeKind>, AdmissionStopped> {
        let locus = filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "reader_node_kind",
        };
        match package.node_kind_with_budget(id, &mut super::body::Traversal(self), locus) {
            Ok(kind) => Ok(kind),
            Err(filament_contract_model::CheckedNodeComparisonError::Budget(_)) => {
                Err(AdmissionStopped)
            }
            Err(filament_contract_model::CheckedNodeComparisonError::Allocation {
                requested,
                source,
            }) => {
                Err(self
                    .fail(WireGraphPreparationError::NativeAllocation { requested, source }.into()))
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn references<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Vec<&'a CheckedNodeId>, AdmissionStopped> {
        self.admitted(|budget| {
            let mut references = Vec::new();
            fsl_semantics::check::wire_id::visit_node_references_with(
                term,
                budget,
                &mut |id, budget| {
                    budget
                        .reserve(std::mem::size_of::<&CheckedNodeId>())
                        .map_err(|_| WireGraphPreparationError::Denied)?;
                    references.try_reserve_exact(1)?;
                    references.push(id);
                    Ok(())
                },
            )?;
            Ok(references)
        })
    }
    #[implements("FR-226-AC-13")]
    fn binders<'a>(
        &self,
        admitted: &'a filament_contract_model::CheckedPackageV2,
        scope: &filament_contract_model::CheckedTerm,
        name: Option<&str>,
    ) -> Result<Vec<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped> {
        self.admitted(|budget| {
            let mut found: Vec<&filament_contract_model::CheckedSemanticNodeV2> = Vec::new();
            crate::introduced_binders::reach_term_with(
                &mut |id, budget| {
                    for node in &admitted.resolved_graph().nodes {
                        budget
                            .work(1)
                            .map_err(|_| WireGraphPreparationError::Denied)?;
                        if super::compare_node_ids(&node.node_id, id, budget)?.is_eq() {
                            return Ok(Some(node));
                        }
                    }
                    Ok(None)
                },
                scope,
                name,
                &mut |node, budget| {
                    if let Some(wanted) = name {
                        // The existing name filter reads a Text-bearing name
                        // member; its payload is borrowed by the native reader.
                        budget
                            .work(1)
                            .map_err(|_| WireGraphPreparationError::Denied)?;
                        let Some(parameter) = super::super::parameter_name(&node.body) else {
                            return Ok(());
                        };
                        let units = parameter
                            .len()
                            .checked_add(wanted.len())
                            .ok_or(WireGraphPreparationError::SizeOverflow)?;
                        budget
                            .work(
                                u64::try_from(units)
                                    .map_err(|_| WireGraphPreparationError::SizeOverflow)?,
                            )
                            .map_err(|_| WireGraphPreparationError::Denied)?;
                        if parameter != wanted {
                            return Ok(());
                        }
                    }
                    let mut at = 0;
                    while at < found.len() {
                        budget
                            .work(1)
                            .map_err(|_| WireGraphPreparationError::Denied)?;
                        match super::compare_node_ids(&found[at].node_id, &node.node_id, budget)? {
                            std::cmp::Ordering::Equal => return Ok(()),
                            std::cmp::Ordering::Greater => break,
                            std::cmp::Ordering::Less => at += 1,
                        }
                    }
                    budget
                        .work(
                            u64::try_from(found.len() - at)
                                .map_err(|_| WireGraphPreparationError::SizeOverflow)?,
                        )
                        .map_err(|_| WireGraphPreparationError::Denied)?;
                    budget
                        .reserve(std::mem::size_of::<
                            &filament_contract_model::CheckedSemanticNodeV2,
                        >())
                        .map_err(|_| WireGraphPreparationError::Denied)?;
                    found.try_reserve_exact(1)?;
                    found.insert(at, node);
                    Ok::<_, WireGraphPreparationError>(())
                },
                budget,
            )?;
            Ok(found)
        })
    }
    #[implements("FR-226-AC-13")]
    fn copy_id(&self, id: &CheckedNodeId) -> Result<CheckedNodeId, AdmissionStopped> {
        self.admitted(|budget| {
            Ok(fsl_semantics::check::wire_id::try_clone_node_id_with(
                id, budget,
            )?)
        })
    }
    #[implements("FR-226-AC-13")]
    fn compare_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, AdmissionStopped> {
        self.admitted(|budget| Ok(super::compare_node_ids(left, right, budget)?))
    }
    #[implements("FR-226-AC-13")]
    fn key(&self, graph: &WireGraph, id: &CheckedNodeId) -> Result<NodeKey, AdmissionStopped> {
        self.admitted(|budget| Ok(graph.try_key_with(id, budget)?))
    }
    #[implements("FR-226-AC-13")]
    fn compare_keys(
        &self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, AdmissionStopped> {
        self.admitted(|budget| {
            fsl_semantics::check::wire_id::admit_node_key_comparisons_with(left, 1, budget)?;
            fsl_semantics::check::wire_id::admit_node_key_comparisons_with(right, 1, budget)?;
            Ok(left.cmp(right))
        })
    }
    #[implements("FR-226-AC-13")]
    fn admit_key_index(&self, key: &NodeKey, entries: usize) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            Ok(
                fsl_semantics::check::wire_id::admit_node_key_comparisons_with(
                    key, entries, budget,
                )?,
            )
        })
    }
    #[implements("FR-226-AC-13")]
    fn admit_key_copy(&self, key: &NodeKey) -> Result<(), AdmissionStopped> {
        self.retain_key_input(key)?;
        self.storage(8)
    }

    #[implements("FR-226-AC-13")]
    fn retain_key_input(&self, key: &NodeKey) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            budget
                .work(1)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            budget
                .retain_node_input(key)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            Ok(())
        })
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
        // EffectiveId owns an original flat chain. Native derived Eq only
        // reads these slices/strings and allocates no stack or image.
        for value in [left, right] {
            self.work(1)?;
            for original in value.owner_chain() {
                self.work(1)?;
                self.work(original.package().len())?;
                self.work(original.node().len())?;
            }
        }
        Ok(left == right)
    }
    #[implements("FR-226-AC-13")]
    fn copy_effective(&self, identity: &EffectiveId) -> Result<EffectiveId, AdmissionStopped> {
        self.admitted(|budget| {
            budget
                .work(1)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            budget
                .retain_effective_input(identity)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            super::type_copy::admit_effective_copy_work(
                identity,
                budget,
                &mut || WireGraphPreparationError::Denied,
                &mut || WireGraphPreparationError::SizeOverflow,
            )?;
            identity
                .try_clone_with(&mut |requested| budget.permit_allocation(requested))
                .map_err(|original| {
                    match original {
                        filament_exact::IdentityCopyError::Policy(_) => {
                            WireGraphPreparationError::Denied
                        }
                        filament_exact::IdentityCopyError::Allocation { requested } => {
                            WireGraphPreparationError::IdentityCopy(
                                filament_exact::IdentityCopyError::Allocation { requested },
                            )
                        }
                        filament_exact::IdentityCopyError::Capacity { requested } => {
                            WireGraphPreparationError::IdentityCopy(
                                filament_exact::IdentityCopyError::Capacity { requested },
                            )
                        }
                    }
                    .into()
                })
        })
    }
    #[implements("FR-226-AC-13")]
    fn retain_enum_members_input(
        &self,
        members: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            Ok(budget
                .retain_enum_members_input(members)
                .map_err(|_| WireGraphPreparationError::Denied)?)
        })
    }

    #[implements("FR-226-AC-13")]
    fn copy_unit(&self, unit: &UnitId) -> Result<UnitId, AdmissionStopped> {
        self.admit_unit_copy(unit)?;
        self.admitted(|budget| {
            unit.try_clone_with_budget(&mut CopyPermission(budget))
                .map_err(|original| {
                    match original {
                        filament_exact::IntegerReserveError::Denied => {
                            WireGraphPreparationError::Denied
                        }
                        original @ filament_exact::IntegerReserveError::Allocation { .. } => {
                            WireGraphPreparationError::Integer(original)
                        }
                    }
                    .into()
                })
        })
    }

    #[implements("FR-226-AC-13")]
    fn admit_unit_copy(&self, unit: &UnitId) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            budget
                .retain_unit_input(unit)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            match unit {
                UnitId::Declared(_) => budget
                    .reserve(8)
                    .map_err(|_| WireGraphPreparationError::Denied)?,
                UnitId::Compound(terms) => {
                    for _ in terms.iter() {
                        budget
                            .work(1)
                            .map_err(|_| WireGraphPreparationError::Denied)?;
                        budget
                            .reserve(8)
                            .map_err(|_| WireGraphPreparationError::Denied)?;
                    }
                }
            }
            Ok(())
        })
    }

    #[implements("FR-226-AC-13")]
    fn admit_integer_copy(&self, value: &filament_exact::Integer) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            fsl_foundation::budget::admit_integer_logical_storage(
                value,
                budget,
                &mut || WireGraphPreparationError::Denied,
                &mut || WireGraphPreparationError::SizeOverflow,
            )?;
            let work = u64::try_from(value.copy_footprint().limbs)
                .map_err(|_| WireGraphPreparationError::SizeOverflow)?;
            budget
                .work(work)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            Ok(())
        })
    }
    #[implements("FR-226-AC-13")]
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn construct_type_input(
        &self,
        build: &mut dyn FnMut(
            &mut dyn DiagnosticPreparationBudget,
        ) -> Result<ValueType, filament_exact::ReservationDenied>,
    ) -> Result<ValueType, AdmissionStopped> {
        self.admitted(|budget| {
            budget
                .construct_type_input(build)
                .map_err(|_| WireGraphPreparationError::Denied.into())
        })
    }
    #[implements("FR-226-AC-13")]
    fn admit_type_copy(&self, value: &ValueType) -> Result<(), AdmissionStopped> {
        self.admitted(|budget| {
            super::admit_exact_type_copy(
                value,
                budget,
                &mut || WireGraphPreparationError::Denied,
                &mut || WireGraphPreparationError::SizeOverflow,
            )?;
            Ok(())
        })
    }
    #[implements("FR-226-AC-13")]
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, AdmissionStopped> {
        self.admit_type_copy(value)?;
        self.admitted(|_| Ok(value.clone()))
    }
}

/// The descriptor's same logical owned fields were admitted by the controlled
/// input hook. Native copy work remains real work; native allocator requests
/// are permission events rather than another retained debit for those fields.
struct CopyPermission<'a>(&'a mut dyn DiagnosticPreparationBudget);
impl Reservation for CopyPermission<'_> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        self.0.permit_allocation(requested)
    }
}
impl IntegerDecimalBudget for CopyPermission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0.work(units)
    }
}

#[implements("FR-226-AC-13")]
fn field_error(
    caller: &dyn ReaderProvision,
    original: filament_contract_model::CheckedModelFieldReadError<AdmissionStopped>,
) -> AdmissionStopped {
    use filament_contract_model::{
        CheckedModelFieldReadError as Error, CheckedNodeComparisonError as Compare,
    };
    let original = match original {
        Error::Budget(_) | Error::Compare(Compare::Budget(_)) => return AdmissionStopped,
        Error::Object(original) => Error::Object(original),
        Error::Record(original) => Error::Record(original),
        Error::Allocation { requested } => Error::Allocation { requested },
        Error::Compare(Compare::Allocation { requested, source }) => {
            Error::Compare(Compare::Allocation { requested, source })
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
