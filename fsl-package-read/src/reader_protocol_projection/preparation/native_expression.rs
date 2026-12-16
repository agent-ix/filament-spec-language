// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native input loan for the existing expression projector.

use super::super::native_index::NativeLookup;
use super::super::TypeError;
use super::caller::{AdmissionStopped, ReaderProvision};
use crate::bare_slot::BareProtocolPreparationError;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::{WireGraph, WireGraphPreparationError};
use filament_contract_model::{
    CheckedNodeId, CheckedTraversalBudget, CheckedTraversalCharge, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{
    EffectiveId, IntegerDecimalBudget, Meter, NodeKey, Reservation, UnitId, ValueType,
};
use ix_trace_rs::implements;
use std::cell::RefCell;

/// A primitive loan, with the first original failure retained across the
/// existing reader's unwinding marker. This owns no allowance or backing ledger.
pub(crate) struct NativeExpressionCaller<'ctx, 'input, 'budget> {
    input: &'ctx RefCell<&'input mut InputPreparation<'budget>>,
    meter: RefCell<&'ctx mut Meter>,
    lookup: &'ctx dyn NativeLookup,
    failure: RefCell<Option<BareProtocolPreparationError>>,
    native_failure: RefCell<Option<InputPreparationFailure>>,
}

impl<'ctx, 'input, 'budget> NativeExpressionCaller<'ctx, 'input, 'budget> {
    #[implements("FR-940-AC-67")]
    pub(crate) fn new(
        input: &'ctx RefCell<&'input mut InputPreparation<'budget>>,
        meter: &'ctx mut Meter,
        lookup: &'ctx dyn NativeLookup,
    ) -> Self {
        Self {
            input,
            meter: RefCell::new(meter),
            lookup,
            failure: RefCell::new(None),
            native_failure: RefCell::new(None),
        }
    }

    #[implements("FR-940-AC-67")]
    fn native<T>(
        &self,
        run: impl FnOnce(&mut InputPreparation<'_>) -> Result<T, InputPreparationFailure>,
    ) -> Result<T, AdmissionStopped> {
        self.check()?;
        let result = {
            let mut input = self.input.borrow_mut();
            match run(&mut input) {
                Err(InputPreparationFailure::Codec(WireGraphPreparationError::Denied)) => {
                    Err(input
                        .first_stop()
                        .map(InputPreparationFailure::Stop)
                        .unwrap_or(InputPreparationFailure::Codec(
                            WireGraphPreparationError::Denied,
                        )))
                }
                other => other,
            }
        };
        result.map_err(|original| self.fail_native(original))
    }
    #[implements("FR-940-AC-67")]
    fn fail_native(&self, original: InputPreparationFailure) -> AdmissionStopped {
        let mut failure = self.native_failure.borrow_mut();
        if failure.is_none() {
            *failure = Some(original);
        }
        AdmissionStopped
    }

    #[implements("FR-940-AC-67")]
    pub(crate) fn take_native_failure(&self) -> Option<InputPreparationFailure> {
        self.native_failure
            .borrow_mut()
            .take()
            .or_else(|| self.lookup.take_failure())
    }

    #[implements("FR-940-AC-67")]
    fn logical<T>(
        &self,
        run: impl FnOnce(&mut dyn IntegerDecimalBudget) -> Result<T, WireGraphPreparationError>,
    ) -> Result<T, AdmissionStopped> {
        self.native(|input| run(&mut LogicalInput(input)).map_err(InputPreparationFailure::Codec))
    }

    #[implements("FR-940-AC-67")]
    fn typed<T>(&self, result: Result<T, TypeError>) -> Result<T, AdmissionStopped> {
        self.check()?;
        result.map_err(|failure| match failure {
            TypeError::Preparation => AdmissionStopped,
            TypeError::Fault(original) => {
                self.fail(crate::SlotSelectionFailure::Fault(original).into())
            }
            TypeError::Unsupported => self.fail(
                crate::SlotSelectionFailure::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "plan-package-preparation",
                        "an-original-native-copy-has-an-admitted-type",
                    ),
                )
                .into(),
            ),
        })
    }
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "plan-synthesis-input",
    }
}

impl ReaderProvision for NativeExpressionCaller<'_, '_, '_> {
    #[implements("FR-940-AC-67")]
    fn take_failure(&self) -> Option<BareProtocolPreparationError> {
        if let Some(original) = self.lookup.take_failure() {
            self.fail_native(original);
        }
        if self.native_failure.borrow().is_some() {
            // The existing projection transports this marker while the actual
            // native owner retains the first cause until its outer boundary.
            return Some(BareProtocolPreparationError::Identity(
                WireGraphPreparationError::Denied,
            ));
        }
        self.failure.borrow_mut().take()
    }
    #[implements("FR-940-AC-67")]
    fn fail(&self, original: BareProtocolPreparationError) -> AdmissionStopped {
        if let Some(original) = self.lookup.take_failure() {
            return self.fail_native(original);
        }
        if self.native_failure.borrow().is_none() {
            let mut failure = self.failure.borrow_mut();
            if failure.is_none() {
                *failure = Some(original);
            }
        }
        AdmissionStopped
    }
    #[implements("FR-940-AC-67")]
    fn check(&self) -> Result<(), AdmissionStopped> {
        if self.native_failure.borrow().is_some() || self.failure.borrow().is_some() {
            return Err(AdmissionStopped);
        }
        if let Some(original) = self.lookup.take_failure() {
            return Err(self.fail_native(original));
        }
        Ok(())
    }
    #[implements("FR-940-AC-67")]
    fn permit_allocation(&self, requested: usize) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            input.charge(CheckedTraversalCharge::AllocationReservation {
                bytes: requested,
                locus: locus(),
            })?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn work(&self, units: usize) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            input.work(units as u128)?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn storage(&self, bytes: usize) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            input.storage(bytes as u128, bytes as u128)?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn copy_id(&self, id: &CheckedNodeId) -> Result<CheckedNodeId, AdmissionStopped> {
        self.native(|input| {
            fsl_package_base::internal::native_row::node(input, locus(), id)?;
            crate::wire_id::try_clone_node_id_with(id, input)
                .map_err(InputPreparationFailure::Codec)
        })
    }
    #[implements("FR-940-AC-67")]
    fn compare_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, AdmissionStopped> {
        self.native(|input| {
            crate::wire_id::compare_node_ids_native(left, right, input).map_err(Into::into)
        })
    }
    #[implements("FR-940-AC-67")]
    fn key(&self, graph: &WireGraph, id: &CheckedNodeId) -> Result<NodeKey, AdmissionStopped> {
        self.native(|input| graph.try_key_native(id, input).map_err(Into::into))
    }
    #[implements("FR-940-AC-67")]
    fn compare_keys(
        &self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, AdmissionStopped> {
        self.native(|input| {
            crate::wire_id::compare_node_keys_native(left, right, input).map_err(Into::into)
        })
    }
    #[implements("FR-940-AC-67")]
    fn admit_key_index(&self, key: &NodeKey, entries: usize) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            crate::wire_id::admit_node_key_comparisons_native(key, entries, input)
                .map_err(Into::into)
        })
    }
    #[implements("FR-940-AC-67")]
    fn retain_key_input(&self, _key: &NodeKey) -> Result<(), AdmissionStopped> {
        // The genuine admitted graph remains borrowed. Native node copies
        // acquire one outgoing Arc reference; no backing payload is copied.
        self.work(1)
    }
    #[implements("FR-940-AC-67")]
    fn admit_key_copy(&self, key: &NodeKey) -> Result<(), AdmissionStopped> {
        self.retain_key_input(key)?;
        self.storage(std::mem::size_of::<NodeKey>())
    }
    #[implements("FR-940-AC-67")]
    fn copy_key(&self, key: &NodeKey) -> Result<NodeKey, AdmissionStopped> {
        self.typed(self.lookup.copy_node(key))
    }
    #[implements("FR-940-AC-67")]
    fn copy_effective(&self, identity: &EffectiveId) -> Result<EffectiveId, AdmissionStopped> {
        self.typed(self.lookup.copy_effective(identity))
    }
    #[implements("FR-940-AC-67")]
    fn copy_unit(&self, unit: &UnitId) -> Result<UnitId, AdmissionStopped> {
        self.typed(self.lookup.copy_unit(unit))
    }
    #[implements("FR-940-AC-67")]
    fn copy_type(&self, value: &ValueType) -> Result<ValueType, AdmissionStopped> {
        self.typed(self.lookup.copy_type(value))
    }
    #[implements("FR-940-AC-67")]
    fn admit_unit_copy(&self, unit: &UnitId) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            input.storage(1, std::mem::size_of::<UnitId>() as u128)?;
            fsl_package_base::internal::native_row::unit(input, locus(), unit)?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn admit_integer_copy(&self, value: &filament_exact::Integer) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            fsl_package_base::internal::native_row::integer(input, locus(), value)?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn admit_type_copy(&self, value: &ValueType) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            input.storage(1, std::mem::size_of::<ValueType>() as u128)?;
            fsl_package_base::internal::native_row::value_type(input, locus(), value)?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn retain_enum_members_input(
        &self,
        _members: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), AdmissionStopped> {
        // Original native input stays borrowed; the reader separately admits
        // the actual outgoing reference before the existing shallow clone.
        self.work(1)
    }
    #[implements("FR-940-AC-67")]
    fn construct_type_input(
        &self,
        build: &mut dyn FnMut() -> Result<ValueType, filament_exact::ReservationDenied>,
    ) -> Result<ValueType, AdmissionStopped> {
        self.work(1)?;
        let value = build().map_err(|_| AdmissionStopped)?;
        self.check()?;
        Ok(value)
    }

    #[implements("FR-940-AC-67")]
    fn allocation(
        &self,
        result: Result<(), std::collections::TryReserveError>,
    ) -> Result<(), AdmissionStopped> {
        match result {
            Ok(()) => self.check(),
            Err(original) => Err(self.fail(WireGraphPreparationError::Allocation(original).into())),
        }
    }

    #[implements("FR-940-AC-67")]
    fn overflow(&self) -> AdmissionStopped {
        self.fail(WireGraphPreparationError::SizeOverflow.into())
    }

    #[implements("FR-940-AC-67")]
    fn text(&self, original: &str) -> Result<String, AdmissionStopped> {
        self.work(original.len())?;
        self.storage(original.len())?;
        let mut copied = String::new();
        self.allocation(copied.try_reserve_exact(original.len()))?;
        copied.push_str(original);
        Ok(copied)
    }

    #[implements("FR-940-AC-67")]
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

    #[implements("FR-940-AC-67")]
    fn parse_integer(
        &self,
        text: &str,
    ) -> Result<Option<filament_exact::Integer>, AdmissionStopped> {
        use filament_exact::{Integer, IntegerParseError};
        self.work(1)?;
        // The original reserved parser consumes at most ceil(10d/3) bits.
        // Each decimal digit cannot visit more than ceil(bits/32) limbs;
        // grouping digits by nineteen only decreases these visits. Pay the
        // separate canonical-byte scan too, before invoking that native parser.
        let work = super::integer_parse_work(text.len()).ok_or_else(|| self.overflow())?;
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

    #[implements("FR-940-AC-67")]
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

    #[implements("FR-940-AC-67")]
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
            Some(&mut *self.meter.borrow_mut()),
            Some(self),
        );
        self.check()?;
        match result {
            Some(Ok(value)) => Ok(Some(value)),
            Some(Err(original)) => Err(self.fail(original.into())),
            None => Ok(None),
        }
    }

    #[implements("FR-940-AC-67")]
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
            .map_err(|original| super::caller::field_error(self, original))
    }

    #[implements("FR-940-AC-67")]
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
            .map_err(|original| super::caller::field_error(self, original))
    }

    #[implements("FR-940-AC-67")]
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

    #[implements("FR-940-AC-67")]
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

    #[implements("FR-940-AC-67")]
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

    #[implements("FR-940-AC-67")]
    fn equality_refusal(
        &self,
        index: &super::super::WireIndex<'_>,
        root: &CheckedNodeId,
    ) -> Result<Option<crate::equality_file::EqualityWitnessRefusal>, AdmissionStopped> {
        self.logical(|budget| index.equality_refusal_with(root, budget))
    }

    #[implements("FR-940-AC-67")]
    fn declaration_index(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        node: &CheckedNodeId,
        form: &str,
    ) -> Result<Option<usize>, AdmissionStopped> {
        self.logical(|budget| crate::bare_term::declaration_index_with(package, node, form, budget))
    }

    #[implements("FR-940-AC-67")]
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

    #[implements("FR-940-AC-67")]
    fn references<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Vec<&'a CheckedNodeId>, AdmissionStopped> {
        self.logical(|budget| {
            let mut references = Vec::new();
            crate::wire_id::visit_node_references_with(term, budget, &mut |id, budget| {
                budget
                    .reserve(std::mem::size_of::<&CheckedNodeId>())
                    .map_err(|_| WireGraphPreparationError::Denied)?;
                references.try_reserve_exact(1)?;
                references.push(id);
                Ok(())
            })?;
            Ok(references)
        })
    }

    #[implements("FR-940-AC-67")]
    fn binders<'a>(
        &self,
        admitted: &'a filament_contract_model::CheckedPackageV2,
        scope: &filament_contract_model::CheckedTerm,
        name: Option<&str>,
    ) -> Result<Vec<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped> {
        self.logical(|budget| {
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
                    while let Some(current) = found.get(at) {
                        budget
                            .work(1)
                            .map_err(|_| WireGraphPreparationError::Denied)?;
                        match super::compare_node_ids(&current.node_id, &node.node_id, budget)? {
                            std::cmp::Ordering::Equal => return Ok(()),
                            std::cmp::Ordering::Greater => break,
                            std::cmp::Ordering::Less => {
                                at = at.checked_add(1).ok_or(WireGraphPreparationError::SizeOverflow)?;
                            }
                        }
                    }
                    budget
                        .work(
                            u64::try_from(found.len().saturating_sub(at))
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
}

/// A primitive storage loan for helpers whose reserve request describes
/// initialized inspection storage, before their actual buffer allocation.
struct LogicalInput<'a, 'b>(&'a mut InputPreparation<'b>);
impl Reservation for LogicalInput<'_, '_> {
    #[implements("FR-940-AC-67")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .storage(bytes as u128, bytes as u128)
            .map_err(|_| filament_exact::ReservationDenied)?;
        self.0.reserve(bytes)
    }
}
impl IntegerDecimalBudget for LogicalInput<'_, '_> {
    #[implements("FR-940-AC-67")]
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .work(u128::from(units))
            .map_err(|_| filament_exact::ReservationDenied)
    }
}
