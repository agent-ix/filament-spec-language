// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native input loan for the existing expression projector.

use super::super::native_index::NativeLookup;
use super::super::TypeError;
use super::caller::{AdmissionStopped, ReaderProvision};
use super::id_order::NodeOrders;
use crate::bare_slot::BareProtocolPreparationError;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::{WireGraph, WireGraphPreparationError};
use filament_contract_model::{CheckedNodeId, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, EffectiveId, NodeKey, Stop, StorageBudget, UnitId, ValueType};
use ix_trace_rs::implements;
use std::cell::RefCell;

/// A primitive loan, with the first original failure retained across the
/// existing reader's unwinding marker. This owns no allowance or backing ledger.
pub(crate) struct NativeExpressionCaller<'ctx, 'input, 'budget> {
    input: &'ctx RefCell<&'input mut InputPreparation<'budget>>,
    lookup: &'ctx dyn NativeLookup,
    failure: RefCell<Option<BareProtocolPreparationError>>,
    native_failure: RefCell<Option<InputPreparationFailure>>,
    nodes: NodeOrders,
}

impl<'ctx, 'input, 'budget> NativeExpressionCaller<'ctx, 'input, 'budget> {
    #[implements("FR-940-AC-67")]
    pub(crate) fn new(
        input: &'ctx RefCell<&'input mut InputPreparation<'budget>>,
        lookup: &'ctx dyn NativeLookup,
    ) -> Self {
        Self {
            input,
            lookup,
            failure: RefCell::new(None),
            native_failure: RefCell::new(None),
            nodes: NodeOrders::default(),
        }
    }

    #[implements("FR-940-AC-67")]
    fn native<T>(
        &self,
        run: impl FnOnce(&mut InputPreparation<'_>) -> Result<T, InputPreparationFailure>,
    ) -> Result<T, AdmissionStopped> {
        self.check()?;
        let result = run(&mut self.input.borrow_mut());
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
    fn typed<T>(&self, result: Result<T, TypeError>) -> Result<T, AdmissionStopped> {
        self.check()?;
        result.map_err(|failure| match failure {
            TypeError::Preparation => AdmissionStopped,
            TypeError::Stopped(stop) => self.stop(stop),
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
    fn bounds(&self) -> &Bounds {
        self.lookup.bounds()
    }
    fn storage_budget(&self) -> &StorageBudget {
        self.lookup.storage_budget()
    }
    #[implements("FR-940-AC-67")]
    fn take_failure(&self) -> Option<BareProtocolPreparationError> {
        if let Some(original) = self.lookup.take_failure() {
            self.fail_native(original);
        }
        if let Some(original) = self.native_failure.borrow().as_ref() {
            // The native owner retains its first cause until its outer
            // boundary; the projection carries a stop as that stop.
            return Some(match original {
                InputPreparationFailure::Stop(stop) => {
                    BareProtocolPreparationError::Identity(WireGraphPreparationError::Stopped(
                        stop.clone(),
                    ))
                }
                _ => BareProtocolPreparationError::Selection(
                    crate::SlotSelectionFailure::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "plan-package-preparation",
                            "the-native-owner-retains-its-first-cause",
                        ),
                    )
                    .into(),
                ),
            });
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
        let _ = requested;
        self.native(|input| Ok(input.poll()?))
    }
    #[implements("FR-940-AC-67")]
    fn work(&self, _units: usize) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            input.poll()?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn storage(&self, bytes: usize) -> Result<(), AdmissionStopped> {
        self.native(|input| {
            input.reserve_bytes(bytes as u128)?;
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
            input.reserve_bytes(std::mem::size_of::<UnitId>() as u128)?;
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
            input.reserve_bytes(std::mem::size_of::<ValueType>() as u128)?;
            fsl_package_base::internal::native_row::value_type(input, locus(), value)?;
            Ok(())
        })
    }
    #[implements("FR-940-AC-67")]
    fn construct_type_input(
        &self,
        build: &mut dyn FnMut() -> Result<ValueType, Stop>,
    ) -> Result<ValueType, AdmissionStopped> {
        self.work(1)?;
        let value = build().map_err(|stop| self.stop(stop))?;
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
        super::caller::parse_integer(self, text)
    }

    #[implements("FR-940-AC-67")]
    fn literal_read<'a>(
        &self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, AdmissionStopped> {
        super::caller::literal_read(self, term)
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
            Some(self),
        );
        self.check()?;
        match result {
            Some(Ok(value)) => Ok(Some(value)),
            Some(Err(stop)) => Err(self.stop(stop)),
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
        .map_err(|stop| self.stop(stop))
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
        self.native(|input| {
            let bounds = input.bounds();
            let storage = input.storage_owner();
            index
                .equality_refusal_with(root, input, &self.nodes, bounds, storage)
                .map_err(InputPreparationFailure::Codec)
        })
    }

    #[implements("FR-940-AC-67")]
    fn declaration_index(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        node: &CheckedNodeId,
        form: &str,
    ) -> Result<Option<usize>, AdmissionStopped> {
        self.native(|input| {
            crate::bare_term::declaration_index_with(package, node, form, input)
                .map_err(InputPreparationFailure::Codec)
        })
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
        self.native(|input| {
            super::caller::references_with(term, input).map_err(InputPreparationFailure::Codec)
        })
    }

    #[implements("FR-940-AC-67")]
    fn binders<'a>(
        &self,
        admitted: &'a filament_contract_model::CheckedPackageV2,
        scope: &filament_contract_model::CheckedTerm,
        name: Option<&str>,
    ) -> Result<Vec<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped> {
        self.native(|input| {
            super::caller::binders_with(admitted, scope, name, &self.nodes, input)
                .map_err(InputPreparationFailure::Codec)
        })
    }

    #[implements("FR-226-AC-13")]
    fn node<'a>(
        &self,
        package: &'a filament_contract_model::CheckedPackageV2,
        id: &CheckedNodeId,
    ) -> Result<Option<&'a filament_contract_model::CheckedSemanticNodeV2>, AdmissionStopped> {
        self.native(|input| self.nodes.node(package, id, input))
    }
}
