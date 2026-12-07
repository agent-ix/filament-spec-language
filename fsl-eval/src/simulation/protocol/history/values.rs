// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native values promoted under the request's logical storage owner.

use std::sync::Arc;

use filament_exact::{
    Charge, ChargePoint, EffectiveId, Integer, NodeKey, ObjectReference, Value, ValueType,
};
use fsl_foundation::budget::DiagnosticBudget;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use super::retained::LogicalValueRetention;
use crate::simulation::model::ModelKeyError;
use crate::simulation::EncodingRefusal;

#[cfg(test)]
mod origin_delta_tests;

#[cfg(test)]
mod observation_facts_tests;

mod proof;
#[cfg(test)]
mod proof_tests;
#[cfg(test)]
mod reference_construction_tests;
#[cfg(test)]
mod reference_error_tests;
#[cfg(test)]
mod type_construction_tests;

/// Keep the actual native owner or expansion stop across constructor unwind.
/// The inner key-denied marker is never substituted for a retained BudgetStop.
#[derive(Debug)]
pub(super) enum ValueConstructionStop {
    Projection(ProjectionStop),
    Expansion(crate::simulation::expansion::ExpansionStop),
}

/// Required actual prepared-context roots, borrowed for liveness only. There
/// is deliberately no Default or implicit empty baseline at this boundary.
pub(super) struct BaselineRoots<'a> {
    pub(super) references: &'a [&'a filament_exact::ObjectReference],
    pub(super) contracts: &'a [&'a Arc<std::collections::BTreeSet<NodeKey>>],
    pub(super) enum_members: &'a [&'a filament_semantic_value::enumeration::EnumMemberIndex],
    pub(super) states: &'a [&'a fsl_semantics::model::state::ModelState],
    pub(super) origin_environments:
        &'a [&'a fsl_semantics::model::object_environment::ObjectEnvironment],
    pub(super) origin_indices:
        &'a [&'a fsl_semantics::model::object_environment::ReferenceOriginIndices],
    pub(super) origin_writes:
        &'a [&'a Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>],
    pub(super) fields: &'a [&'a Arc<Vec<fsl_semantics::model::state::StateField>>],
    pub(super) values: &'a [&'a Value],
    pub(super) types: &'a [&'a ValueType],
    pub(super) nodes: &'a [&'a NodeKey],
    pub(super) origins: &'a [&'a ReferenceOrigins],
}

/// Minted only by this request's arena. It is not a runtime/source identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ValueIndex(usize);

/// One request's original native datum roots. Producer/context records retain
/// these indices and original origin links, never a canonical replacement.
/// A fork copies indices and pays for its references, without promoting the
/// same native root a second time.
/// The arena owns the request's one retention ledger, so callers cannot pair
/// a value promotion with a different diagnostic owner's allowance.
pub(super) struct NativeValues<'owner> {
    owner: &'owner DiagnosticBudget,
    retained: LogicalValueRetention<'owner>,
    values: Vec<Option<Arc<Value>>>,
}

impl<'owner> NativeValues<'owner> {
    /// Compare actual retained data without constructing or retaining another
    /// root. Both indices must still belong to this arena after collection.
    pub(super) fn proof_equal(
        &mut self,
        left: ValueIndex,
        right: ValueIndex,
    ) -> Result<bool, ProjectionStop> {
        work(self.owner)?;
        let left = self
            .values
            .get(left.0)
            .and_then(Option::as_ref)
            .ok_or_else(proof::broken)?;
        work(self.owner)?;
        let right = self
            .values
            .get(right.0)
            .and_then(Option::as_ref)
            .ok_or_else(proof::broken)?;
        work(self.owner)?;
        if Arc::ptr_eq(left, right) {
            return Ok(true);
        }
        proof::Comparison::new(self.owner).values(left.as_ref(), right.as_ref())
    }

    /// Compare the original native descriptors under the SAME borrowed
    /// metadata admission schedule used by retained value proof equality.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[implements("FR-226-AC-9", "FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn types_equal(
        &self,
        left: &filament_exact::ValueType,
        right: &filament_exact::ValueType,
    ) -> Result<bool, ProjectionStop> {
        proof::Comparison::new(self.owner).types(left, right)
    }

    /// Borrow the same comparison owner for the original origin-owner walk.
    /// No origin or native payload enters a retention/adoption path here.
    pub(super) fn proof_origins(
        &mut self,
        left: &ReferenceOrigins,
        right: &ReferenceOrigins,
    ) -> Result<bool, ProjectionStop> {
        left.proof_equal_with(right, &mut proof::Comparison::new(self.owner))
    }

    /// Called only by the controlled chooser construction adapter, after
    /// that same request owner funded the actual original native P-node.
    pub(super) fn adopt_constructed_origin_node(
        &mut self,
        node: &NodeKey,
    ) -> Result<(), ProjectionStop> {
        self.retained.adopt_constructed_origin_node(node)
    }

    /// Borrow the SAME original input ledger for synchronous origin/index
    /// ownership operations. No owner, scope, pin or counter is duplicated.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn retained_inputs(&mut self) -> &mut LogicalValueRetention<'owner> {
        &mut self.retained
    }

    /// Retain an origin's original key through the same ledger as Value data.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_origin_node(&mut self, key: &NodeKey) -> Result<(), ProjectionStop> {
        self.retained.retain_origin_node(key)
    }

    /// Retain the actual owned declaration-identity buffers of a field locus.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_origin_effective(
        &mut self,
        identity: &EffectiveId,
    ) -> Result<(), ProjectionStop> {
        self.retained.retain_origin_effective(identity)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn new(owner: &'owner DiagnosticBudget) -> Self {
        Self {
            owner,
            retained: LogicalValueRetention::new(owner),
            values: Vec::new(),
        }
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_reference(
        &mut self,
        value: &ObjectReference,
    ) -> Result<(), ProjectionStop> {
        self.retained.retain_prepared_reference(value)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn retain_contracts(
        &mut self,
        contracts: &Arc<std::collections::BTreeSet<NodeKey>>,
    ) -> Result<(), ProjectionStop> {
        self.retained.retain_contracts(contracts)
    }

    /// Register a borrowed prepared native node through the existing original
    /// input walker. No outgoing NodeKey is copied by the root collector;
    /// actual ledger pins and caller reference slots have distinct admission.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_node(&mut self, node: &NodeKey) -> Result<(), ProjectionStop> {
        self.retained.borrowed_node(node)
    }

    /// Register the actual prepared root through normal retention. It is
    /// not promoted, cloned, copied or adopted as a constructed Value.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_value(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        self.retained.retain(value)
    }

    /// Register the actual borrowed descriptor through that same normal
    /// owner walk, separately from the controlled descriptor-copy hooks.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_type(&mut self, value: &ValueType) -> Result<(), ProjectionStop> {
        self.retained.retain_type(value)
    }

    /// Mark only actual caller-supplied live producer roots plus its explicit
    /// prepared-context baseline. No indices are reused and no budget is refunded.
    /// Every fallible mark/reservation precedes both ledger and arena sweeping.
    #[implements("FR-226-AC-13")]
    pub(super) fn collect(
        &mut self,
        live: &[ValueIndex],
        origins: &[&ReferenceOrigins],
        baseline: &BaselineRoots<'_>,
        origin_ledger: &mut super::origins::LogicalOriginRetention<'owner>,
    ) -> Result<(), ProjectionStop> {
        self.retained.begin_mark();
        let prepared = (|| {
            for index in live {
                work(self.owner)?;
                let Some(value) = self.values.get(index.0).and_then(Option::as_ref) else {
                    return Err(ProjectionStop::Fault(
                        filament_semantic_value::catalog::InternalFault::new(
                            "diagnostic-history-retention",
                            "a-live-value-root-is-retained",
                        ),
                    ));
                };
                self.retained.mark_value(value.as_ref())?;
            }
            for value in baseline.values {
                self.retained.mark_value(value)?;
            }
            for state in baseline.states {
                self.retained.mark_state(state)?;
            }
            for contracts in baseline.contracts {
                self.retained.mark_contracts(contracts)?;
            }
            for reference in baseline.references {
                self.retained.mark_reference(reference)?;
            }
            for fields in baseline.fields {
                self.retained.mark_state_fields(fields)?;
            }
            for value in baseline.types {
                self.retained.mark_type(value)?;
            }
            for index in baseline.enum_members {
                self.retained.mark_enum_members(index)?;
            }
            for value in baseline.nodes {
                self.retained.mark_node(value)?;
            }
            let origin_plan = origin_ledger.mark(
                origins,
                baseline.origins,
                baseline.origin_indices,
                baseline.origin_writes,
                baseline.origin_environments,
                &mut self.retained,
            )?;
            let mut keep = Vec::new();
            for index in 0..self.values.len() {
                let mut alive = false;
                for root in live {
                    work(self.owner)?;
                    if root.0 == index {
                        alive = true;
                        break;
                    }
                }
                temporary(self.owner, &mut keep, alive)?;
            }
            // Pre-admit each actual arena tombstone/keep visit before any
            // ledger is committed, so sweep cannot encounter a later denial.
            for _ in &self.values {
                work(self.owner)?;
            }
            let storage_plan = self.retained.finish_mark()?;
            Ok((keep, storage_plan, origin_plan))
        })();
        // On every error, new temporary child pins disappear only while all
        // original root/ledger handles still exist. The original cause is kept.
        self.retained.abort_mark();
        let (keep, storage_plan, origin_plan) = prepared?;
        self.retained.sweep(storage_plan);
        origin_ledger.sweep(origin_plan);
        for (value, keep) in self.values.iter_mut().zip(keep) {
            if !keep {
                *value = None;
            }
        }
        Ok(())
    }

    /// The one controlled whole-nth native construction handoff. Before any
    /// borrowed seed/type/key clone, the actual chooser invokes this owner's
    /// input hooks. Only then may previously unknown Value-container backings
    /// be adopted as genuinely new. No type/key payload receives that status.
    ///
    /// A real clone after adoption pays for every new unshared scalar buffer
    /// and root/reference; dropping the raw constructor value makes these two
    /// distinct allocations, rather than billing one allocation twice.
    pub(super) fn construct_value(
        &mut self,
        build: &mut crate::simulation::model::DiagnosticValueBuild<'_>,
        session: filament_eval::SessionLimits,
    ) -> Result<Option<Value>, ValueConstructionStop> {
        self.construct_value_using(build, session, OriginAdmission::ValueOnly)
    }

    pub(super) fn construct_value_with_origins(
        &mut self,
        origins: &mut super::origins::LogicalOriginRetention<'owner>,
        build: &mut crate::simulation::model::DiagnosticValueBuild<'_>,
        session: filament_eval::SessionLimits,
    ) -> Result<Option<Value>, ValueConstructionStop> {
        origins
            .require_native_owner(&self.retained)
            .map_err(ValueConstructionStop::Projection)?;
        self.construct_value_using(build, session, OriginAdmission::Request(origins))
    }

    /// Lend the SAME live value/origin owners for native metadata only.
    /// No invocation meter, result copy, output adoption or heap holder is made.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn with_metadata_admission<T>(
        &mut self,
        origins: &mut super::origins::LogicalOriginRetention<'owner>,
        build: impl FnOnce(&mut dyn crate::simulation::model::DiagnosticValueAdmission) -> T,
    ) -> Result<T, ProjectionStop> {
        origins.require_native_owner(&self.retained)?;
        self.with_admission_using(OriginAdmission::Request(origins), build)
    }

    fn construct_value_using(
        &mut self,
        build: &mut crate::simulation::model::DiagnosticValueBuild<'_>,
        session: filament_eval::SessionLimits,
        origins: OriginAdmission<'_, 'owner>,
    ) -> Result<Option<Value>, ValueConstructionStop> {
        let owner = self.owner;
        let built = self
            .with_admission_using(origins, |admission| {
                owner.with_invocation_meter(|meter| build(meter, session, admission))
            })
            .map_err(ValueConstructionStop::Projection)?;
        let raw = match built {
            Ok(Some(value)) => value,
            Ok(None) => return Ok(None),
            Err(crate::simulation::model::ModelKeyExpansionError::Key(key)) => {
                let original = match key {
                    ModelKeyError::Origins(original) => ProjectionStop::Origins(original),
                    original => ProjectionStop::Native(original),
                };
                return Err(ValueConstructionStop::Projection(original));
            }
            Err(crate::simulation::model::ModelKeyExpansionError::Expansion(original)) => {
                return Err(ValueConstructionStop::Expansion(original));
            }
        };
        self.retained
            .adopt_constructed_value(&raw)
            .map_err(ValueConstructionStop::Projection)?;
        self.retained
            .retain_copy(&raw)
            .map_err(ValueConstructionStop::Projection)?;
        Ok(Some(raw.clone()))
    }

    /// The same actual retained-input owner for synchronous runtime copies.
    /// No result root is retained, adopted or cloned by this entry itself.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn with_copy_inputs<T>(
        &mut self,
        build: impl FnOnce(&mut dyn fsl_foundation::budget::DiagnosticPreparationBudget) -> T,
    ) -> Result<T, ProjectionStop> {
        self.with_admission(|admission| build(admission))
    }

    pub(super) fn retain_prepared_enum_members(
        &mut self,
        index: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), ProjectionStop> {
        self.retained.retain_enum_members(index)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn with_admission<T>(
        &mut self,
        build: impl FnOnce(&mut dyn crate::simulation::model::DiagnosticValueAdmission) -> T,
    ) -> Result<T, ProjectionStop> {
        self.with_admission_using(OriginAdmission::ValueOnly, build)
    }

    fn with_admission_using<T>(
        &mut self,
        origins: OriginAdmission<'_, 'owner>,
        build: impl FnOnce(&mut dyn crate::simulation::model::DiagnosticValueAdmission) -> T,
    ) -> Result<T, ProjectionStop> {
        let mut admission = ConstructionAdmission {
            owner: self.owner,
            retained: &mut self.retained,
            origins,
            stopped: None,
        };
        let built = build(&mut admission);
        // The first original cause precedes any generic native unwind.
        match admission.stopped {
            Some(original) => Err(original),
            None => Ok(built),
        }
    }

    /// Promote an actual evaluator-produced or admitted root by move. The
    /// retainer owns the root Value's logical header and payload charge; the
    /// arena owns this additional reference. No byte amount comes from a
    /// caller, and a denied promotion leaves the arena unchanged.
    #[implements("FR-226-AC-13")]
    pub(super) fn promote(&mut self, value: Value) -> Result<ValueIndex, ProjectionStop> {
        self.admit_root(&value)?;
        Ok(self.store_root(value))
    }

    /// The sole owned choice visitor transfers the exact return of this
    /// owner's controlled construct_value and constructed-origin callbacks.
    /// That actual datum's copy/header/fields were admitted BEFORE its real
    /// construction. Moving it into the arena adds only this arena reference;
    /// this is not an entry for arbitrary borrowed or VM-produced values.
    #[implements("FR-226-AC-13")]
    pub(super) fn accept_constructed_choice(
        &mut self,
        value: Value,
    ) -> Result<ValueIndex, ProjectionStop> {
        work(self.owner)?;
        self.reserve_root()?;
        Ok(self.store_root(value))
    }

    /// Retain a borrowed native outcome before its first diagnostic-owned
    /// copy. The actual borrowed producer callback uses this path directly.
    #[implements("FR-226-AC-13")]
    pub(super) fn copy_from(&mut self, value: &Value) -> Result<ValueIndex, ProjectionStop> {
        work(self.owner)?;
        self.retained.retain_copy(value)?;
        self.reserve_root()?;
        Ok(self.store_root(value.clone()))
    }

    /// Admit a whole original runtime Value COPY without performing it.
    /// The same retainer owns header, nonshared fields, outgoing references
    /// and shared backing; this is not the payload-only borrowed seed hook.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_state_fields(
        &mut self,
        fields: &Arc<Vec<fsl_semantics::model::state::StateField>>,
    ) -> Result<(), ProjectionStop> {
        self.retained.retain_state_fields(fields)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn admit_value_copy(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        self.retained.retain_copy(value)
    }

    /// Copy the original reference after the ordinary retention schedule.
    /// The caller never needs to clone it merely to form a temporary Value.
    /// Native Clone and root storage retain their original physical contract.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn copy_reference(
        &mut self,
        reference: &ObjectReference,
    ) -> Result<ValueIndex, ProjectionStop> {
        work(self.owner)?;
        self.retained.retain_reference(reference)?;
        self.reserve_root()?;
        Ok(self.store_root(Value::Reference(reference.clone())))
    }

    #[implements("FR-226-AC-13")]
    fn admit_root(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        work(self.owner)?;
        self.retained.retain(value)?;
        self.reserve_root()
    }

    #[implements("FR-226-AC-13")]
    fn reserve_root(&mut self) -> Result<(), ProjectionStop> {
        self.owner.retain(8).map_err(ProjectionStop::Owned)?;
        self.reserve_root_buffer()
    }

    #[implements("FR-226-AC-13")]
    fn reserve_root_buffer(&mut self) -> Result<(), ProjectionStop> {
        let requested = self
            .values
            .len()
            .checked_add(1)
            .and_then(|n| n.checked_mul(core::mem::size_of::<Option<Arc<Value>>>()))
            .ok_or_else(size_overflow)?;
        self.values.try_reserve_exact(1).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        })
    }

    #[implements("FR-226-AC-13")]
    fn store_root(&mut self, value: Value) -> ValueIndex {
        let index = ValueIndex(self.values.len());
        self.values.push(Some(Arc::new(value)));
        index
    }

    /// The exact datum of a producer. None indicates an internal foreign or
    /// corrupt arena index; it must never become producer false or availability.
    #[implements("FR-226-AC-13")]
    pub(super) fn value(&self, index: ValueIndex) -> Result<Option<&Value>, ProjectionStop> {
        work(self.owner)?;
        Ok(self
            .values
            .get(index.0)
            .and_then(Option::as_ref)
            .map(Arc::as_ref))
    }

    /// A retained reference to the same original datum, admitted before clone.
    #[implements("FR-226-AC-13")]
    pub(super) fn reference(
        &self,
        index: ValueIndex,
    ) -> Result<Option<Arc<Value>>, ProjectionStop> {
        work(self.owner)?;
        let Some(value) = self.values.get(index.0).and_then(Option::as_ref) else {
            return Ok(None);
        };
        self.owner.retain(8).map_err(ProjectionStop::Owned)?;
        Ok(Some(Arc::clone(value)))
    }

    /// Build one temporary native VM frame root, retaining all original data
    /// including Text SourceLiteral spelling and original Decimal representation.
    /// The same ledger funds the new root before Native Value::clone; nested
    /// shared payloads remain paid once and their new references paid separately.
    #[implements("FR-226-AC-13")]
    pub(super) fn frame_value(
        &mut self,
        index: ValueIndex,
    ) -> Result<Option<Value>, ProjectionStop> {
        work(self.owner)?;
        let Some(value) = self.values.get(index.0).and_then(Option::as_ref) else {
            return Ok(None);
        };
        self.retained.retain_copy(value.as_ref())?;
        Ok(Some(value.as_ref().clone()))
    }
}

/// Borrows the same actual owner and ledger for one synchronous native build.
/// There is no allowance, paid flag, byte receipt or replacement counter here.
enum OriginAdmission<'retained, 'owner> {
    ValueOnly,
    Request(&'retained mut super::origins::LogicalOriginRetention<'owner>),
}

struct ConstructionAdmission<'retained, 'owner> {
    owner: &'owner DiagnosticBudget,
    retained: &'retained mut LogicalValueRetention<'owner>,
    origins: OriginAdmission<'retained, 'owner>,
    stopped: Option<ProjectionStop>,
}

impl ConstructionAdmission<'_, '_> {
    fn remember(&mut self, original: ProjectionStop) {
        if self.stopped.is_none() {
            self.stopped = Some(original);
        }
    }

    fn borrowed(
        &mut self,
        result: Result<(), ProjectionStop>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        result.map_err(|original| {
            self.remember(original);
            // Unwind only. construct_value retrieves the original slot first.
            ModelKeyError::Denied.into()
        })
    }

    fn admitted(
        &mut self,
        result: Result<(), fsl_foundation::budget::BudgetStop>,
    ) -> Result<(), filament_exact::ReservationDenied> {
        result.map_err(|original| {
            self.remember(ProjectionStop::Owned(original));
            filament_exact::ReservationDenied
        })
    }
}

impl filament_exact::Reservation for ConstructionAdmission<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let bytes = match u64::try_from(bytes) {
            Ok(bytes) => bytes,
            Err(_) => {
                self.remember(size_overflow());
                return Err(filament_exact::ReservationDenied);
            }
        };
        self.admitted(self.owner.retain(bytes))
    }
}

impl filament_exact::IntegerDecimalBudget for ConstructionAdmission<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        self.admitted(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
        )
    }
}

impl fsl_foundation::budget::DiagnosticPreparationBudget for ConstructionAdmission<'_, '_> {
    fn retain_enum_members_input(
        &mut self,
        index: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        self.retained
            .retain_enum_members(index)
            .map_err(|original| {
                self.remember(original);
                filament_exact::ReservationDenied
            })
    }

    fn construct_type_input(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<ValueType, filament_exact::ReservationDenied>,
    ) -> Result<ValueType, filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let value = build(self)?;
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        if let Err(original) = self.retained.adopt_constructed_type(&value) {
            self.remember(original);
            return Err(filament_exact::ReservationDenied);
        }
        Ok(value)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn retain_value_input(
        &mut self,
        value: &Value,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        self.retained.retain_copy(value).map_err(|original| {
            self.remember(original);
            filament_exact::ReservationDenied
        })
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn retain_reference_input(
        &mut self,
        reference: &ObjectReference,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        self.retained
            .retain_reference(reference)
            .map_err(|original| {
                self.remember(original);
                filament_exact::ReservationDenied
            })
    }

    fn permit_allocation(
        &mut self,
        _requested: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        // The controlled producer has admitted its actual logical storage.
        // A physical native reservation request is permission to allocate,
        // not another retained debit for that SAME output buffer. Check the
        // same diagnostic cancellation owner at this real reservation edge.
        let permission = self
            .owner
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::zero()))
            .map_err(ProjectionStop::Owned);
        permission.map_err(|original| {
            self.remember(original);
            filament_exact::ReservationDenied
        })
    }

    fn construct_node_input(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), filament_exact::ReservationDenied>,
        ) -> Result<
            NodeKey,
            filament_exact::NodeKeyConstructionError<filament_exact::ReservationDenied>,
        >,
    ) -> Result<NodeKey, filament_exact::NodeKeyConstructionError<filament_exact::ReservationDenied>>
    {
        use filament_exact::{NodeKeyConstructionError, ReservationDenied};
        if self.stopped.is_some() {
            return Err(NodeKeyConstructionError::Policy(ReservationDenied));
        }
        // Sole trusted producer: original node factory after actual logical
        // node/path/moved-part admission. Never accepts a borrowed output.
        let node = build(&mut |requested| {
            fsl_foundation::budget::DiagnosticPreparationBudget::permit_allocation(self, requested)
        })?;
        if let Err(original) = self.retained.adopt_constructed_node(&node) {
            self.remember(original);
            return Err(NodeKeyConstructionError::Policy(ReservationDenied));
        }
        Ok(node)
    }

    fn retain_type_input(
        &mut self,
        value: &filament_exact::ValueType,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let result = self.retained.borrowed_type(value);
        result.map_err(|original| {
            self.remember(original);
            filament_exact::ReservationDenied
        })
    }

    fn retain_effective_input(
        &mut self,
        identity: &EffectiveId,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        self.retained
            .retain_origin_effective(identity)
            .map_err(|original| {
                self.remember(original);
                filament_exact::ReservationDenied
            })
    }

    fn retain_unit_input(
        &mut self,
        unit: &filament_exact::UnitId,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        self.retained.admit_unit_copy(unit).map_err(|original| {
            self.remember(original);
            filament_exact::ReservationDenied
        })
    }

    fn retain_node_input(
        &mut self,
        value: &NodeKey,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let result = self.retained.borrowed_node(value);
        result.map_err(|original| {
            self.remember(original);
            filament_exact::ReservationDenied
        })
    }
}

impl fsl_semantics::source::footprint::FootprintBudget for ConstructionAdmission<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn admit_node_comparisons(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
        count: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        if count == 0 {
            return Ok(());
        }
        let result = (|| {
            let left = crate::value::native_frame_key_work(left, self.owner)?;
            let right = crate::value::native_frame_key_work(right, self.owner)?;
            let work = left
                .checked_add(right)
                .and_then(|pair| pair.checked_mul(count))
                .and_then(|work| u64::try_from(work).ok())
                .ok_or(fsl_foundation::diagnostic::DiagnosticFrameError::SizeOverflow)?;
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(work)))
                .map_err(fsl_foundation::diagnostic::DiagnosticFrameError::Budget)
        })();
        match result {
            Ok(()) => Ok(()),
            Err(error) => {
                use fsl_foundation::diagnostic::DiagnosticFrameError;
                self.remember(match error {
                    DiagnosticFrameError::Budget(original) => ProjectionStop::Owned(original),
                    DiagnosticFrameError::Allocation { requested } => ProjectionStop::Native(
                        ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }),
                    ),
                    DiagnosticFrameError::SizeOverflow => size_overflow(),
                    DiagnosticFrameError::Fault(original) => ProjectionStop::Fault(original),
                });
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}

impl<'retained, 'owner> ConstructionAdmission<'retained, 'owner> {
    /// Temporarily lend the actual request origin owner alongside its value
    /// ledger. The explicit ValueOnly mode cannot authorize origin builds.
    fn with_origins<T>(
        &mut self,
        build: impl FnOnce(
            &mut Self,
            &mut super::origins::LogicalOriginRetention<'owner>,
        ) -> Result<T, crate::simulation::model::ModelKeyExpansionError>,
    ) -> Result<T, crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let original = std::mem::replace(&mut self.origins, OriginAdmission::ValueOnly);
        let OriginAdmission::Request(origins) = original else {
            self.remember(ProjectionStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-origin-construction",
                    "the-original-request-origin-ledger-is-required",
                ),
            ));
            return Err(ModelKeyError::Denied.into());
        };
        let result = build(self, origins);
        self.origins = OriginAdmission::Request(origins);
        result
    }
}

impl crate::simulation::model::DiagnosticValueAdmission for ConstructionAdmission<'_, '_> {
    fn retain_state_inputs(
        &mut self,
        original: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let result = self.retained.retain_state_inputs(original);
        self.borrowed(result)
    }
    fn retain_state_population_input(
        &mut self,
        original: &Arc<fsl_semantics::model::state::StateObjects>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let result = self.retained.retain_state_population_input(original);
        self.borrowed(result)
    }
    fn retain_state_object_input(
        &mut self,
        original: &Arc<fsl_semantics::model::state::StateObject>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let result = self.retained.retain_state_object_input(original);
        self.borrowed(result)
    }
    fn retain_state_object_key_input(
        &mut self,
        original: &Arc<str>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let result = self.retained.retain_state_object_key_input(original);
        self.borrowed(result)
    }
    fn adopt_constructed_state(
        &mut self,
        original: &fsl_semantics::model::state::ModelState,
        constructed: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let result = self.retained.adopt_constructed_state(original, constructed);
        self.borrowed(result)
    }
    fn construct_type_arc(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<
            Arc<ValueType>,
            crate::simulation::model::ModelKeyExpansionError,
        >,
    ) -> Result<Arc<ValueType>, crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let mut failure = None;
        let constructed = fsl_foundation::budget::DiagnosticPreparationBudget::construct_type_input(
            self,
            &mut |budget| {
                build(budget).map(ValueType::Option).map_err(|original| {
                    failure = Some(original);
                    filament_exact::ReservationDenied
                })
            },
        );
        match constructed.as_ref() {
            Ok(ValueType::Option(payload)) => Ok(Arc::clone(payload)),
            Ok(_) => unreachable!("the same native descriptor factory returns its original Arc"),
            Err(_) => Err(failure.unwrap_or_else(|| ModelKeyError::Denied.into())),
        }
    }

    fn retain_state_origin_inputs(
        &mut self,
        indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        writes: Option<&Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        self.with_origins(|admission, origins| {
            let result =
                origins.register_indices_with_retainer(indices, writes, admission.retained);
            admission.borrowed(result)
        })
    }

    fn validate_origin_environment(
        &mut self,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.with_origins(|admission, origins| {
            let result = origins.validate_environment_inputs(environment, admission.retained);
            admission.borrowed(result)
        })
        .map_err(|_| filament_exact::ReservationDenied)
    }

    fn construct_origin_delta(
        &mut self,
        original: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        rows: Vec<(
            NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            ReferenceOrigins,
        )>,
    ) -> Result<
        fsl_semantics::model::object_environment::ReferenceOriginIndices,
        filament_exact::ReservationDenied,
    > {
        self.with_origins(move |admission, origins| {
            let checked = origins.validate_delta_inputs(original, &rows, admission.retained);
            admission.borrowed(checked)?;
            let constructed = if rows.is_empty() {
                original.try_clone_with_budget(admission).map_err(|_| {
                    crate::simulation::model::ModelKeyExpansionError::Key(ModelKeyError::Denied)
                })?
            } else {
                original
                    .with_delta_with_budget(rows, admission)
                    .map_err(|original| {
                        admission.remember(ProjectionStop::ObservationPreparation(original));
                        crate::simulation::model::ModelKeyExpansionError::Key(ModelKeyError::Denied)
                    })?
            };
            let adopted =
                origins.adopt_constructed_delta(original, &constructed, admission.retained);
            admission.borrowed(adopted)?;
            Ok(constructed)
        })
        .map_err(|_| filament_exact::ReservationDenied)
    }

    fn construct_state_origin_writes(
        &mut self,
        original: Option<&Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>>,
        build: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<
            Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
            crate::simulation::model::ModelKeyExpansionError,
        >,
    ) -> Result<
        Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        crate::simulation::model::ModelKeyExpansionError,
    > {
        self.with_origins(|admission, origins| {
            let checked = origins.validate_state_writes_inputs(original, admission.retained);
            admission.borrowed(checked)?;
            let constructed = build(admission)?;
            let adopted =
                origins.adopt_constructed_state_writes(original, &constructed, admission.retained);
            admission.borrowed(adopted)?;
            Ok(constructed)
        })
    }

    fn preserve_environment_failure(
        &mut self,
        original: filament_semantic_value::declaration::EnvironmentFailure,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::Environment(original));
        ModelKeyError::Denied.into()
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_observation_failure(
        &mut self,
        original: fsl_semantics::model::observation::ObservationPreparationError,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::ObservationPreparation(original));
        ModelKeyError::Denied.into()
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_clock_identity_failure(
        &mut self,
        original: fsl_semantics::model::clock_reference::identity::IdentityError<
            core::convert::Infallible,
        >,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::ClockIdentity(original));
        ModelKeyError::Denied.into()
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_identity_copy_failure(
        &mut self,
        original: filament_exact::IdentityCopyError<core::convert::Infallible>,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::IdentityCopy(original));
        ModelKeyError::Denied.into()
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_noncanonical_integer(
        &mut self,
        original: filament_exact::NonCanonicalInteger,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::NonCanonicalInteger(original));
        ModelKeyError::Denied.into()
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_integer_decimal_failure(
        &mut self,
        original: filament_exact::IntegerDecimalError,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::IntegerDecimal(original));
        ModelKeyError::Denied.into()
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_universe_identity_failure(
        &mut self,
        original: fsl_semantics::model::normalize::UniverseIdentityError,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::UniverseIdentity(original));
        ModelKeyError::Denied.into()
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_empty_object_identity(
        &mut self,
        original: filament_exact::EmptyObjectIdentity,
    ) -> crate::simulation::model::ModelKeyExpansionError {
        self.remember(ProjectionStop::EmptyObjectIdentity(original));
        ModelKeyError::Denied.into()
    }

    fn construct_node(
        &mut self,
        build: &mut crate::simulation::model::DiagnosticNodeBuild<'_>,
    ) -> Result<NodeKey, crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        // This private capability accepts only the original native new-node
        // factory, never a closure returning a pre-existing borrowed key.
        let node = build(self)?;
        if let Err(original) = self.retained.adopt_constructed_node(&node) {
            self.remember(original);
            return Err(ModelKeyError::Denied.into());
        }
        Ok(node)
    }

    fn nodes_equal(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<bool, crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        match crate::value::native_frame_keys_equal(left, right, self.owner) {
            Ok(equal) => Ok(equal),
            Err(error) => {
                use fsl_foundation::diagnostic::DiagnosticFrameError;
                let original = match error {
                    DiagnosticFrameError::Budget(original) => ProjectionStop::Owned(original),
                    DiagnosticFrameError::Allocation { requested } => ProjectionStop::Native(
                        ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }),
                    ),
                    DiagnosticFrameError::SizeOverflow => size_overflow(),
                    DiagnosticFrameError::Fault(original) => ProjectionStop::Fault(original),
                };
                self.remember(original);
                Err(ModelKeyError::Denied.into())
            }
        }
    }

    fn borrowed_value(
        &mut self,
        value: &Value,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        if self.stopped.is_some() {
            return Err(ModelKeyError::Denied.into());
        }
        let result = self.retained.borrowed_value(value);
        self.borrowed(result)
    }

    fn borrowed_type(
        &mut self,
        value: &filament_exact::ValueType,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        fsl_foundation::budget::DiagnosticPreparationBudget::retain_type_input(self, value)
            .map_err(|_| ModelKeyError::Denied.into())
    }

    fn borrowed_node(
        &mut self,
        value: &NodeKey,
    ) -> Result<(), crate::simulation::model::ModelKeyExpansionError> {
        fsl_foundation::budget::DiagnosticPreparationBudget::retain_node_input(self, value)
            .map_err(|_| ModelKeyError::Denied.into())
    }
}

fn temporary<T>(
    owner: &DiagnosticBudget,
    values: &mut Vec<T>,
    value: T,
) -> Result<(), ProjectionStop> {
    work(owner)?;
    let slot = u64::try_from(core::mem::size_of::<T>()).map_err(|_| size_overflow())?;
    owner
        .retain(slot.checked_add(8).ok_or_else(size_overflow)?)
        .map_err(ProjectionStop::Owned)?;
    let requested = values
        .len()
        .checked_add(1)
        .and_then(|n| n.checked_mul(core::mem::size_of::<T>()))
        .ok_or_else(size_overflow)?;
    values.try_reserve_exact(1).map_err(|_| {
        ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        }))
    })?;
    values.push(value);
    Ok(())
}

#[implements("FR-226-AC-13")]
fn work(owner: &DiagnosticBudget) -> Result<(), ProjectionStop> {
    owner
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
        .map_err(ProjectionStop::Owned)
}

fn size_overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}

#[cfg(test)]
mod tests {
    use filament_exact::{
        admit_text, Cancel, ClockPlaceReference, Decimal, NodeKey, Outcome, PathSegment,
        ScalarLimits, TextPayload, TextProfile, TextProvenance, TextType, UniverseId, ValueArc,
    };
    use fsl_foundation::budget::BudgetStop;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    use super::*;

    fn limits() -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units: 1024,
            result_units: 64,
            projection_bytes: 0,
        }
    }

    /// Actual native-kernel production, promotion and VM-frame materialization.
    /// Component qualification only: this constructs no H producer/history and
    /// establishes no source/package producer or Clock-place authority.
    #[trace("FR-226-AC-13")]
    #[test]
    fn native_produced_datum_promotes_without_replacing_readable_data() {
        for bound in [0, 65536] {
            let request = Cancel::new();
            let _request_polls = request.count_charges();
            let owner = DiagnosticBudget::new(bound, limits(), &request);
            let payload = TextPayload::from_source_literal("a", r#""\u0061""#);
            let kind = TextType::new(0, 1, TextProfile::UnicodeScalars).expect("text bounds");
            let Outcome::Completed(produced) =
                owner.with_invocation_meter(|meter| admit_text(&payload, &kind, meter))
            else {
                panic!("actual native text production");
            };
            assert!(owner.usage().work_units > 0);
            let original_payload = produced.payload().as_str().as_ptr();
            let original_retained = produced.retained().as_ptr();
            let mut arena = NativeValues::new(&owner);
            let produced = Value::Text(produced);
            if bound == 0 {
                assert!(matches!(arena.copy_from(&produced),
                    Err(ProjectionStop::Owned(BudgetStop::Limit(stop)))
                        if stop == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 256)));
                let Value::Text(original) = &produced else {
                    panic!("original native Text");
                };
                assert_eq!(original.payload().as_str().as_ptr(), original_payload);
                assert!(arena.values.is_empty());
            }
            let promoted = arena.promote(produced);
            if bound == 0 {
                match promoted {
                    Err(ProjectionStop::Owned(BudgetStop::Limit(stop))) => assert_eq!(
                        stop,
                        LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 256),
                    ),
                    Err(ProjectionStop::Owned(stop)) => panic!("unexpected owner stop: {stop:?}"),
                    Err(ProjectionStop::Native(stop)) => panic!("unexpected native stop: {stop}"),
                    Err(ProjectionStop::VecReservation {
                        additional,
                        original,
                    }) => {
                        panic!("unexpected native Vec reservation of {additional} elements: {original}")
                    }
                    Err(ProjectionStop::Origins(stop)) => {
                        panic!("unexpected origin stop: {stop:?}")
                    }
                    Err(ProjectionStop::ClockIdentity(stop)) => {
                        panic!("unexpected original Clock codec stop: {stop:?}")
                    }
                    Err(ProjectionStop::IdentityCopy(stop)) => {
                        panic!("unexpected original Clock copy stop: {stop:?}")
                    }
                    Err(ProjectionStop::NonCanonicalInteger(stop)) => {
                        panic!("unexpected native parse stop: {stop:?}")
                    }
                    Err(ProjectionStop::IntegerDecimal(stop)) => {
                        panic!("unexpected native decimal stop: {stop:?}")
                    }
                    Err(ProjectionStop::UniverseIdentity(stop)) => {
                        panic!("unexpected native universe identity stop: {stop:?}")
                    }
                    Err(ProjectionStop::EmptyObjectIdentity(stop)) => {
                        panic!("unexpected native empty object identity stop: {stop:?}")
                    }
                    Err(ProjectionStop::Environment(stop)) => {
                        panic!("unexpected original environment stop: {stop:?}")
                    }
                    Err(ProjectionStop::ObservationPreparation(stop)) => {
                        panic!("unexpected original observation stop: {stop:?}")
                    }
                    Err(ProjectionStop::Fault(stop)) => panic!("unexpected native fault: {stop:?}"),
                    Ok(_) => panic!("a denied root must not be promoted"),
                }
                assert!(arena.values.is_empty());
                assert_eq!(owner.usage().retained_bytes, 0);
                assert_eq!(request.charges(), 0);
                continue;
            }
            let index = promoted.expect("funded original root promotion");
            let Value::Text(retained) = arena.value(index).expect("borrow").expect("root") else {
                panic!("original Text datum");
            };
            assert_eq!(
                retained.payload().as_str().as_ptr(),
                original_payload,
                "promotion moves the actual native payload"
            );
            assert_eq!(retained.retained().as_ptr(), original_retained);
            assert!(
                matches!(retained.payload().provenance(), TextProvenance::SourceLiteral(spelling) if spelling.as_ref() == r#""\u0061""#)
            );

            let before_reference = owner.usage().retained_bytes;
            let reference = arena
                .reference(index)
                .expect("funded reference")
                .expect("root");
            assert!(Arc::ptr_eq(
                &reference,
                arena.values[index.0].as_ref().expect("original arena root")
            ));
            assert_eq!(owner.usage().retained_bytes - before_reference, 8);
            let before_copy = owner.usage().retained_bytes;
            let copied = arena
                .copy_from(reference.as_ref())
                .expect("funded borrowed native outcome");
            let Value::Text(copied) = arena
                .value(copied)
                .expect("borrow copied root")
                .expect("root")
            else {
                panic!("copied native Text");
            };
            assert_eq!(copied.payload().as_str(), "a");
            assert_ne!(copied.payload().as_str().as_ptr(), original_payload);
            assert!(
                matches!(copied.payload().provenance(), TextProvenance::SourceLiteral(spelling) if spelling.as_ref() == r#""\u0061""#)
            );
            assert!(owner.usage().retained_bytes > before_copy);
            let before_frame = owner.usage().retained_bytes;
            let Value::Text(frame) = arena
                .frame_value(index)
                .expect("funded VM root")
                .expect("root")
            else {
                panic!("original VM Text datum");
            };
            assert!(owner.usage().retained_bytes > before_frame);
            assert_eq!(frame.payload().as_str(), "a");
            assert_eq!(frame.retained(), "a");
            assert_ne!(
                frame.payload().as_str().as_ptr(),
                original_payload,
                "the paid native frame clone owns its Text buffer"
            );
            assert!(
                matches!(frame.payload().provenance(), TextProvenance::SourceLiteral(spelling) if spelling.as_ref() == r#""\u0061""#)
            );

            let decimal = arena
                .promote(Value::Decimal(Decimal::new(Integer::from(1200_i64), 2)))
                .expect("original Decimal promotion");
            let Value::Decimal(frame) = arena
                .frame_value(decimal)
                .expect("Decimal frame")
                .expect("root")
            else {
                panic!("original Decimal");
            };
            assert_eq!(
                frame.representation().coefficient(),
                &Integer::from(1200_i64)
            );
            assert_eq!(frame.representation().scale(), 2);
            assert_eq!(frame.normalized().coefficient(), &Integer::from(12_i64));
            assert_eq!(frame.normalized().scale(), 0);

            let universe_key = NodeKey::new(
                "native-component",
                vec![PathSegment::Text("Clock".into())],
                7,
            )
            .expect("supplied native universe key");
            let place = "place/v2/5b5d/226b22/5b5d/5b5b226669656c64225d5d/5b5d";
            let clock = {
                let mut admission = ConstructionAdmission {
                    owner: &owner,
                    retained: &mut arena.retained,
                    origins: OriginAdmission::ValueOnly,
                    stopped: None,
                };
                ClockPlaceReference::new(
                    UniverseId::new(universe_key.clone()),
                    place,
                    &mut admission,
                )
                .expect("native model-free Clock-reference admission")
            };
            let clock = arena
                .promote(Value::ClockReference(clock))
                .expect("Clock reference promotion");
            let Value::ClockReference(frame) = arena
                .frame_value(clock)
                .expect("Clock frame")
                .expect("root")
            else {
                panic!("original Clock reference");
            };
            assert_eq!(frame.text(), place);
            assert_eq!(frame.universe().root_type(), &universe_key);
            assert_eq!(request.charges(), 0);

            let before_foreign = owner.usage().retained_bytes;
            let foreign = ValueIndex(usize::MAX);
            assert!(arena.value(foreign).expect("foreign lookup").is_none());
            assert!(arena
                .reference(foreign)
                .expect("foreign reference")
                .is_none());
            assert!(arena
                .frame_value(foreign)
                .expect("foreign VM lookup")
                .is_none());
            assert_eq!(owner.usage().retained_bytes, before_foreign);
        }
    }

    fn construction_limits() -> ScalarLimits {
        let mut value = limits();
        value.work_units = 1_000_000;
        value.text_input_bytes = 1_000_000;
        value.text_scalars = 1_000_000;
        value.normalized_scalars = 1_000_000;
        value
    }

    const CONSTRUCTION_SESSION: filament_eval::SessionLimits = filament_eval::SessionLimits {
        live_occurrences: 4096,
        held: 0,
    };

    /// Native String allocation is nested in a fresh native Option, or is
    /// itself the unshared root. Thus the permitted real-clone route must
    /// retain its bytes once in the former case and twice in the latter.
    #[trace("FR-226-AC-13")]
    #[test]
    fn controlled_value_construction_charges_new_shared_payload_once_and_real_scalar_copies() {
        use filament_exact::{OptionValue, ValueType};
        let run = |length: usize, container: bool| {
            let input = "x".repeat(length);
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &request);
            let mut values = NativeValues::new(&owner);
            let mut calls = 0;
            let mut raw_shared = None;
            let mut build = |_: &mut filament_exact::Meter, session: filament_eval::SessionLimits,
                admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                calls += 1;
                assert_eq!(session.live_occurrences, CONSTRUCTION_SESSION.live_occurrences);
                assert_eq!(session.held, CONSTRUCTION_SESSION.held);
                admission.reserve(input.len()).map_err(|_| ModelKeyError::Denied)?;
                let value = Value::String(input.clone());
                let value = if container {
                    admission.reserve(256 + 8).map_err(|_| ModelKeyError::Denied)?;
                    let value = OptionValue::from_admitted(ValueType::String, Some(value));
                    let Value::Option(payload) = &value else { panic!("native Option constructor"); };
                    raw_shared = Some(ValueArc::as_ptr(payload));
                    value
                } else { value };
                Ok(Some(value))
            };
            let result = values
                .construct_value(&mut build, CONSTRUCTION_SESSION)
                .expect("same-owner native construction")
                .expect("one native datum");
            assert_eq!(calls, 1);
            let text = match &result {
                Value::Option(value) => {
                    assert_eq!(
                        Some(ValueArc::as_ptr(value)),
                        raw_shared,
                        "the actual new container remains shared"
                    );
                    let Some(Value::String(text)) = value.payload() else {
                        panic!("native String payload");
                    };
                    text
                }
                Value::String(text) => text,
                _ => panic!("original native representation"),
            };
            assert_eq!(text, &input);
            assert_eq!(request.tripped(), None);
            owner.usage().retained_bytes
        };
        let (small, large) = (7, 1031);
        assert_eq!(
            run(large, true) - run(small, true),
            u64::try_from(large - small).expect("fixture byte difference"),
            "fresh shared payload is paid by its actual constructor once"
        );
        assert_eq!(
            run(large, false) - run(small, false),
            2 * u64::try_from(large - small).expect("fixture byte difference"),
            "two real unshared native copies have two real owned buffers"
        );
    }

    /// The source Listed(None) case is an existing Arc, unlike a Domain Option
    /// factory. Calling the actual borrowed-input hook before copying it must
    /// retain its payload; its Value variant is not evidence of fresh storage.
    #[trace("FR-226-AC-13")]
    #[test]
    fn controlled_value_construction_keeps_borrowed_source_none_and_exact_bounds() {
        use filament_exact::{OptionValue, ValueType};
        let seed = OptionValue::none(ValueType::Boolean);
        let Value::Option(original) = &seed else {
            panic!("original native None");
        };
        let run = |bound| {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(bound, construction_limits(), &request);
            let mut values = NativeValues::new(&owner);
            let mut calls = 0;
            let mut build = |_: &mut filament_exact::Meter, _: filament_eval::SessionLimits,
                admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                calls += 1;
                admission.borrowed_value(&seed)?;
                admission.reserve(8).map_err(|_| ModelKeyError::Denied)?;
                Ok(Some(seed.clone()))
            };
            let result = values.construct_value(&mut build, CONSTRUCTION_SESSION);
            (result, calls, owner.usage(), request.tripped())
        };
        let (result, calls, measured, _) = run(1_000_000);
        let Some(Value::Option(returned)) = result.expect("actual native borrowed seed") else {
            panic!("same native None");
        };
        assert!(ValueArc::ptr_eq(original, &returned));
        assert!(returned.payload().is_none());
        assert_eq!(calls, 1);
        assert!(
            measured.retained_bytes >= 512,
            "existing shared payload256 and returned root256 are both actually admitted"
        );
        for bound in [0, measured.retained_bytes - 1] {
            let (result, calls, usage, cancellation) = run(bound);
            assert!(matches!(
                result,
                Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                    BudgetStop::Limit(_)
                )))
            ));
            assert_eq!(calls, 1);
            assert!(usage.retained_bytes <= bound);
            assert_eq!(cancellation, None);
        }
        for bound in [measured.retained_bytes, measured.retained_bytes + 1] {
            let (result, calls, usage, cancellation) = run(bound);
            assert!(matches!(result, Ok(Some(Value::Option(_)))));
            assert_eq!(calls, 1);
            assert_eq!(usage, measured);
            assert_eq!(cancellation, None);
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn controlled_value_construction_does_not_adopt_borrowed_type_or_node_payload() {
        use filament_exact::{OptionValue, ValueType};
        let run = |length: usize| {
            let node = NodeKey::new(
                "borrowed-model",
                vec![PathSegment::Text("x".repeat(length))],
                0,
            )
            .expect("original supplied native type identity");
            let borrowed = ValueType::Option(Arc::new(ValueType::Composite(node)));
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &request);
            let mut values = NativeValues::new(&owner);
            let mut build = |_: &mut filament_exact::Meter, _: filament_eval::SessionLimits,
                admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                admission.borrowed_type(&borrowed)?;
                admission.reserve(8).map_err(|_| ModelKeyError::Denied)?;
                let copied_type = borrowed.clone();
                admission.reserve(256 + 8).map_err(|_| ModelKeyError::Denied)?;
                Ok(Some(OptionValue::none(copied_type)))
            };
            let result = values
                .construct_value(&mut build, CONSTRUCTION_SESSION)
                .expect("new container with original borrowed metadata")
                .expect("native datum");
            let Value::Option(result) = result else {
                panic!("native option");
            };
            assert_eq!(result.payload_type(), &borrowed);
            let first = owner.usage().retained_bytes;
            values
                .construct_value(&mut build, CONSTRUCTION_SESSION)
                .expect("same request metadata ledger")
                .expect("second native datum");
            (first, owner.usage().retained_bytes - first)
        };
        let small = run(7);
        let large = run(1031);
        assert_eq!(
            large.0 - small.0,
            1024,
            "borrowed NodeKey text is retained once, never declared new by the Value constructor"
        );
        assert_eq!(
            large.1, small.1,
            "the same borrowed type/node payload is not billed again"
        );
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn controlled_value_construction_keeps_original_stop_none_and_readable_scalar_data() {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(0, construction_limits(), &request);
        let mut values = NativeValues::new(&owner);
        let mut calls = 0;
        let mut denied =
            |_: &mut filament_exact::Meter,
             _: filament_eval::SessionLimits,
             admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                calls += 1;
                let _ = admission.reserve(19);
                let _ = admission.reserve(1);
                Err(ModelKeyError::Denied.into())
            };
        let result = values.construct_value(&mut denied, CONSTRUCTION_SESSION);
        assert!(
            matches!(result, Err(ValueConstructionStop::Projection(ProjectionStop::Owned(BudgetStop::Limit(ref stop))))
            if *stop == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 19))
        );
        assert_eq!(calls, 1);
        let mut no_datum =
            |_: &mut filament_exact::Meter,
             _: filament_eval::SessionLimits,
             _: &mut dyn crate::simulation::model::DiagnosticValueAdmission| Ok(None);
        assert!(matches!(
            values.construct_value(&mut no_datum, CONSTRUCTION_SESSION),
            Ok(None)
        ));
        assert_eq!(owner.usage().retained_bytes, 0);

        let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &request);
        let payload = TextPayload::from_source_literal("a", r#""\u0061""#);
        let kind = TextType::new(0, 1, TextProfile::UnicodeScalars).expect("native text type");
        let Outcome::Completed(text) =
            owner.with_invocation_meter(|meter| admit_text(&payload, &kind, meter))
        else {
            panic!("actual native kernel production");
        };
        let source = Value::Text(text);
        let mut values = NativeValues::new(&owner);
        let mut raw_payload = None;
        let mut build =
            |_: &mut filament_exact::Meter,
             _: filament_eval::SessionLimits,
             admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                let Value::Text(text) = &source else {
                    panic!("native text");
                };
                let TextProvenance::SourceLiteral(spelling) = text.payload().provenance() else {
                    panic!("original source spelling");
                };
                admission
                    .reserve(text.payload().as_str().len() + text.retained().len() + spelling.len())
                    .map_err(|_| ModelKeyError::Denied)?;
                let value = source.clone();
                let Value::Text(text) = &value else {
                    panic!("actual native clone");
                };
                raw_payload = Some(text.payload().as_str().as_ptr());
                Ok(Some(value))
            };
        let Some(Value::Text(text)) = values
            .construct_value(&mut build, CONSTRUCTION_SESSION)
            .expect("native scalar construction")
        else {
            panic!("original Text");
        };
        assert_eq!(text.payload().as_str(), "a");
        assert_eq!(text.retained(), "a");
        assert_eq!(
            text.payload().provenance(),
            &TextProvenance::SourceLiteral(r#""\u0061""#.into())
        );
        assert_ne!(
            Some(text.payload().as_str().as_ptr()),
            raw_payload,
            "the second paid unshared copy is a real native clone"
        );
        let raw = Decimal::new(Integer::from(1200_i64), 2);
        let mut build =
            |_: &mut filament_exact::Meter,
             _: filament_eval::SessionLimits,
             admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                // One logical limb in each retained native representation.
                admission.reserve(16).map_err(|_| ModelKeyError::Denied)?;
                Ok(Some(Value::Decimal(raw.clone())))
            };
        let Some(Value::Decimal(decimal)) = values
            .construct_value(&mut build, CONSTRUCTION_SESSION)
            .expect("same native Decimal")
        else {
            panic!("original Decimal");
        };
        assert_eq!(
            decimal.representation().coefficient(),
            raw.representation().coefficient()
        );
        assert_eq!(decimal.representation().scale(), 2);
        assert_eq!(decimal.normalized(), raw.normalized());
    }
    /// Actual native Text production is retained in the surviving container;
    /// collection releases a distinct parent payload, never normalizes data.
    #[trace("FR-226-AC-13")]
    #[test]
    fn storage_collection_releases_dead_parent_and_preserves_original_native_datum() {
        use filament_exact::{OptionValue, ValueType};
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &request);
        let kind = TextType::new(0, 1, TextProfile::UnicodeScalars).expect("native type");
        let payload = TextPayload::from_source_literal("a", r#""\u0061""#);
        let Outcome::Completed(text) =
            owner.with_invocation_meter(|meter| admit_text(&payload, &kind, meter))
        else {
            panic!("actual native text production");
        };
        let child = OptionValue::from_admitted(ValueType::Text(kind), Some(Value::Text(text)));
        let Value::Option(child_arc) = &child else {
            panic!("native child");
        };
        let child_pointer = ValueArc::as_ptr(child_arc);
        let parent = OptionValue::from_admitted(
            ValueType::Option(Arc::new(ValueType::Text(kind))),
            Some(child.clone()),
        );
        let Value::Option(parent_arc) = &parent else {
            panic!("native parent");
        };
        let dead_probe = ValueArc::clone(parent_arc);
        let mut values = NativeValues::new(&owner);
        let parent_index = values.promote(parent).expect("parent admission");
        let child_index = values.promote(child).expect("child admission");
        let mut origins = super::super::origins::LogicalOriginRetention::new(&owner);
        let baseline = BaselineRoots {
            references: &[],
            contracts: &[],
            enum_members: &[],
            origin_indices: &[],
            states: &[],
            origin_environments: &[],
            origin_writes: &[],
            fields: &[],
            values: &[],
            types: &[],
            nodes: &[],
            origins: &[],
        };
        let before = owner.usage();
        values
            .collect(&[child_index], &[], &baseline, &mut origins)
            .expect("complete storage mark");
        assert!(
            owner.usage().retained_bytes >= before.retained_bytes,
            "collection never refunds reservations"
        );
        assert_eq!(
            ValueArc::count(&dead_probe),
            1,
            "only the external native probe remains after arena root and ledger pin release"
        );
        {
            let cleanup = crate::test_support::count_allocations(|| drop(dead_probe));
            assert_eq!(cleanup, 0, "native final payload cleanup allocates nothing");
        }
        assert!(values
            .value(parent_index)
            .expect("tombstone lookup")
            .is_none());
        let Some(Value::Option(retained)) =
            values.frame_value(child_index).expect("native frame copy")
        else {
            panic!("original child root");
        };
        assert_eq!(ValueArc::as_ptr(&retained), child_pointer);
        let Some(Value::Text(text)) = retained.payload() else {
            panic!("original native Text");
        };
        assert_eq!(text.payload().as_str(), "a");
        assert_eq!(text.retained(), "a");
        assert!(
            matches!(text.payload().provenance(), TextProvenance::SourceLiteral(spelling) if spelling.as_ref() == r#""\u0061""#)
        );
        let next = values
            .promote(Value::Boolean(true))
            .expect("new datum after collection");
        assert!(
            next.0 > parent_index.0 && next.0 > child_index.0,
            "native indices are never reused or renumbered"
        );
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn storage_collection_zero_remaining_and_exact_bounds_are_transactional() {
        use filament_exact::{OptionValue, ValueType};
        let run = |bound| {
            let owner = DiagnosticBudget::new(bound, construction_limits(), &Cancel::new());
            let mut values = NativeValues::new(&owner);
            let dead = OptionValue::none(ValueType::Boolean);
            let Value::Option(arc) = &dead else {
                panic!("native option");
            };
            let dead_probe = ValueArc::clone(arc);
            let dead_index = values.promote(dead).expect("setup before collection");
            let live_index = values
                .promote(OptionValue::none(ValueType::Boolean))
                .expect("live setup");
            let setup = owner.usage().retained_bytes;
            let mut origins = super::super::origins::LogicalOriginRetention::new(&owner);
            let baseline = BaselineRoots {
                references: &[],
                contracts: &[],
                enum_members: &[],
                origin_indices: &[],
                states: &[],
                origin_environments: &[],
                origin_writes: &[],
                fields: &[],
                values: &[],
                types: &[],
                nodes: &[],
                origins: &[],
            };
            let result = values.collect(&[live_index], &[], &baseline, &mut origins);
            let after = owner.usage();
            let kept_dead = values.values[dead_index.0].is_some();
            let kept_live = values.values[live_index.0].is_some();
            let dead_holds = ValueArc::count(&dead_probe);
            let Some(Value::Option(live_payload)) = values.values[live_index.0].as_deref() else {
                panic!("the original native live payload remains");
            };
            let live_holds = ValueArc::count(live_payload);
            {
                let cleanup = crate::test_support::count_allocations(|| drop(dead_probe));
                assert_eq!(cleanup, 0, "native probe cleanup is allocation free");
            }
            (
                setup, after, result, kept_dead, kept_live, dead_holds, live_holds,
            )
        };
        let (setup, exact, result, dead, live, dead_holds, live_holds) = run(1_000_000);
        assert!(result.is_ok());
        assert!(!dead && live);
        assert_eq!(
            dead_holds, 1,
            "only the external probe survives successful GC"
        );
        assert_eq!(
            live_holds, 2,
            "live arena root and original ledger pin remain"
        );
        assert!(exact.retained_bytes > setup);
        for bound in [setup, exact.retained_bytes - 1] {
            let (_, usage, result, dead, live, dead_holds, live_holds) = run(bound);
            assert!(
                matches!(result, Err(ProjectionStop::Owned(BudgetStop::Limit(ref stop))) if stop.setting() == Setting::AnalysisRetainedBytes)
            );
            assert!(
                dead && live,
                "a failed mark never partially sweeps either root or ledger pin"
            );
            assert_eq!(
                dead_holds, 3,
                "external probe, denied arena root and ledger pin remain"
            );
            assert_eq!(live_holds, 2, "denial preserves live root and ledger pin");
            assert!(usage.retained_bytes <= bound);
            assert!(
                usage.retained_bytes >= setup,
                "the attempt never refunds prior charges"
            );
        }
        for bound in [exact.retained_bytes, exact.retained_bytes + 1] {
            let (_, usage, result, dead, live, dead_holds, live_holds) = run(bound);
            assert!(result.is_ok());
            assert_eq!(usage, exact);
            assert!(!dead && live);
            assert_eq!(
                dead_holds, 1,
                "successful GC leaves only the external probe"
            );
            assert_eq!(
                live_holds, 2,
                "successful GC retains the original live owners"
            );
        }
    }

    /// Equal-size liveness traversals owe equal temporary storage even when a
    /// held payload's UTF-8 length differs. No payload/reference is re-retained.
    #[trace("FR-226-AC-13")]
    #[test]
    fn storage_collection_does_not_recharge_held_payload_lengths() {
        use filament_exact::{OptionValue, ValueType};
        let run = |length| {
            let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &Cancel::new());
            let mut values = NativeValues::new(&owner);
            let index = values
                .promote(OptionValue::from_admitted(
                    ValueType::String,
                    Some(Value::String("x".repeat(length))),
                ))
                .expect("original supplied native payload");
            let mut origins = super::super::origins::LogicalOriginRetention::new(&owner);
            let baseline = BaselineRoots {
                references: &[],
                contracts: &[],
                enum_members: &[],
                origin_indices: &[],
                states: &[],
                origin_environments: &[],
                origin_writes: &[],
                fields: &[],
                values: &[],
                types: &[],
                nodes: &[],
                origins: &[],
            };
            let before = owner.usage().retained_bytes;
            values
                .collect(&[index], &[], &baseline, &mut origins)
                .expect("same borrowed graph");
            owner.usage().retained_bytes - before
        };
        assert_eq!(run(7), run(8199));
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn storage_collection_rejects_a_foreign_required_root_without_sweeping() {
        let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &Cancel::new());
        let mut values = NativeValues::new(&owner);
        let retained = values.promote(Value::Boolean(true)).expect("native datum");
        let mut origins = super::super::origins::LogicalOriginRetention::new(&owner);
        let baseline = BaselineRoots {
            references: &[],
            contracts: &[],
            enum_members: &[],
            origin_indices: &[],
            states: &[],
            origin_environments: &[],
            origin_writes: &[],
            fields: &[],
            values: &[],
            types: &[],
            nodes: &[],
            origins: &[],
        };
        let result = values.collect(&[ValueIndex(usize::MAX)], &[], &baseline, &mut origins);
        assert!(
            matches!(result, Err(ProjectionStop::Fault(ref fault)) if *fault == filament_semantic_value::catalog::InternalFault::new("diagnostic-history-retention", "a-live-value-root-is-retained"))
        );
        assert!(matches!(
            values.value(retained).expect("original arena unchanged"),
            Some(Value::Boolean(true))
        ));
    }
    /// Supplied prepared-context Value and type roots remain explicit even
    /// when no producer root survives. This is storage evidence, not admission
    /// of a source/package context or a substitute for that owner's baseline.
    #[trace("FR-226-AC-13")]
    #[test]
    fn storage_collection_uses_explicit_baseline_value_and_type_roots() {
        use filament_exact::{OptionValue, ValueType};
        let baseline_value = OptionValue::none(ValueType::Boolean);
        let Value::Option(value_arc) = &baseline_value else {
            panic!("native baseline value");
        };
        let type_arc = Arc::new(ValueType::Boolean);
        let type_pin = Arc::downgrade(&type_arc);
        let baseline_type = ValueType::Option(type_arc);
        let holder = OptionValue::none(baseline_type.clone());
        let Value::Option(holder_arc) = &holder else {
            panic!("native holder");
        };
        let holder_probe = ValueArc::clone(holder_arc);
        let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &Cancel::new());
        let mut values = NativeValues::new(&owner);
        let value_index = values
            .copy_from(&baseline_value)
            .expect("original baseline payload becomes retained");
        let holder_index = values
            .promote(holder)
            .expect("original type payload becomes retained");
        let mut origins = super::super::origins::LogicalOriginRetention::new(&owner);
        let baseline = BaselineRoots {
            references: &[],
            contracts: &[],
            enum_members: &[],
            origin_indices: &[],
            states: &[],
            origin_environments: &[],
            origin_writes: &[],
            fields: &[],
            values: &[&baseline_value],
            types: &[&baseline_type],
            nodes: &[],
            origins: &[],
        };
        values
            .collect(&[], &[], &baseline, &mut origins)
            .expect("explicit actual baseline roots");
        assert!(values
            .value(value_index)
            .expect("value arena tombstone")
            .is_none());
        assert!(values
            .value(holder_index)
            .expect("holder arena tombstone")
            .is_none());
        assert_eq!(
            ValueArc::count(&holder_probe),
            1,
            "only the external probe keeps the dead producer payload"
        );
        {
            let cleanup = crate::test_support::count_allocations(|| drop(holder_probe));
            assert_eq!(cleanup, 0, "native final holder cleanup allocates nothing");
        }
        assert_eq!(
            ValueArc::count(value_arc),
            2,
            "the original baseline value and one actual retained payload pin remain"
        );
        assert_eq!(
            type_pin.strong_count(),
            2,
            "the original baseline type and one actual retained type pin remain"
        );
    }

    /// The genuinely new Option owns a newly copied inline numeric descriptor.
    /// Its SDK physical copy request and FR-255 logical limbs are distinct;
    /// permission is the one logical debit, never their sum for the same field.
    #[trace("FR-226-AC-13")]
    #[test]
    fn constructed_option_admits_numeric_descriptor_before_native_copy_and_adoption() {
        use filament_exact::{IntegerInterval, OptionValue};
        let mut costs = Vec::new();
        for (text, logical_each, physical_each) in [
            ("1", 8_u64, 0_usize),
            ("340282366920938463463374607431768211456", 24, 20),
        ] {
            let integer = text.parse::<Integer>().expect("original native integer");
            assert_eq!(integer.copy_footprint().bytes, physical_each);
            let descriptor = ValueType::Int(
                IntegerInterval::new(integer.clone(), integer).expect("native closed interval"),
            );
            let run = |bound| {
                let request = Cancel::new();
                let owner = DiagnosticBudget::new(bound, construction_limits(), &request);
                let mut values = NativeValues::new(&owner);
                let mut constructed = 0;
                let mut after_type = None;
                let mut build = |_: &mut filament_exact::Meter,
                                 _: filament_eval::SessionLimits,
                                 admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                    // This is the actual same hook called at type_copy entry,
                    // BEFORE its native physical reservation and clone.
                    admission.borrowed_type(&descriptor)?;
                    after_type = Some(owner.usage().retained_bytes);
                    let ValueType::Int(interval) = &descriptor else {
                        panic!("original Int descriptor");
                    };
                    for integer in [interval.lower(), interval.upper()] {
                        let footprint = integer.copy_footprint();
                        assert_eq!(footprint.bytes, physical_each);
                        admission.work(u64::try_from(footprint.limbs)
                            .expect("physical native limb count"))
                            .map_err(|_| ModelKeyError::Denied)?;
                    }
                    admission.reserve(256 + 8).map_err(|_| ModelKeyError::Denied)?;
                    let copied = descriptor.clone();
                    let value = OptionValue::none(copied);
                    constructed += 1;
                    Ok(Some(value))
                };
                let result = values.construct_value(&mut build, CONSTRUCTION_SESSION);
                (
                    result,
                    constructed,
                    after_type,
                    owner.usage(),
                    request.tripped(),
                )
            };
            let (result, constructed, after_type, measured, cancellation) = run(1_000_000);
            let Some(Value::Option(value)) = result.expect("native Option construction") else {
                panic!("original new native Option");
            };
            assert_eq!(value.payload_type(), &descriptor);
            assert!(value.payload().is_none());
            assert_eq!(constructed, 1);
            assert_eq!(cancellation, None);
            let after_type = after_type.expect("completed before-copy admission");
            assert!(after_type >= logical_each * 2);
            costs.push((after_type, measured.retained_bytes));
            // Deny within the actual type-input walk: native Clone and the
            // Option constructor must not have run, and first cause is kept.
            for bound in [0, after_type - 1] {
                let (result, constructed, _, usage, cancel) = run(bound);
                assert!(matches!(
                    result,
                    Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                        BudgetStop::Limit(_)
                    )))
                ));
                assert_eq!(constructed, 0);
                assert!(usage.retained_bytes <= bound);
                assert_eq!(cancel, None);
            }
            for bound in [
                measured.retained_bytes - 1,
                measured.retained_bytes,
                measured.retained_bytes + 1,
            ] {
                let (result, _, _, usage, cancel) = run(bound);
                if bound < measured.retained_bytes {
                    assert!(matches!(
                        result,
                        Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                            BudgetStop::Limit(_)
                        )))
                    ));
                    assert!(usage.retained_bytes <= bound);
                } else {
                    assert!(matches!(result, Ok(Some(Value::Option(_)))));
                    assert_eq!(usage, measured);
                }
                assert_eq!(cancel, None);
            }
            // Once adopted, a real shallow frame copy pays only its root and
            // outgoing reference, never this same descriptor a second time.
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &request);
            let mut retainer = LogicalValueRetention::new(&owner);
            retainer
                .borrowed_type(&descriptor)
                .expect("same original logical type walk");
            let native = OptionValue::none(descriptor.clone());
            retainer
                .adopt_constructed_value(&native)
                .expect("new constructor handoff");
            let before = owner.usage().retained_bytes;
            retainer
                .retain(&native)
                .expect("actual shallow copy admission");
            let first_copy = owner.usage().retained_bytes - before;
            let before = owner.usage().retained_bytes;
            retainer
                .retain(&native)
                .expect("next actual shallow copy admission");
            assert_eq!(owner.usage().retained_bytes - before, first_copy);
        }
        // Two inline fields change from one logical64 limb to three each.
        // Native cold-copy requests change0->20 each, but are not rebilled
        // into the retained total: the exact ownership delta is32, not72.
        assert_eq!(costs[1].0 - costs[0].0, 2 * (24 - 8));
        assert_eq!(costs[1].1 - costs[0].1, 2 * (24 - 8));
    }

    fn actual_text_choice(values: &mut NativeValues<'_>, source: &Value) -> Value {
        let mut build =
            |_: &mut filament_exact::Meter,
             _: filament_eval::SessionLimits,
             admission: &mut dyn crate::simulation::model::DiagnosticValueAdmission| {
                let Value::Text(text) = source else {
                    panic!("native Text source");
                };
                let TextProvenance::SourceLiteral(spelling) = text.payload().provenance() else {
                    panic!("original source spelling");
                };
                // This fixture uses the ORIGINAL legacy admission, which owns its
                // retained String. This is not a profile inference for arbitrary Text.
                let copied_bytes =
                    text.payload().as_str().len() + text.retained().len() + spelling.len();
                admission
                    .work(u64::try_from(copied_bytes).expect("finite native fixture"))
                    .map_err(|_| ModelKeyError::Denied)?;
                admission
                    .reserve(copied_bytes)
                    .map_err(|_| ModelKeyError::Denied)?;
                Ok(Some(source.clone()))
            };
        values
            .construct_value(&mut build, CONSTRUCTION_SESSION)
            .expect("actual controlled native copy")
            .expect("native choice")
    }

    fn original_text_choice_source() -> Value {
        let payload = TextPayload::from_source_literal("a", r#""\u0061""#);
        let kind = TextType::new(0, 1, TextProfile::UnicodeScalars).expect("native type");
        let mut input_meter = filament_exact::Meter::new(construction_limits());
        let Outcome::Completed(text) = admit_text(&payload, &kind, &mut input_meter) else {
            panic!("actual native source production");
        };
        Value::Text(text)
    }

    /// The real constructor return transfers once; a later borrowed frame
    /// still requires its genuinely separate native copy and admission.
    #[trace("FR-226-AC-13")]
    #[test]
    fn owned_native_choice_moves_without_recharging_its_original_text_buffers() {
        let source = original_text_choice_source();
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, construction_limits(), &request);
        let mut values = NativeValues::new(&owner);
        let choice = actual_text_choice(&mut values, &source);
        let Value::Text(original) = &choice else {
            panic!("native Text choice");
        };
        let raw = original.payload().as_str().as_ptr();
        let retained = original.retained().as_ptr();
        let before = owner.usage().retained_bytes;
        let index = values
            .accept_constructed_choice(choice)
            .expect("owned native move");
        assert_eq!(
            owner.usage().retained_bytes - before,
            8,
            "only the arena's new retained reference is created by this move"
        );
        let Value::Text(moved) = values
            .value(index)
            .expect("same owner")
            .expect("live original root")
        else {
            panic!("same native Text");
        };
        assert_eq!(moved.payload().as_str().as_ptr(), raw);
        assert_eq!(moved.retained().as_ptr(), retained);
        assert!(
            matches!(moved.payload().provenance(), TextProvenance::SourceLiteral(spelling)
            if spelling.as_ref() == r#""\u0061""#)
        );
        let before_copy = owner.usage().retained_bytes;
        let Some(Value::Text(copied)) =
            values.frame_value(index).expect("real borrowed frame copy")
        else {
            panic!("native frame Text");
        };
        assert!(owner.usage().retained_bytes - before_copy > 8);
        assert_ne!(copied.payload().as_str().as_ptr(), raw);
        assert_ne!(copied.retained().as_ptr(), retained);
        assert_eq!(
            copied.payload().provenance(),
            moved_source_provenance(&source)
        );
    }

    fn moved_source_provenance(source: &Value) -> &TextProvenance {
        let Value::Text(text) = source else {
            panic!("native source");
        };
        text.payload().provenance()
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn owned_choice_reference_zero_and_exact_bounds_keep_the_original_owner_stop() {
        let source = original_text_choice_source();
        let request = Cancel::new();
        let probe = DiagnosticBudget::new(1_000_000, construction_limits(), &request);
        let mut values = NativeValues::new(&probe);
        let _choice = actual_text_choice(&mut values, &source);
        let constructed = probe.usage().retained_bytes;
        // Independent arena reference policy: this handoff creates one 8-byte
        // root reference and zero new payload buffers. Construction is a prefix.
        let required = constructed + 8;
        for bound in [constructed, required - 1, required, required + 1] {
            let owner = DiagnosticBudget::new(bound, construction_limits(), &request);
            let mut values = NativeValues::new(&owner);
            let choice = actual_text_choice(&mut values, &source);
            assert_eq!(owner.usage().retained_bytes, constructed);
            let before_work = owner.usage().work_units;
            match values.accept_constructed_choice(choice) {
                Ok(index) => {
                    assert!(bound >= required);
                    assert_eq!(owner.usage().retained_bytes, required);
                    assert!(values.value(index).expect("same owner").is_some());
                }
                Err(ProjectionStop::Owned(BudgetStop::Limit(original))) => {
                    assert!(bound < required);
                    assert_eq!(
                        original,
                        LimitExceeded::new(
                            Setting::AnalysisRetainedBytes,
                            bound,
                            u128::from(required)
                        )
                    );
                    assert_eq!(owner.usage().retained_bytes, constructed);
                    assert!(values.values.is_empty(), "denied move publishes no root");
                }
                Err(original) => panic!("original arena reference stop required: {original:?}"),
            }
            assert!(owner.usage().work_units > before_work);
            assert_eq!(request.tripped(), None);
        }
    }

    fn original_source_reference() -> (ObjectReference, NodeKey) {
        use crate::simulation::sampled::world::{self, World};
        let model = world::gate("self.up", "self.up = x", "");
        let world = World::new(&model);
        let system = world.system();
        let clause = world
            .package
            .graph()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Ready")
            .expect("actual authored source precondition");
        let receiver_type = clause.context();
        let instances = system
            .instances(&ValueType::Reference(receiver_type.clone()))
            .expect("actual source receiver population");
        assert_eq!(instances.len(), 1);
        let instance = instances.first().expect("actual sole source member");
        let population = fsl_semantics::model::key::population_node_key(&instance.population)
            .expect("the original selected population declaration key");
        let reference = system
            .bound_reference(receiver_type, instance)
            .expect("the original admitted native source reference");
        (reference, population)
    }

    fn reference_copy_limits() -> ScalarLimits {
        ScalarLimits {
            work_units: 1_000_000,
            ..limits()
        }
    }

    fn assert_original_reference(value: &Value, original: &ObjectReference) {
        let Value::Reference(value) = value else {
            panic!("original native reference")
        };
        assert_eq!(value.universe(), original.universe());
        assert_eq!(value.object_type(), original.object_type());
        assert_eq!(value.object(), original.object());
    }

    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn source_reference_copy_preserves_original_root_cost_and_native_holds() {
        let (reference, _) = original_source_reference();
        // The legacy input root is prepared before either diagnostic owner;
        // the new borrowed entry does not construct this temporary Value.
        let legacy_value = Value::Reference(reference.clone());
        let request = Cancel::new();
        let _counting = request.count_charges();
        let legacy_owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut legacy = NativeValues::new(&legacy_owner);
        let mut actual = NativeValues::new(&owner);
        for expected_index in 0..2 {
            legacy
                .copy_from(&legacy_value)
                .expect("ordinary native Value retention");
            let index = actual
                .copy_reference(&reference)
                .expect("borrowed original reference");
            assert_eq!(index.0, expected_index);
            assert_eq!(actual.values.len(), expected_index + 1);
            let cumulative_dispatch_savings =
                u64::try_from(expected_index + 1).expect("two reference roots");
            assert_eq!(
                owner.usage().retained_bytes,
                legacy_owner.usage().retained_bytes,
                "both routes retain the same original reference payload"
            );
            assert_eq!(
                owner.usage().work_units + cumulative_dispatch_savings,
                legacy_owner.usage().work_units,
                "direct native reference copy saves one Value dispatch per root"
            );
            assert_original_reference(actual.value(index).unwrap().unwrap(), &reference);
            // Borrowing the value itself is one paid work step on each route.
            legacy.value(ValueIndex(expected_index)).unwrap().unwrap();
            assert_eq!(
                owner.usage().retained_bytes,
                legacy_owner.usage().retained_bytes,
                "both borrowed values preserve the same retained payload"
            );
            assert_eq!(
                owner.usage().work_units + cumulative_dispatch_savings,
                legacy_owner.usage().work_units,
                "borrowing both values preserves the cumulative dispatch saving"
            );
        }
        let before = owner.usage().retained_bytes;
        let first = actual.reference(ValueIndex(0)).unwrap().unwrap();
        assert_eq!(
            Arc::strong_count(&first),
            2,
            "arena plus the actual retained holder"
        );
        let second = actual.reference(ValueIndex(0)).unwrap().unwrap();
        assert!(Arc::ptr_eq(&first, &second));
        assert_eq!(Arc::strong_count(&first), 3);
        assert_eq!(
            owner.usage().retained_bytes - before,
            16,
            "two real outgoing references"
        );
        drop(second);
        assert_eq!(Arc::strong_count(&first), 2);
        assert_eq!(
            request.charges(),
            0,
            "the verdict token receives no diagnostic charge"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn source_reference_copy_preserves_exact_cumulative_bound_and_denial_prefix() {
        let (reference, _) = original_source_reference();
        let legacy_value = Value::Reference(reference.clone());
        let request = Cancel::new();
        let probe = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        // A real previously consumed prefix belongs to the same grant.
        probe.retain(17).unwrap();
        let mut legacy = NativeValues::new(&probe);
        legacy
            .copy_from(&legacy_value)
            .expect("independent original-path cost");
        let exact = probe.usage();
        assert!(exact.retained_bytes > 17 + 256);
        for bound in [
            0,
            exact.retained_bytes - 1,
            exact.retained_bytes,
            exact.retained_bytes + 1,
        ] {
            let owner = DiagnosticBudget::new(bound, reference_copy_limits(), &request);
            let mut actual = NativeValues::new(&owner);
            if bound != 0 {
                owner.retain(17).unwrap();
            }
            match actual.copy_reference(&reference) {
                Ok(index) => {
                    assert!(bound >= exact.retained_bytes);
                    assert_eq!(owner.usage().retained_bytes, exact.retained_bytes);
                    assert_eq!(
                        owner.usage().work_units + 1,
                        exact.work_units,
                        "direct native reference copy avoids the extra Value copy dispatch"
                    );
                    assert_eq!(index.0, 0);
                    assert_original_reference(actual.value(index).unwrap().unwrap(), &reference);
                }
                Err(ProjectionStop::Owned(BudgetStop::Limit(original))) => {
                    assert!(bound < exact.retained_bytes);
                    let attempted = if bound == 0 {
                        256
                    } else {
                        exact.retained_bytes
                    };
                    assert_eq!(
                        original,
                        LimitExceeded::new(
                            Setting::AnalysisRetainedBytes,
                            bound,
                            u128::from(attempted)
                        )
                    );
                    assert!(actual.values.is_empty(), "denied copy publishes no root");
                    assert!(owner.usage().retained_bytes <= bound);
                }
                Err(original) => panic!("original retention denial required: {original:?}"),
            }
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn reference_copy_keeps_work_cancel_and_original_arena_allocation_failures() {
        let (reference, _) = original_source_reference();
        let request = Cancel::new();
        let _counting = request.count_charges();
        // Work/cancellation use the complete copy entry, without arming the
        // allocator against its existing invocation-meter setup.
        for cancel in [false, true] {
            let owner = DiagnosticBudget::new(0, reference_copy_limits(), &request);
            if cancel {
                owner.cancel(filament_exact::CancelCause::Requested);
            }
            let mut actual = NativeValues::new(&owner);
            let stopped = actual.copy_reference(&reference);
            if cancel {
                assert!(matches!(
                    stopped,
                    Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                        filament_exact::CancelCause::Requested
                    )))
                ));
            } else {
                assert!(
                    matches!(stopped, Err(ProjectionStop::Owned(BudgetStop::Limit(original))) if original == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 256))
                );
            }
            assert!(actual.values.is_empty());
            assert_eq!(owner.usage().retained_bytes, 0);
            assert_eq!(request.tripped(), None);
        }
        let owner = DiagnosticBudget::new(
            1_000_000,
            ScalarLimits {
                work_units: 0,
                ..reference_copy_limits()
            },
            &request,
        );
        let mut actual = NativeValues::new(&owner);
        let Err(ProjectionStop::Owned(BudgetStop::Accounting(original))) =
            actual.copy_reference(&reference)
        else {
            panic!("native first work denial")
        };
        assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
        assert_eq!(original.limit, 0);
        assert_eq!(original.consumed, 0);
        assert_eq!(owner.usage().retained_bytes, 0);
        assert!(actual.values.is_empty());
        let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut actual = NativeValues::new(&owner);
        actual.retained.retain_reference(&reference).unwrap();
        // Complete the original logical prefix before arming: retain may
        // allocate invocation metadata and is not the physical kernel tested.
        owner.retain(8).expect("original root reference admission");
        let admitted = owner.usage().retained_bytes;
        // The SAME original physical leaf used immediately by reserve_root.
        // Native Clone/Arc::new retain their infallible contracts.
        fsv_failing_allocator::arm(0);
        let stopped = actual.reserve_root_buffer();
        let measured =
            fsv_failing_allocator::disarm().expect("the original allocator actually failed");
        let Err(ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        }))) = stopped
        else {
            panic!("original arena allocation failure")
        };
        assert_eq!(
            requested, measured,
            "the native request is neither a limit nor a guess"
        );
        assert!(actual.values.is_empty());
        assert_eq!(owner.usage().retained_bytes, admitted);
        assert_eq!(measured, core::mem::size_of::<Option<Arc<Value>>>());
        assert_eq!(request.charges(), 0);
    }

    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn producer_reference_preserves_explicit_origins_parents_and_original_root_bounds() {
        use super::super::bindings::Binding;
        use super::super::producer::{ProducerIndex, Producers, Site};
        use fsl_semantics::model::object_environment::ReferenceOriginLocus;
        let (reference, population) = original_source_reference();
        let legacy_value = Value::Reference(reference.clone());
        let request = Cancel::new();
        let probe = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut legacy = Producers::new(&probe);
        legacy
            .promote_borrowed(
                Site::Over,
                Some(&legacy_value),
                &ReferenceOrigins::default(),
                &[],
            )
            .unwrap();
        let exact = probe.usage();
        for bound in [
            0,
            exact.retained_bytes - 1,
            exact.retained_bytes,
            exact.retained_bytes + 1,
        ] {
            let owner = DiagnosticBudget::new(bound, reference_copy_limits(), &request);
            let mut producers = Producers::new(&owner);
            match producers.promote_reference(
                Site::Over,
                &reference,
                ReferenceOrigins::default(),
                &[],
            ) {
                Ok(index) => {
                    assert!(bound >= exact.retained_bytes);
                    assert_eq!(index.0, 0);
                    assert_eq!(owner.usage().retained_bytes, exact.retained_bytes);
                    assert_eq!(
                        owner.usage().work_units + 1,
                        exact.work_units,
                        "direct reference copy avoids the original Value clone dispatch"
                    );
                    assert_original_reference(producers.value(index).unwrap().unwrap(), &reference);
                }
                Err(ProjectionStop::Owned(BudgetStop::Limit(original))) => {
                    assert!(bound < exact.retained_bytes);
                    assert_eq!(
                        original,
                        LimitExceeded::new(
                            Setting::AnalysisRetainedBytes,
                            bound,
                            if bound == 0 {
                                256
                            } else {
                                u128::from(exact.retained_bytes)
                            }
                        )
                    );
                    assert!(
                        producers.value(ProducerIndex(0)).unwrap().is_none(),
                        "no denied producer is published"
                    );
                }
                Err(original) => panic!("actual producer owner denial: {original:?}"),
            }
        }
        let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut producers = Producers::new(&owner);
        let first = producers
            .promote_reference(Site::Over, &reference, ReferenceOrigins::default(), &[])
            .unwrap();
        let (_, absence) = producers.frame_value(first).unwrap().unwrap();
        assert!(absence.is_empty(), "caller-supplied absence never mints P");
        let actual_origins = producers
            .receiver_origins(&population)
            .expect("original declared-P constructor");
        let second = producers
            .promote_reference(
                Site::Activation,
                &reference,
                actual_origins,
                &[Binding::Produced(first)],
            )
            .unwrap();
        assert_eq!(producers.site(second).unwrap(), Some(Site::Activation));
        assert_eq!(
            producers.parents(second).unwrap().unwrap(),
            &[Binding::Produced(first)]
        );
        let (value, origins) = producers.frame_value(second).unwrap().unwrap();
        assert_original_reference(value.as_ref().unwrap(), &reference);
        assert_eq!(origins.population(), Some(&population));
        assert!(matches!(
            origins.locus(),
            Some(ReferenceOriginLocus::Receiver)
        ));
    }

    /// The real arena COPY path includes owned-byte work before copying;
    /// the ordinary promotion path moves the original buffer instead.
    #[trace("FR-226-AC-13")]
    #[test]
    fn native_owned_copy_work_bounds_precede_original_clone() {
        let source = Value::String("original é".into());
        let Value::String(text) = &source else {
            panic!("native String")
        };
        let original_pointer = text.as_ptr();
        let request = Cancel::new();
        let _polls = request.count_charges();
        let probe = DiagnosticBudget::new(65536, limits(), &request);
        NativeValues::new(&probe)
            .copy_from(&source)
            .expect("actual native copy");
        let exact = probe.usage();
        for bound in [
            0,
            exact.work_units - 1,
            exact.work_units,
            exact.work_units + 1,
        ] {
            let owner = DiagnosticBudget::new(
                65536,
                ScalarLimits {
                    work_units: bound,
                    ..limits()
                },
                &request,
            );
            let mut values = NativeValues::new(&owner);
            match values.copy_from(&source) {
                Ok(index) => {
                    assert!(bound >= exact.work_units);
                    assert_eq!(owner.usage(), exact);
                    let Some(Value::String(copied)) = values.values[index.0].as_deref() else {
                        panic!("original copied native String")
                    };
                    assert_eq!(copied, text);
                    assert_ne!(copied.as_ptr(), original_pointer);
                }
                Err(ProjectionStop::Owned(BudgetStop::Accounting(original))) => {
                    assert!(bound < exact.work_units);
                    assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                    assert_eq!(original.limit, bound);
                    assert!(values.values.is_empty());
                    assert!(owner.usage().work_units <= bound);
                }
                Err(other) => panic!("actual first native copy stop: {other:?}"),
            }
        }
        let moved_owner = DiagnosticBudget::new(65536, limits(), &request);
        let mut moved = NativeValues::new(&moved_owner);
        let native = String::from("original é");
        let original = native.as_ptr();
        let index = moved.promote(Value::String(native)).expect("original move");
        let Some(Value::String(actual)) = moved.values[index.0].as_deref() else {
            panic!("moved String")
        };
        assert_eq!(actual.as_ptr(), original);
        assert_eq!(moved_owner.usage().retained_bytes, exact.retained_bytes);
        assert_eq!(
            moved_owner.usage().work_units + 1 + u64::try_from(actual.len()).unwrap(),
            exact.work_units
        );
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn whole_runtime_copy_admission_keeps_original_native_data_and_shared_once_costs() {
        use filament_exact::OptionValue;
        let (reference, _) = original_source_reference();
        for source in [
            original_text_choice_source(),
            OptionValue::none(ValueType::Boolean),
            Value::Reference(reference),
        ] {
            let request = Cancel::new();
            let _polls = request.count_charges();
            let legacy_owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
            let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
            let mut legacy = NativeValues::new(&legacy_owner);
            let mut actual = NativeValues::new(&owner);
            let forward_owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
            let mut forward = super::super::producer::Producers::new(&forward_owner);
            for count in 1..=2 {
                // The existing real arena copy establishes the old full-input
                // schedule, plus its independent one8-byte root reference and
                // outer work step. The input-only hook creates neither.
                legacy.copy_from(&source).unwrap();
                actual.admit_value_copy(&source).unwrap();
                forward.admit_value_copy(&source).unwrap();
                assert_eq!(forward_owner.usage(), owner.usage());
                assert_eq!(
                    owner.usage().retained_bytes + count * 8,
                    legacy_owner.usage().retained_bytes
                );
                assert_eq!(
                    owner.usage().work_units + count,
                    legacy_owner.usage().work_units
                );
                assert!(
                    actual.values.is_empty(),
                    "admission itself never produces a root"
                );
                let copied = source.clone(); // only after original-owner admission
                match (&source, &copied) {
                    (Value::Text(original), Value::Text(copied)) => {
                        assert_eq!(copied.payload().as_str(), original.payload().as_str());
                        assert_eq!(
                            copied.payload().provenance(),
                            original.payload().provenance()
                        );
                        assert_eq!(copied.retained(), original.retained());
                        assert!(
                            matches!(copied.payload().provenance(), TextProvenance::SourceLiteral(spelling) if spelling.as_ref() == r#""\u0061""#)
                        );
                    }
                    (Value::Option(original), Value::Option(copied)) => {
                        assert!(ValueArc::ptr_eq(original, copied))
                    }
                    (Value::Reference(original), copied) => {
                        assert_original_reference(copied, original)
                    }
                    _ => panic!("the original native variant must survive its copy"),
                }
            }
            assert_eq!(request.charges(), 0);
            assert_eq!(request.tripped(), None);
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn whole_value_copy_zero_exact_bounds_and_canonical_hooks_preserve_first_native_stop() {
        use fsl_foundation::budget::DiagnosticPreparationBudget;
        let source = original_text_choice_source();
        let request = Cancel::new();
        let probe = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut old = NativeValues::new(&probe);
        old.copy_from(&source).unwrap();
        // One new arena handle is the only logical storage absent from a
        // whole COPY input. Its policy is independent of the native payload.
        let exact = probe.usage().retained_bytes - 8;
        for bound in [0, exact - 1, exact, exact + 1] {
            let owner = DiagnosticBudget::new(bound, reference_copy_limits(), &request);
            let mut actual = NativeValues::new(&owner);
            match actual.admit_value_copy(&source) {
                Ok(()) => {
                    assert!(bound >= exact);
                    assert_eq!(owner.usage().retained_bytes, exact);
                }
                Err(ProjectionStop::Owned(BudgetStop::Limit(original))) => {
                    assert!(bound < exact);
                    assert_eq!(
                        original,
                        LimitExceeded::new(
                            Setting::AnalysisRetainedBytes,
                            bound,
                            if bound == 0 { 256 } else { u128::from(exact) }
                        )
                    );
                }
                Err(original) => {
                    panic!("the original copy-input owner stop is required: {original:?}")
                }
            }
            assert!(actual.values.is_empty());
        }
        for cancelled in [false, true] {
            let owner = DiagnosticBudget::new(
                1_000_000,
                ScalarLimits {
                    work_units: 0,
                    ..reference_copy_limits()
                },
                &request,
            );
            if cancelled {
                owner.cancel(filament_exact::CancelCause::Requested);
            }
            let mut actual = NativeValues::new(&owner);
            let stopped = actual.admit_value_copy(&source);
            if cancelled {
                assert!(matches!(
                    stopped,
                    Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                        filament_exact::CancelCause::Requested
                    )))
                ));
                assert_eq!(owner.usage().retained_bytes, 0);
            } else {
                let Err(ProjectionStop::Owned(BudgetStop::Accounting(original))) = stopped else {
                    panic!("original whole-copy traversal work stop");
                };
                assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                assert_eq!(original.limit, 0);
                assert_eq!(original.consumed, 0);
                assert_eq!(original.next_charge, Integer::one());
                assert_eq!(
                    owner.usage().retained_bytes,
                    256 + 8,
                    "original root and first pending reference precede the denied walk charge"
                );
            }
            assert!(actual.values.is_empty());
        }
        let (reference, _) = original_source_reference();
        for reference_first in [false, true] {
            let owner = DiagnosticBudget::new(0, reference_copy_limits(), &request);
            let mut native = NativeValues::new(&owner);
            let mut admission = ConstructionAdmission {
                owner: &owner,
                retained: &mut native.retained,
                origins: super::OriginAdmission::ValueOnly,
                stopped: None,
            };
            let denied = if reference_first {
                admission.retain_reference_input(&reference)
            } else {
                admission.retain_value_input(&source)
            };
            assert!(denied.is_err());
            assert!(
                matches!(&admission.stopped, Some(ProjectionStop::Owned(BudgetStop::Limit(original))) if *original == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 256))
            );
            owner.cancel(filament_exact::CancelCause::Requested);
            assert!(admission.retain_value_input(&source).is_err());
            assert!(admission.retain_reference_input(&reference).is_err());
            assert!(
                matches!(&admission.stopped, Some(ProjectionStop::Owned(BudgetStop::Limit(original))) if *original == LimitExceeded::new(Setting::AnalysisRetainedBytes, 0, 256)),
                "later cancellation never overwrites the first original failure"
            );
            assert_eq!(owner.usage().retained_bytes, 0);
        }
        let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut native = NativeValues::new(&owner);
        let mut admission = ConstructionAdmission {
            owner: &owner,
            retained: &mut native.retained,
            origins: super::OriginAdmission::ValueOnly,
            stopped: None,
        };
        admission.retain_reference_input(&reference).unwrap();
        admission.retain_value_input(&source).unwrap();
        assert!(admission.stopped.is_none());
        assert!(native.values.is_empty());
    }

    fn original_runtime_origin_views(population: NodeKey) -> Vec<ReferenceOrigins> {
        use filament_semantic_value::admission::PathStep;
        use fsl_semantics::model::object_environment::{
            ReferenceOccurrence, ReferenceOriginLocus, UnavailableReferenceOrigin,
        };
        let path = vec![
            PathStep::Field("nested".to_owned()),
            PathStep::OptionValue,
            PathStep::Index(0),
        ];
        let original = ReferenceOrigins::from_parts(
            vec![ReferenceOccurrence {
                path: path.clone(),
                population,
            }],
            vec![UnavailableReferenceOrigin {
                path: vec![PathStep::Field("opaque".to_owned())],
                collection: filament_exact::CollectionKind::Set,
            }],
        )
        .with_locus(ReferenceOriginLocus::Parameter(
            "actual-parameter".to_owned(),
        ));
        let mut selected = original.clone();
        for step in &path {
            selected = selected.select(step);
        }
        vec![
            selected,
            original.select(&PathStep::Field("opaque".to_owned())),
        ]
    }

    fn assert_origin_copy(original: &ReferenceOrigins, copied: &ReferenceOrigins) {
        assert_eq!(copied.population(), original.population());
        assert_eq!(copied.locus(), original.locus());
        assert_eq!(copied.selected_path(), original.selected_path());
        assert_eq!(copied.occurrence_count(), original.occurrence_count());
        assert_eq!(copied.prefix_count(), original.prefix_count());
        assert_eq!(copied.unavailable_count(), original.unavailable_count());
        assert_eq!(
            copied.unavailable_selection(),
            original.unavailable_selection()
        );
    }

    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn runtime_origin_copies_keep_native_view_locus_unavailable_and_original_exact_cost() {
        use super::super::{origins::LogicalOriginRetention, producer::Producers};
        let (_, population) = original_source_reference();
        let request = Cancel::new();
        let _polls = request.count_charges();
        for original in original_runtime_origin_views(population) {
            let probe = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
            let mut old_origins = LogicalOriginRetention::new(&probe);
            let mut old_values = NativeValues::new(&probe);
            old_origins.retain(&original, &mut old_values).unwrap();
            let exact = probe.usage().retained_bytes;
            assert!(exact > 0);
            for bound in [0, exact - 1, exact, exact + 1] {
                // The EXISTING origin retainer establishes this bound's real
                // first denial/prefix; no parallel size formula is invented.
                let old_owner = DiagnosticBudget::new(bound, reference_copy_limits(), &request);
                let mut old_origins = LogicalOriginRetention::new(&old_owner);
                let mut old_values = NativeValues::new(&old_owner);
                let expected = old_origins.retain(&original, &mut old_values);
                let owner = DiagnosticBudget::new(bound, reference_copy_limits(), &request);
                let mut actual = Producers::new(&owner);
                let copied = actual.copy_origins(&original);
                assert_eq!(owner.usage(), old_owner.usage());
                match (expected, copied) {
                    (Ok(()), Ok(copied)) => {
                        assert!(bound >= exact);
                        assert_origin_copy(&original, &copied);
                    }
                    (Err(ProjectionStop::Owned(expected)), Err(ProjectionStop::Owned(actual))) => {
                        assert!(bound < exact);
                        assert_eq!(actual, expected);
                    }
                    (expected, actual) => {
                        panic!("original native owner behavior differs: {expected:?}/{actual:?}")
                    }
                }
            }
            let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
            owner.cancel(filament_exact::CancelCause::Requested);
            let mut actual = Producers::new(&owner);
            assert!(matches!(
                actual.copy_origins(&original),
                Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                    filament_exact::CancelCause::Requested
                )))
            ));
        }
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-9", "FR-226-AC-13")]
    #[test]
    fn runtime_frame_copy_preserves_source_literal_and_origin_view_on_the_same_owner() {
        use super::super::{
            bindings::Binding,
            producer::{Producers, Site},
        };
        let (reference, population) = original_source_reference();
        let origins = original_runtime_origin_views(population).remove(0);
        let request = Cancel::new();
        let _polls = request.count_charges();
        for (source, origins) in [
            (original_text_choice_source(), ReferenceOrigins::default()),
            (Value::Reference(reference), origins),
        ] {
            let expected = source.clone(); // fixture oracle, before this owner exists
            let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
            let mut actual = Producers::new(&owner);
            let first = actual
                .promote(Site::Start, Some(source), origins.clone(), &[])
                .unwrap();
            let second = actual
                .derive(Site::Activation, first, &[Binding::Produced(first)])
                .unwrap()
                .unwrap();
            let before = owner.usage();
            let (value, copied) = actual.frame_value(second).unwrap().unwrap();
            assert_origin_copy(&origins, &copied);
            match (value, &expected) {
                (Some(Value::Text(text)), Value::Text(original)) => {
                    assert_eq!(text.payload().as_str(), original.payload().as_str());
                    assert_eq!(text.payload().provenance(), original.payload().provenance());
                    assert_eq!(text.retained(), original.retained());
                }
                (Some(value), Value::Reference(original)) => {
                    assert_original_reference(&value, original)
                }
                _ => panic!("the original native data survives its actual frame copy"),
            }
            assert!(owner.usage().retained_bytes > before.retained_bytes);
            assert_eq!(
                actual.parents(second).unwrap().unwrap(),
                &[Binding::Produced(first)]
            );
            owner.cancel(filament_exact::CancelCause::Requested);
            assert!(matches!(
                actual.frame_value(second),
                Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                    filament_exact::CancelCause::Requested
                )))
            ));
        }
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
    }

    fn original_source_field_products() -> Vec<Arc<Vec<fsl_semantics::model::state::StateField>>> {
        use crate::simulation::sampled::world::{self, World};
        let model = world::gate("self.up", "self.up = x", "");
        let world = World::new(&model);
        let system = world.system();
        let mut products = Vec::new();
        system
            .try_for_each_prepared_field_product(
                &mut |_| Ok::<_, ()>(()),
                &mut |fields| {
                    // Original input preparation precedes the diagnostic owner.
                    products.push(Arc::clone(fields));
                    Ok(())
                },
                &mut |_| (),
            )
            .expect("actual successfully prepared native model fields");
        assert!(products.iter().any(|fields| !fields.is_empty()));
        products
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_model_field_backing_is_admitted_once_and_equal_owned_fields_are_distinct() {
        let fields = original_source_field_products()
            .into_iter()
            .find(|fields| !fields.is_empty())
            .expect("actual declared fields");
        let alias = Arc::clone(&fields);
        let separate = Arc::new(fields.as_ref().clone());
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut values = NativeValues::new(&owner);
        let original_holds = Arc::strong_count(&fields);
        values.retain_state_fields(&fields).unwrap();
        let first = owner.usage();
        assert!(first.retained_bytes > 0);
        assert_eq!(Arc::strong_count(&fields), original_holds + 1);
        values.retain_state_fields(&alias).unwrap();
        let repeated = owner.usage();
        let temporary = repeated.retained_bytes - first.retained_bytes;
        // A fresh traversal still owns its real temporary task slot. Shared
        // field payload and the ledger's strong pin are not admitted again.
        assert!(repeated.work_units > first.work_units);
        assert_eq!(Arc::strong_count(&fields), original_holds + 1);
        values.retain_state_fields(&fields).unwrap();
        let before_separate = owner.usage().retained_bytes;
        assert_eq!(before_separate - repeated.retained_bytes, temporary);
        values.retain_state_fields(&separate).unwrap();
        assert!(owner.usage().retained_bytes - before_separate > temporary);
        assert_eq!(Arc::strong_count(&separate), 2);
        drop(values);
        assert_eq!(Arc::strong_count(&fields), original_holds);
        assert_eq!(Arc::strong_count(&separate), 1);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn native_model_field_backing_zero_and_exact_bounds_preserve_first_owner_stop() {
        let fields = original_source_field_products()
            .into_iter()
            .find(|fields| !fields.is_empty())
            .expect("actual declared fields");
        let request = Cancel::new();
        let probe = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        NativeValues::new(&probe)
            .retain_state_fields(&fields)
            .unwrap();
        let measured = probe.usage();
        for bound in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let owner = DiagnosticBudget::new(bound, reference_copy_limits(), &request);
            let mut values = NativeValues::new(&owner);
            match values.retain_state_fields(&fields) {
                Ok(()) => {
                    assert!(bound >= measured.retained_bytes);
                    assert_eq!(owner.usage(), measured);
                }
                Err(ProjectionStop::Owned(BudgetStop::Limit(_))) => {
                    assert!(bound < measured.retained_bytes);
                    assert!(owner.usage().retained_bytes <= bound);
                }
                Err(original) => panic!("original owner stop: {original:?}"),
            }
        }
        let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        owner.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            NativeValues::new(&owner).retain_state_fields(&fields),
            Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                filament_exact::CancelCause::Requested
            )))
        ));
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_model_field_baseline_marks_original_backing_and_releases_only_dead_pin() {
        let fields = original_source_field_products()
            .into_iter()
            .find(|fields| !fields.is_empty())
            .expect("actual declared fields");
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, reference_copy_limits(), &request);
        let mut values = NativeValues::new(&owner);
        let mut origins = super::super::origins::LogicalOriginRetention::new(&owner);
        let original_holds = Arc::strong_count(&fields);
        values.retain_state_fields(&fields).unwrap();
        assert_eq!(Arc::strong_count(&fields), original_holds + 1);
        let live = [&fields];
        let baseline = BaselineRoots {
            references: &[],
            contracts: &[],
            enum_members: &[],
            origin_indices: &[],
            states: &[],
            origin_environments: &[],
            origin_writes: &[],
            fields: &live,
            values: &[],
            types: &[],
            nodes: &[],
            origins: &[],
        };
        values.collect(&[], &[], &baseline, &mut origins).unwrap();
        assert_eq!(Arc::strong_count(&fields), original_holds + 1);
        let after_live = owner.usage().retained_bytes;
        let baseline = BaselineRoots {
            references: &[],
            contracts: &[],
            enum_members: &[],
            origin_indices: &[],
            states: &[],
            origin_environments: &[],
            origin_writes: &[],
            fields: &[],
            values: &[],
            types: &[],
            nodes: &[],
            origins: &[],
        };
        values.collect(&[], &[], &baseline, &mut origins).unwrap();
        assert_eq!(Arc::strong_count(&fields), original_holds);
        assert!(
            owner.usage().retained_bytes >= after_live,
            "sweep never refunds cumulative ownership"
        );
        let before_retain = owner.usage().retained_bytes;
        values.retain_state_fields(&fields).unwrap();
        assert!(
            owner.usage().retained_bytes > before_retain,
            "a dead ledger entry grants no later free payload"
        );
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn diagnostic_continuation_reuses_cached_first_observation_after_root_validation() {
        use crate::simulation::sampled::world::{self, World};
        let input = world::gate("self.up", "self.up = x", "");
        let world = World::new(&input);
        let mut system = world.system();
        let first = system
            .precheck_observation()
            .expect("original first-state generation succeeds")
            .expect("actual first state");
        system
            .observation_of(first)
            .expect("ordinary original walker initializes its same native O cache");
        let Some(Ok(Some((_, original)))) = system.prepared_precheck_context() else {
            panic!("the original walker retained its exact first O");
        };
        let original = original as *const _ as usize;
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(100_000_000, reference_copy_limits(), &request);
        let mut producers = super::super::producer::Producers::new(&owner);
        let before_first = owner.usage();
        super::super::native::prepare_precheck_observation(
            &mut system,
            &mut producers,
            CONSTRUCTION_SESSION,
        )
        .unwrap_or_else(|_| panic!("existing O requires no new observation"));
        let after_first = owner.usage();
        assert_eq!(
            after_first.work_units - before_first.work_units,
            40,
            "the first registration validates and retains the original custody roots"
        );
        let Some(Ok(Some((_, retained)))) = system.prepared_precheck_context() else {
            panic!("the same original retained context");
        };
        assert_eq!(retained as *const _ as usize, original);
        let registered = owner.usage().retained_bytes;
        let before_second = owner.usage();
        super::super::native::prepare_precheck_observation(
            &mut system,
            &mut producers,
            CONSTRUCTION_SESSION,
        )
        .unwrap_or_else(|_| panic!("known original custody and O are reused"));
        let after_second = owner.usage();
        assert_eq!(
            after_second.work_units - before_second.work_units,
            5,
            "the repeated registration checks the already-known custody root identities"
        );
        let Some(Ok(Some((_, retained)))) = system.prepared_precheck_context() else {
            panic!("the same original retained context");
        };
        assert_eq!(retained as *const _ as usize, original);
        assert_eq!(
            after_second.retained_bytes,
            registered,
            "known custody roots and existing O incur no new retained payload fee"
        );
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn diagnostic_continuation_initializes_only_the_original_empty_o_slot_under_exact_owner_bounds()
    {
        use crate::simulation::sampled::world::{self, World};
        let input = world::gate("self.up", "self.up = x", "");
        let world = World::new(&input);
        let request = Cancel::new();
        let run = |bound| {
            let mut system = world.system();
            let _ = system
                .precheck_observation()
                .expect("original first-state generation succeeds")
                .expect("actual first state");
            assert!(
                system.prepared_precheck_context().is_none(),
                "ordinary O was not synthesized"
            );
            let mut fields = Vec::new();
            system
                .try_for_each_prepared_field_product(
                    &mut |_| Ok::<_, ()>(()),
                    &mut |product| {
                        fields.push(Arc::clone(product));
                        Ok(())
                    },
                    &mut |_| (),
                )
                .unwrap();
            let owner = DiagnosticBudget::new(bound, reference_copy_limits(), &request);
            let mut producers = super::super::producer::Producers::new(&owner);
            let mut result = Ok(());
            for fields in &fields {
                if let Err(original) = producers.retain_state_fields(fields) {
                    result = Err(super::super::native::Stop::Projection(original));
                    break;
                }
            }
            if result.is_ok() {
                result = super::super::native::prepare_precheck_observation(
                    &mut system,
                    &mut producers,
                    CONSTRUCTION_SESSION,
                );
            }
            let initialized = matches!(system.prepared_precheck_context(), Some(Ok(Some(_))));
            (result, initialized, owner.usage())
        };
        let (result, initialized, measured) = run(10_000_000);
        assert!(
            result.is_ok(),
            "the same original native observer completes"
        );
        assert!(initialized);
        assert!(measured.retained_bytes > 0);
        for bound in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let (result, initialized, actual) = run(bound);
            match result {
                Ok(()) => {
                    assert!(bound >= measured.retained_bytes);
                    assert!(initialized);
                    assert_eq!(actual, measured);
                }
                Err(super::super::native::Stop::Projection(ProjectionStop::Owned(
                    BudgetStop::Limit(_),
                ))) => {
                    assert!(bound < measured.retained_bytes);
                    assert!(
                        !initialized,
                        "denial does not cache O or pretend exhaustion"
                    );
                    assert!(actual.retained_bytes <= bound);
                }
                _ => panic!("original observer or first actual owner failure must survive"),
            }
        }
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn original_clock_codec_error_moves_through_first_stop_before_later_cancellation() {
        use fsl_semantics::model::clock_reference::identity::{IdentityError, PlaceIdentity};
        for deny_first in [false, true] {
            // Genuine original native parser refusal. This tests the owned
            // carrier and first-stop order, not reachability of an unexpected
            // error from the fixed Clock encoder grammar.
            let original = PlaceIdentity::decode("not-json", filament_canonical::Limits::new(4096))
                .expect_err("the actual complete Clock decoder rejects invalid JSON");
            assert!(matches!(&original, IdentityError::Malformed));
            let mut original = Some(original);
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(
                if deny_first { 0 } else { 1_000_000 },
                reference_copy_limits(),
                &request,
            );
            let mut values = NativeValues::new(&owner);
            let result = values.construct_value(
                &mut |_, _, admission| {
                    if deny_first {
                        assert!(admission.reserve(1).is_err());
                    }
                    let unwind = admission.preserve_clock_identity_failure(
                        original.take().expect("one original owned codec result"),
                    );
                    owner.cancel(filament_exact::CancelCause::Requested);
                    Err(unwind)
                },
                CONSTRUCTION_SESSION,
            );
            if deny_first {
                assert!(matches!(
                    result,
                    Err(ValueConstructionStop::Projection(ProjectionStop::Owned(
                        BudgetStop::Limit(_)
                    )))
                ));
            } else {
                assert!(matches!(
                    result,
                    Err(ValueConstructionStop::Projection(
                        ProjectionStop::ClockIdentity(IdentityError::Malformed)
                    ))
                ));
            }
            assert!(
                original.is_none(),
                "the native error moved once, never cloned or stringified"
            );
            assert_eq!(request.tripped(), None);
        }
    }
}

#[cfg(test)]
mod observation_stop_tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::budget::BudgetStop;
    use fsl_semantics::model::observation::{AdmissionFailure, ObservationPreparationError};
    use ix_trace_rs::trace;

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn original_observation_failure_moves_before_key_unwind_and_later_cancel() {
        let request = Cancel::new();
        let owner =
            DiagnosticBudget::new(100_000_000, super::super::source_tests::LIMITS, &request);
        let mut values = NativeValues::new(&owner);
        let result = values.with_admission(|admission| {
            let original = ObservationPreparationError::Native(AdmissionFailure::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "observation-control",
                    "original-cache-owner-failure",
                ),
            ));
            let _ = admission.preserve_observation_failure(original);
            owner.cancel(CancelCause::Deadline);
            let _ = admission.work(1);
        });
        let Err(ProjectionStop::ObservationPreparation(ObservationPreparationError::Native(
            AdmissionFailure::Fault(original),
        ))) = result
        else {
            panic!(
                "original owned observation error must precede generic unwind and late cancellation"
            )
        };
        assert_eq!(original.stage(), "observation-control");
        assert_eq!(original.invariant(), "original-cache-owner-failure");
        assert_eq!(owner.usage().retained_bytes, 0);

        let owner = DiagnosticBudget::new(0, super::super::source_tests::LIMITS, &request);
        let mut values = NativeValues::new(&owner);
        let result = values.with_admission(|admission| {
            let _ = admission.reserve(1);
            let _ =
                admission.preserve_observation_failure(ObservationPreparationError::Allocation {
                    requested: 71,
                });
        });
        assert!(matches!(
            result,
            Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
        ));
    }
}
