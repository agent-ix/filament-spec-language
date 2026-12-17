// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original diagnostic input owner used by native text preparation controls.

use filament_exact::{
    CancelCause, Charge, ChargePoint, EffectiveId, Integer, IntegerDecimalBudget, NodeKey,
    NodeKeyConstructionError, Reservation, ReservationDenied, UnitId, ValueType,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticPreparationBudget};

pub(super) struct Input {
    owner: DiagnosticBudget,
    stopped: Option<BudgetStop>,
    permissions: usize,
    cancel_on_permission: Option<(usize, CancelCause)>,
}

impl Input {
    pub(super) fn new(owner: &DiagnosticBudget) -> Self {
        Self {
            owner: owner.clone(),
            stopped: None,
            permissions: 0,
            cancel_on_permission: None,
        }
    }

    pub(super) fn stopped(&self) -> Option<&BudgetStop> {
        self.stopped.as_ref()
    }

    pub(super) fn permissions(&self) -> usize {
        self.permissions
    }

    fn admitted(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        result.map_err(|original| {
            if self.stopped.is_none() {
                self.stopped = Some(original);
            }
            ReservationDenied
        })
    }
}

impl Reservation for Input {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.admitted(
            self.owner
                .retain(u64::try_from(bytes).expect("fixture request fits")),
        )
    }
}

impl IntegerDecimalBudget for Input {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.admitted(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
        )
    }
}

impl DiagnosticPreparationBudget for Input {
    fn construct_type_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
        ) -> Result<filament_exact::ValueType, ReservationDenied>,
    ) -> Result<filament_exact::ValueType, ReservationDenied> {
        unreachable!("text preparation does not construct a descriptor")
    }

    fn retain_value_input(&mut self, _: &filament_exact::Value) -> Result<(), ReservationDenied> {
        unreachable!("text preparation does not copy a value")
    }

    fn retain_reference_input(
        &mut self,
        _: &filament_exact::ObjectReference,
    ) -> Result<(), ReservationDenied> {
        unreachable!("text preparation does not copy a reference")
    }

    fn retain_enum_members_input(
        &mut self,
        _: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), ReservationDenied> {
        unreachable!("text preparation does not copy an enum index")
    }

    fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
        unreachable!("text preparation does not copy a type")
    }

    fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
        unreachable!("text preparation does not copy a node")
    }

    fn retain_effective_input(&mut self, _: &EffectiveId) -> Result<(), ReservationDenied> {
        unreachable!("text preparation does not copy an effective ID")
    }

    fn retain_unit_input(&mut self, _: &UnitId) -> Result<(), ReservationDenied> {
        unreachable!("text preparation does not copy a unit")
    }

    fn permit_allocation(&mut self, _: usize) -> Result<(), ReservationDenied> {
        self.work(0)?;
        self.permissions += 1;
        if let Some((at, cause)) = self.cancel_on_permission {
            if self.permissions == at {
                self.owner.cancel(cause);
            }
        }
        Ok(())
    }

    fn construct_node_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
    ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
        unreachable!("text preparation does not construct a node")
    }
}
