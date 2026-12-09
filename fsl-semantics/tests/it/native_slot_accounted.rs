// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verify native slot accounting preserves its typed admission result.

use std::sync::Arc;

use filament_contract_model::NativeJoinBudget;
use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment, CheckedOperandEntry};
use filament_exact::{
    Cancel, CancelCause, Charge, ChargePoint, EffectiveId, Integer, IntegerDecimalBudget, NodeKey,
    NodeKeyConstructionError, ObjectReference, Reservation, ReservationDenied, ScalarLimits,
    UnitId, Value, ValueType,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::budget::{DiagnosticBudget, DiagnosticPreparationBudget};
use fsl_semantics::check::wire_id::WireGraph;
use ix_trace_rs::trace;

struct Admission<'a> {
    owner: &'a DiagnosticBudget,
}

impl Reservation for Admission<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.owner
            .retain(u64::try_from(bytes).expect("test reservation fits u64"))
            .map_err(|_| ReservationDenied)
    }
}

impl IntegerDecimalBudget for Admission<'_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.owner
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
            .map_err(|_| ReservationDenied)
    }
}

impl DiagnosticPreparationBudget for Admission<'_> {
    fn retain_value_input(&mut self, _: &Value) -> Result<(), ReservationDenied> {
        unreachable!("the test graph has no value input")
    }
    fn retain_reference_input(&mut self, _: &ObjectReference) -> Result<(), ReservationDenied> {
        unreachable!("the test graph has no reference input")
    }
    fn retain_enum_members_input(
        &mut self,
        _: &filament_semantic_value::enumeration::EnumMemberIndex,
    ) -> Result<(), ReservationDenied> {
        unreachable!("the test graph has no enum input")
    }
    fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
        unreachable!("the test graph has no type input")
    }
    fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
        unreachable!("the test graph constructs node keys")
    }
    fn retain_effective_input(&mut self, _: &EffectiveId) -> Result<(), ReservationDenied> {
        unreachable!("the test graph has no effective identity input")
    }
    fn retain_unit_input(&mut self, _: &UnitId) -> Result<(), ReservationDenied> {
        unreachable!("the test graph has no unit input")
    }
    fn permit_allocation(&mut self, _: usize) -> Result<(), ReservationDenied> {
        self.work(0)
    }
    fn construct_type_input(
        &mut self,
        _: &mut dyn FnMut(
            &mut dyn DiagnosticPreparationBudget,
        ) -> Result<ValueType, ReservationDenied>,
    ) -> Result<ValueType, ReservationDenied> {
        unreachable!("the test graph has no type constructor")
    }
    fn construct_node_input(
        &mut self,
        build: &mut dyn FnMut(
            &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
        )
            -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
    ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
        let this = std::cell::RefCell::new(self);
        build(&mut |requested| this.borrow_mut().permit_allocation(requested))
    }
}

fn id(_name: &str, path: Vec<CheckedNodePathSegment>) -> CheckedNodeId {
    CheckedNodeId {
        package: Arc::from("slot-accounted"),
        path,
        ordinal: 0,
    }
}

#[trace("FSpec-FR-492-AC-19", "FR-620-AC-21")]
#[test]
fn accounted_projection_resolves_slots_from_caller_funded_graph() {
    let root = id(
        "root",
        vec![
            CheckedNodePathSegment::Name(Arc::from("root")),
            CheckedNodePathSegment::Operand(0),
        ],
    );
    let leaf = id(
        "leaf",
        vec![CheckedNodePathSegment::Name(Arc::from("leaf"))],
    );
    let ids = [root.clone(), leaf];
    let rows = [vec![CheckedOperandEntry::Node(1)], Vec::new()];

    let cancel = Cancel::new();
    let owner = DiagnosticBudget::new(
        1_000_000,
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 1_000_000,
            text_scalars: 1_000_000,
            normalized_scalars: 1_000_000,
            unit_edges: 1_000_000,
            value_occurrences: 1_000_000,
            work_units: 1_000_000,
            result_units: 1_000_000,
            projection_bytes: 1_000_000,
        },
        &cancel,
    );
    let mut admission = Admission { owner: &owner };
    let graph = WireGraph::try_with_operand_rows(ids.iter(), &rows, &mut admission)
        .expect("caller-funded graph resolves its own slot rows");

    let input = serde_json::to_value(root).expect("node id is plain JSON");
    let mut native = NativeJoinBudget::new(1_000_000, 1_000_000);
    let projected = graph
        .structural_value_accounted(&input, &mut native, IdentityLimits::default(), &cancel)
        .expect("accounted projection resolves the caller-owned slot index");
    assert_eq!(projected, graph.structural_value(&input).unwrap());
    assert_eq!(cancel.cause(), None);
    cancel.cancel(CancelCause::Requested);
}
