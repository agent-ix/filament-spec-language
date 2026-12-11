// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite caller-funded traversal order and original denial prefixes.

use filament_exact::{Charge, ChargePoint, Integer, NodeKey, ScalarLimits};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use ix_trace_rs::trace;
use std::collections::BTreeSet;

use crate::check::SourceCheckedGraph;

#[trace("FR-226-AC-13")]
#[test]
fn funded_diagnostic_visitation_keeps_canonical_order_and_first_denial() {
    use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied};
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};

    struct Admission<'a> {
        owner: &'a DiagnosticBudget,
        first: Option<BudgetStop>,
        comparisons: Vec<NodeKey>,
    }
    impl Admission<'_> {
        fn finish(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            if let Err(original) = result {
                if self.first.is_none() {
                    self.first = Some(original);
                }
                return Err(ReservationDenied);
            }
            Ok(())
        }
    }
    impl Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            let result = self
                .owner
                .retain(u64::try_from(bytes).expect("fixture bytes"));
            self.finish(result)
        }
    }
    impl IntegerDecimalBudget for Admission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            let result = self
                .owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)));
            self.finish(result)
        }
    }
    impl crate::model::footprint::FootprintBudget for Admission<'_> {
        fn admit_node_comparisons(
            &mut self,
            left: &NodeKey,
            _: &NodeKey,
            count: usize,
        ) -> Result<(), ReservationDenied> {
            self.work(u64::try_from(count).expect("actual comparison count"))?;
            self.comparisons.push(left.clone());
            Ok(())
        }
    }
    let limits = |work_units| ScalarLimits {
        integer_bits: 4096,
        decimal_digits: 4096,
        scale_expansion: 4096,
        text_input_bytes: 4096,
        text_scalars: 4096,
        normalized_scalars: 4096,
        unit_edges: 4096,
        value_occurrences: 4096,
        work_units,
        result_units: 4096,
        projection_bytes: 1_000_000,
    };
    let visit = |graph: &SourceCheckedGraph, work| {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(work), &request);
        let mut admission = Admission {
            owner: &owner,
            first: None,
            comparisons: Vec::new(),
        };
        let mut rows = Vec::new();
        let result = graph.checked().try_for_each_diagnostic_point(
            &mut crate::model::footprint::GraphFootprint(&mut admission),
            &mut |location, occurrence, budget| {
                budget
                    .0
                    .work(u64::try_from(location.depth()).expect("fixture depth") + 1)?;
                rows.push((
                    location.clone(),
                    occurrence.map(|(key, origin)| (key.clone(), origin.clone())),
                ));
                Ok::<_, ReservationDenied>(())
            },
        );
        (
            result,
            owner.usage(),
            admission.first,
            rows,
            admission.comparisons,
        )
    };
    let mut completed = None;
    let mut denied = None;
    for reverse in [false, true] {
        let mut graph =
            crate::check::depth_forms::declarations(crate::check::depth_forms::Form::Add, 3)
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &crate::check::test_support::ZeroRewardEvaluator,
                )
                .expect("the original checked arithmetic fixture");
        let mut nodes: Vec<_> = graph.semantic_graph.nodes.drain().collect();
        if reverse {
            nodes.reverse();
        }
        graph.semantic_graph.nodes = nodes.into_iter().collect();
        // The checked graph's projection is derived again from the reordered
        // nodes.
        graph.bind_step_relations(Vec::new());
        let keys: BTreeSet<_> = graph.semantic_graph.nodes.keys().cloned().collect();
        assert_eq!(graph.semantic_graph.order.len(), keys.len());
        assert_eq!(
            graph
                .semantic_graph
                .order
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>(),
            keys
        );
        let target = graph
            .semantic_graph
            .order
            .last()
            .expect("actual lowered key");
        let count = u64::try_from(keys.len()).expect("fixture node count");
        for work in [4, 2 * count + 1, 2 * count + 2] {
            let request = Cancel::new();
            let owner = DiagnosticBudget::new(1_000_000, limits(work), &request);
            let mut admission = Admission {
                owner: &owner,
                first: None,
                comparisons: Vec::new(),
            };
            let found = graph.checked().semantic_graph().node_with_budget(
                target,
                &mut crate::model::footprint::GraphFootprint(&mut admission),
            );
            if work == 4 {
                assert!(found.is_err());
                assert_eq!(admission.comparisons, graph.semantic_graph.order[..1]);
                assert!(
                    matches!(admission.first, Some(BudgetStop::Accounting(ref original))
                    if original.limit == 4 && original.consumed == 4
                        && original.next_charge == Integer::from(1_u64)
                        && original.charge_point == ChargePoint::GraphEdge)
                );
            } else {
                assert_eq!(admission.comparisons, graph.semantic_graph.order);
                assert_eq!(found.is_ok(), work == 2 * count + 2);
                assert_eq!(owner.usage().work_units, work);
            }
        }
        let full = visit(&graph, 1_000_000);
        assert!(full.0.is_ok());
        assert!(full.2.is_none());
        let mut expected: Vec<_> = graph
            .occurrences()
            .map(|(_, _, location)| location.clone())
            .collect();
        expected.sort();
        expected.dedup();
        assert!(expected.len() > 1);
        assert_eq!(
            full.3
                .iter()
                .map(|(location, _)| location.clone())
                .collect::<Vec<_>>(),
            expected
        );
        let stopped = visit(&graph, full.1.work_units / 2);
        assert!(stopped.0.is_err());
        assert!(matches!(stopped.2, Some(BudgetStop::Accounting(_))));
        assert!(expected.starts_with(
            &stopped
                .3
                .iter()
                .map(|(location, _)| location.clone())
                .collect::<Vec<_>>()
        ));
        if let Some(previous) = &completed {
            assert_eq!(previous, &(full.1, full.3, full.4));
        } else {
            completed = Some((full.1, full.3, full.4));
        }
        if let Some(previous) = &denied {
            assert_eq!(previous, &(stopped.1, stopped.2, stopped.3, stopped.4));
        } else {
            denied = Some((stopped.1, stopped.2, stopped.3, stopped.4));
        }
    }
}
