// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original package-before-node equality precheck under the caller's budget.

use ix_trace_rs::implements;

use std::collections::BTreeSet;

use crate::wire_id::{
    compare_node_ids_with, visit_node_references_with, WireGraphPreparationError,
};
use filament_contract_model::{CheckedNodeId, CheckedSemanticNodeV2, CheckedTerm};
use filament_exact::IntegerDecimalBudget;

use super::super::{
    operation::{self, Model, Operation},
    BuildError, EqualityWitnessRefusal, WireIndex,
};

enum Seen<'id> {
    Existing(BTreeSet<CheckedNodeId>),
    Caller(Vec<&'id CheckedNodeId>),
}

struct Admission<'a> {
    caller: Option<&'a mut dyn IntegerDecimalBudget>,
    native: Option<&'a dyn super::super::native_index::NativeLookup>,
    failure: Option<BuildError>,
}

#[implements("FR-226-AC-13")]
fn push<'id>(
    budget: &mut dyn IntegerDecimalBudget,
    values: &mut Vec<&'id CheckedNodeId>,
    value: &'id CheckedNodeId,
) -> Result<(), WireGraphPreparationError> {
    budget
        .work(1)
        .map_err(|_| WireGraphPreparationError::Denied)?;
    budget
        .reserve(std::mem::size_of::<&CheckedNodeId>())
        .map_err(|_| WireGraphPreparationError::Denied)?;
    values.try_reserve_exact(1)?;
    values.push(value);
    Ok(())
}

impl Admission<'_> {
    #[implements("FR-752-AC-26")]
    fn retain_failure(&mut self, original: BuildError) -> WireGraphPreparationError {
        if self.failure.is_none() {
            self.failure = Some(original);
        }
        WireGraphPreparationError::Denied
    }
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: usize) -> Result<(), WireGraphPreparationError> {
        if let Some(native) = self.native {
            native
                .work(units)
                .map_err(|original| self.retain_failure(original.into()))?;
        }
        if let Some(caller) = &mut self.caller {
            caller
                .work(u64::try_from(units).map_err(|_| WireGraphPreparationError::SizeOverflow)?)
                .map_err(|_| WireGraphPreparationError::Denied)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<'id>(
        &mut self,
        values: &mut Vec<&'id CheckedNodeId>,
        id: &'id CheckedNodeId,
    ) -> Result<(), WireGraphPreparationError> {
        if let Some(native) = self.native {
            let funding = super::map_funding::MapFunding::Native(native);
            funding
                .work(1)
                .map_err(|original| self.retain_failure(original))?;
            funding
                .room(values)
                .map_err(|original| self.retain_failure(original))?;
            values.push(id);
            return Ok(());
        }
        match &mut self.caller {
            None => {
                values.push(id);
                Ok(())
            }
            Some(caller) => push(*caller, values, id),
        }
    }
    #[implements("FR-226-AC-13")]
    fn new_id<'id>(
        &mut self,
        seen: &mut Seen<'id>,
        id: &'id CheckedNodeId,
    ) -> Result<bool, WireGraphPreparationError> {
        self.work(1)?;
        match seen {
            Seen::Existing(seen) => Ok(seen.insert(id.clone())),
            Seen::Caller(seen) => {
                if let Some(native) = self.native {
                    for held in seen.iter() {
                        native
                            .work(1)
                            .map_err(|original| self.retain_failure(original.into()))?;
                        if native
                            .compare_ids(held, id)
                            .map_err(|original| self.retain_failure(original.into()))?
                            .is_eq()
                        {
                            return Ok(false);
                        }
                    }
                    self.push(seen, id)?;
                    return Ok(true);
                }
                let Some(caller) = &mut self.caller else {
                    unreachable!("a paid seen list retains its caller");
                };
                for held in seen.iter() {
                    caller
                        .work(1)
                        .map_err(|_| WireGraphPreparationError::Denied)?;
                    if compare_node_ids_with(held, id, *caller)?.is_eq() {
                        return Ok(false);
                    }
                }
                push(*caller, seen, id)?;
                Ok(true)
            }
        }
    }
    #[implements("FR-226-AC-13")]
    fn node<'wire>(
        &mut self,
        index: &WireIndex<'wire>,
        id: &CheckedNodeId,
    ) -> Result<Option<&'wire CheckedSemanticNodeV2>, WireGraphPreparationError> {
        if let Some(native) = self.native {
            return native
                .node(index.admitted, id)
                .map_err(|original| self.retain_failure(original.into()));
        }
        let Some(caller) = &mut self.caller else {
            return Ok(index.node(id));
        };
        for node in &index.admitted.resolved_graph().nodes {
            let candidate = &node.node_id;
            caller
                .work(1)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            if compare_node_ids_with(candidate, id, *caller)?.is_eq() {
                return Ok(Some(node));
            }
        }
        Ok(None)
    }
    #[implements("FR-226-AC-13")]
    fn references<'term>(
        &mut self,
        term: &'term CheckedTerm,
        pending: &mut Vec<&'term CheckedNodeId>,
    ) -> Result<(), WireGraphPreparationError> {
        if let Some(native) = self.native {
            for id in native
                .references(term)
                .map_err(|original| self.retain_failure(original.into()))?
            {
                self.push(pending, id)?;
            }
            return Ok(());
        }
        match &mut self.caller {
            None => {
                pending.extend(term.reference_targets());
                Ok(())
            }
            Some(caller) => visit_node_references_with(term, *caller, &mut |id, budget| {
                push(budget, pending, id)
            }),
        }
    }
    /// A missing sibling table is a node refusal. Continue with the other
    /// applicable tables so it cannot hide a package witness refusal.
    #[implements("FR-390-AC-67", "FR-226-AC-13")]
    fn dispatch<'walk, 'wire: 'walk>(
        &mut self,
        index: &WireIndex<'wire>,
        node: &CheckedSemanticNodeV2,
        pending: &mut Vec<&'walk CheckedNodeId>,
    ) -> Result<(), WireGraphPreparationError> {
        let Some(data) = index.admitted.checked_term_data() else {
            return Ok(());
        };
        for table in &data.dispatch_tables {
            self.work(1)?;
            let applies = match &mut self.caller {
                Some(caller) => {
                    compare_node_ids_with(&table.application, &node.node_id, *caller)?.is_eq()
                }
                None => table.application == node.node_id,
            };
            if !applies
                || table.occurrence.role
                    != filament_contract_model::CheckedOccurrenceRole::Expression
            {
                continue;
            }
            self.work(node.occurrences.len())?;
            if node.occurrences.contains(&table.occurrence) {
                for target in operation::dispatch_targets(table) {
                    self.push(pending, target)?;
                }
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn refusal(
        &mut self,
        index: &WireIndex<'_>,
        id: &CheckedNodeId,
    ) -> Result<Option<EqualityWitnessRefusal>, WireGraphPreparationError> {
        if self.native.is_some() {
            return match index.equality_decision_ref_using(id, None) {
                Ok(_) => Ok(None),
                Err(BuildError::Equality(original)) => Ok(Some(original)),
                Err(original) => Err(self.retain_failure(original)),
            };
        }
        let Some(caller) = &mut self.caller else {
            return Ok(match index.equality_decision_ref_using(id, None) {
                Err(BuildError::Equality(refusal)) => Some(refusal),
                _ => None,
            });
        };
        // Read the original immutable witness result. A successful decision
        // needs no data clone merely to establish that it is not a refusal.
        for (candidate, decision) in index.equality.iter() {
            caller
                .work(1)
                .map_err(|_| WireGraphPreparationError::Denied)?;
            if compare_node_ids_with(candidate, id, *caller)?.is_eq() {
                return Ok(decision.as_ref().err().copied());
            }
        }
        Ok(Some(EqualityWitnessRefusal::Unknown))
    }
}

#[implements("FR-226-AC-13")]
pub(in crate::reader_protocol_projection) fn refusal_existing(
    index: &WireIndex<'_>,
    root: &CheckedNodeId,
) -> Option<EqualityWitnessRefusal> {
    refusal_using(
        index,
        root,
        &mut Admission {
            caller: None,
            native: None,
            failure: None,
        },
    )
    .expect("the ordinary equality precheck has no caller-admission failure")
}

#[implements("FR-226-AC-13")]
pub(in crate::reader_protocol_projection) fn refusal_with(
    index: &WireIndex<'_>,
    root: &CheckedNodeId,
    caller: &mut dyn IntegerDecimalBudget,
) -> Result<Option<EqualityWitnessRefusal>, WireGraphPreparationError> {
    refusal_using(
        index,
        root,
        &mut Admission {
            caller: Some(caller),
            native: None,
            failure: None,
        },
    )
}

#[implements(
    "FR-226-AC-13",
    "FR-940-AC-70",
    "FSpec-FR-322-AC-481",
    "FR-390-AC-41",
    "FR-390-AC-67"
)]
fn refusal_using<'walk, 'wire: 'walk>(
    index: &'walk WireIndex<'wire>,
    root: &'walk CheckedNodeId,
    admission: &mut Admission<'_>,
) -> Result<Option<EqualityWitnessRefusal>, WireGraphPreparationError> {
    let mut seen = if admission.caller.is_some() || admission.native.is_some() {
        Seen::Caller(Vec::new())
    } else {
        Seen::Existing(BTreeSet::new())
    };
    let mut pending = Vec::new();
    admission.push(&mut pending, root)?;
    let mut first = None;
    while let Some(id) = pending.pop() {
        admission.work(1)?;
        if !admission.new_id(&mut seen, id)? {
            continue;
        }
        let Some(node) = admission.node(index, id)? else {
            continue;
        };
        admission.references(&node.body, &mut pending)?;
        let CheckedTerm::Application { operation, .. } = &node.body else {
            continue;
        };
        let Some(identity) = operation.identity() else {
            continue;
        };
        admission.work(identity.len())?;
        match operation::resolve(identity) {
            Some(Operation::Equality(..)) => {
                if let Some(refusal) = admission.refusal(index, id)? {
                    first.get_or_insert(refusal);
                }
            }
            Some(Operation::Model(Model::DispatchCall)) => {
                admission.dispatch(index, node, &mut pending)?
            }
            _ => {}
        }
    }
    Ok(first)
}

#[implements("FR-752-AC-26")]
pub(in crate::reader_protocol_projection) fn refusal_native(
    index: &WireIndex<'_>,
    root: &CheckedNodeId,
    native: &dyn super::super::native_index::NativeLookup,
) -> Result<Option<EqualityWitnessRefusal>, BuildError> {
    let mut admission = Admission {
        caller: None,
        native: Some(native),
        failure: None,
    };
    let result = refusal_using(index, root, &mut admission);
    if let Some(original) = admission.failure {
        return Err(original);
    }
    result.map_err(|original| {
        if matches!(original, WireGraphPreparationError::Denied) {
            BuildError::Preparation
        } else {
            native.codec_failure(original).into()
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        Charge, ChargePoint, Integer, Reservation, ReservationDenied, ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use ix_trace_rs::trace;

    struct Caller<'a> {
        owner: &'a DiagnosticBudget,
        stopped: Option<BudgetStop>,
    }
    impl Caller<'_> {
        fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            result.map_err(|original| {
                if self.stopped.is_none() {
                    self.stopped = Some(original);
                }
                ReservationDenied
            })
        }
    }
    impl Reservation for Caller<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture request fits")),
            )
        }
    }
    impl IntegerDecimalBudget for Caller<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
            )
        }
    }

    #[trace("FR-390-AC-67", "FR-226-AC-13")]
    #[test]
    fn strict_admitted_nominal_reference_walk_keeps_original_targets_at_exact_bounds() {
        // The real strict reader supplies specialized/nominal bodies as well
        // as ordinary application, aggregate and reference terms. The public
        // legacy native API is the existing reference-order policy oracle;
        // this tests the FSL admission adapter, not a second term walker.
        let (nodes, _) = crate::read::tests::admitted_fixture_graph(
            "fixtures/positive-state-transition.json",
            None,
        );
        assert!(nodes
            .iter()
            .any(|node| node.semantic_form.as_ref() == "operation_anchor"));
        assert!(nodes
            .iter()
            .any(|node| node.semantic_form.as_ref() == "state_clause"));
        let expected: Vec<_> = nodes
            .iter()
            .map(|node| node.body.reference_targets())
            .collect();
        assert!(expected.iter().any(|targets| targets.len() > 1));
        let run = |retained, work| {
            let cancel = filament_exact::Cancel::new();
            let _counting = cancel.count_charges();
            let owner = DiagnosticBudget::new(
                retained,
                ScalarLimits {
                    integer_bits: 64,
                    decimal_digits: 64,
                    scale_expansion: 64,
                    text_input_bytes: 1_000_000,
                    text_scalars: 1_000_000,
                    normalized_scalars: 1_000_000,
                    unit_edges: 1_000_000,
                    value_occurrences: 1_000_000,
                    work_units: work,
                    result_units: 1_000_000,
                    projection_bytes: 1_000_000,
                },
                &cancel,
            );
            let mut caller = Caller {
                owner: &owner,
                stopped: None,
            };
            let result = (|| {
                let mut actual = Vec::new();
                for node in &nodes {
                    caller
                        .work(1)
                        .map_err(|_| WireGraphPreparationError::Denied)?;
                    let mut found = Vec::new();
                    visit_node_references_with(&node.body, &mut caller, &mut |id, budget| {
                        push(budget, &mut found, id)
                    })?;
                    caller
                        .reserve(std::mem::size_of::<Vec<&CheckedNodeId>>())
                        .map_err(|_| WireGraphPreparationError::Denied)?;
                    actual.try_reserve_exact(1)?;
                    actual.push(found);
                }
                Ok::<_, WireGraphPreparationError>(actual)
            })();
            assert_eq!(cancel.charges(), 0);
            (result, owner.usage(), caller.stopped)
        };
        let (result, measured, stopped) = run(1_000_000, 1_000_000);
        assert_eq!(result.unwrap(), expected);
        assert!(stopped.is_none());
        assert!(measured.retained_bytes > 0);
        assert!(measured.work_units > 0);
        for retained in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let (result, used, stopped) = run(retained, 1_000_000);
            if retained < measured.retained_bytes {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Limit(original)) = stopped else {
                    panic!("original retained-byte stop");
                };
                assert_eq!(
                    original.setting(),
                    fsl_foundation::Setting::AnalysisRetainedBytes
                );
                assert_eq!(original.configured_bound(), retained);
                assert!(used.retained_bytes <= retained);
            } else {
                assert_eq!(result.unwrap(), expected);
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
        for work in [
            0,
            measured.work_units - 1,
            measured.work_units,
            measured.work_units + 1,
        ] {
            let (result, used, stopped) = run(1_000_000, work);
            if work < measured.work_units {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original native work stop");
                };
                assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                assert_eq!(original.limit, work);
                assert!(used.work_units <= work);
            } else {
                assert_eq!(result.unwrap(), expected);
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
    }
}
