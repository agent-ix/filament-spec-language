// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's view of checked-graph data consumed by model footprints.

use std::collections::BTreeSet;

use crate::model::footprint::{
    FootprintAdmission, FootprintBudget, FootprintDerivationError, FootprintGraph,
};
use filament_checked::CheckedNode;
use ix_trace_rs::implements;

use super::SourceCheckedGraph;

impl FootprintGraph for SourceCheckedGraph {
    fn footprint_types(&self) -> &filament_semantic_value::declaration::TypeEnvironment {
        self.scope().types()
    }

    fn footprint_state_clauses(
        &self,
    ) -> &[filament_checked::model::state_clause::CheckedStateClause] {
        self.checked().state_clauses()
    }

    #[implements("FR-155-AC-2")]
    fn footprint_function_body(&self, index: usize) -> Option<CheckedNode<'_>> {
        self.checked()
            .functions()
            .function_state(index)
            .map(|state| state.body())
    }

    #[implements("FR-155-AC-2")]
    fn footprint_dispatch_functions(&self, application: CheckedNode<'_>) -> Option<Vec<usize>> {
        let application_key = self.checked().node_key(application)?.clone();
        let decision = self
            .dispatch_producer_decisions()
            .get(&(application_key, application.location().clone()))?;
        let mut functions = BTreeSet::new();
        for (_, candidate) in decision.table.entries() {
            functions.insert(candidate.body());
            functions.extend(candidate.precondition_clauses().iter().copied());
        }
        Some(functions.into_iter().collect())
    }

    #[implements("FR-155-AC-2", "FR-226-AC-13")]
    fn footprint_dispatch_functions_with_budget(
        &self,
        application: CheckedNode<'_>,
        budget: &mut dyn FootprintBudget,
    ) -> Result<Option<Vec<usize>>, FootprintDerivationError> {
        let admission = FootprintAdmission::new(budget);
        admission.work(1)?;
        let Some(application_key) = self.checked().node_key(application) else {
            return Ok(None);
        };
        let application_location = application.location();
        for ((candidate, location), decision) in self.dispatch_producer_decisions() {
            admission.work(1)?;
            admission.admit_node_comparisons(application_key, candidate, 1)?;
            if candidate != application_key {
                continue;
            }
            if !crate::model::footprint::location_equal_with_work(
                location,
                application_location,
                &mut |units| admission.visit(units),
            )? {
                continue;
            }
            let mut functions = Vec::new();
            for (_, candidate) in decision.table.entries() {
                admission.work(1)?;
                insert_function(&mut functions, candidate.body(), &admission)?;
                for function in candidate.precondition_clauses() {
                    admission.work(1)?;
                    insert_function(&mut functions, *function, &admission)?;
                }
            }
            return Ok(Some(functions));
        }
        Ok(None)
    }
}

#[implements("FR-226-AC-13")]
fn insert_function(
    functions: &mut Vec<usize>,
    function: usize,
    admission: &FootprintAdmission<'_>,
) -> Result<(), FootprintDerivationError> {
    let mut at = functions.len();
    for (index, candidate) in functions.iter().enumerate() {
        admission.work(1)?;
        match candidate.cmp(&function) {
            std::cmp::Ordering::Equal => return Ok(()),
            std::cmp::Ordering::Greater => {
                at = index;
                break;
            }
            std::cmp::Ordering::Less => {}
        }
    }
    admission.work(functions.len() - at)?;
    admission.push(functions, function)?;
    functions[at..].rotate_right(1);
    Ok(())
}
