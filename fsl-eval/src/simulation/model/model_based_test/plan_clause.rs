// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native temporal clause readings for model behaviours and operation plans.

use std::collections::BTreeMap;

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_exact::{Meter, Value};
use filament_semantic_value::catalog::Category;
use ix_trace_rs::implements;

use super::{ClauseReading, ModelBasedTestError};
use crate::simulation::model::{ClauseLetters, ModelSimState, ModelSystem};

/// Read a completed operation plan under its clause's original profile.
/// Step-counting plans repeat their final state forever, even when another
/// operation is enabled there; a model behaviour's finite boundary is separate.
///
/// # Errors
/// As [`super::read_clause`], including an unsupported temporal reading.
#[implements("FR-1012-AC-15")]
pub fn read_plan_clause(
    system: &ModelSystem<'_>,
    node: &CheckedTemporalClauseNode,
    states: &[ModelSimState],
    meter: &mut Meter,
) -> Result<ClauseReading, ModelBasedTestError> {
    use filament_checked::model::temporal::TemporalProfile;

    let boundary = match node.clause().profile() {
        TemporalProfile::EventPositionFalseExtension | TemporalProfile::InfiniteTrace => {
            ClauseBoundary::PlanStutter
        }
        TemporalProfile::FixedSampleFalseExtension
        | TemporalProfile::TimestampedEventFiniteWindow
        | TemporalProfile::Timed => ClauseBoundary::ModelClosed,
    };
    read_clause_with_boundary(system, node, states, boundary, meter)
}

#[derive(Clone, Copy)]
pub(super) enum ClauseBoundary {
    Open,
    ModelClosed,
    PlanStutter,
}

#[implements("FR-1012-AC-15")]
pub(super) fn read_clause_with_boundary(
    system: &ModelSystem<'_>,
    node: &CheckedTemporalClauseNode,
    states: &[ModelSimState],
    boundary: ClauseBoundary,
    meter: &mut Meter,
) -> Result<ClauseReading, ModelBasedTestError> {
    let undetermined = |outcome: String| ModelBasedTestError::ClauseUndetermined {
        clause: node.clause().name().to_owned(),
        outcome,
    };
    let len = u64::try_from(states.len()).map_err(|_| undetermined("trace length".to_owned()))?;
    let instances = system.instances(&node.clause().over().1)?;
    let mut reading = ClauseReading::Holds;
    for instance in instances {
        let mut letters = system.clause_letters(node)?;
        let mut temporal_letters = ModelTemporalLetters {
            letters: &mut letters,
            instance,
            states,
            node,
            capture_values: BTreeMap::new(),
            selected_activation: None,
        };
        let outcome = match boundary {
            ClauseBoundary::PlanStutter => crate::temporal::evaluate_plan_stutter(
                node.clause(),
                len,
                &mut temporal_letters,
                meter,
            )?,
            ClauseBoundary::ModelClosed
                if node.clause().profile()
                    == filament_checked::model::temporal::TemporalProfile::InfiniteTrace =>
            {
                crate::temporal::evaluate(
                    node.clause(),
                    crate::temporal::TemporalTrace::Lasso {
                        prefix: len.saturating_sub(1),
                        loop_len: 1,
                    },
                    &mut temporal_letters,
                    meter,
                )?
            }
            ClauseBoundary::ModelClosed => crate::temporal::evaluate(
                node.clause(),
                crate::temporal::TemporalTrace::Finite { len },
                &mut temporal_letters,
                meter,
            )?,
            ClauseBoundary::Open => crate::temporal::evaluate_open_prefix(
                node.clause(),
                len,
                &mut temporal_letters,
                meter,
            )?,
        };
        if let crate::temporal::TemporalOutcome::Incomplete(incomplete) = &outcome {
            return Ok(ClauseReading::Incomplete {
                counter: incomplete.limit_kind.as_str(),
                value: incomplete.limit,
            });
        }
        match outcome.category() {
            Category::Success => {}
            Category::Violation => return Ok(ClauseReading::Violated),
            Category::Undefined
            | Category::Pending
            | Category::Indeterminate
            | Category::Inconclusive => reading = ClauseReading::Undecided,
            _ => return Err(undetermined(format!("{outcome:?}"))),
        }
    }
    Ok(reading)
}

pub(super) struct ModelTemporalLetters<'l, 's, 'a> {
    pub(super) letters: &'l mut ClauseLetters<'s, 'a>,
    pub(super) instance: crate::model_subject::ModelInstance,
    pub(super) states: &'l [ModelSimState],
    pub(super) node: &'l CheckedTemporalClauseNode,
    /// Capture values fixed at each origin or activating position.
    pub(super) capture_values: BTreeMap<u64, Vec<Value>>,
    /// The on-each activation whose captures subsequent atoms read.
    pub(super) selected_activation: Option<u64>,
}

impl ModelTemporalLetters<'_, '_, '_> {
    fn state(
        &self,
        position: crate::temporal::TemporalPosition,
    ) -> Result<&ModelSimState, crate::temporal::LetterStop> {
        let index = usize::try_from(position.index()).map_err(|_| {
            crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "temporal-position-fits-trace",
                ),
            )
        })?;
        self.states.get(index).ok_or_else(|| {
            crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "temporal-position-is-in-trace",
                ),
            )
        })
    }
}

impl crate::temporal::TemporalLetters for ModelTemporalLetters<'_, '_, '_> {
    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        position: crate::temporal::TemporalPosition,
        meter: &mut Meter,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        let capture_position = match self.node.clause().capture_site() {
            filament_checked::model::temporal::CaptureSite::Origin => 0,
            filament_checked::model::temporal::CaptureSite::Never => position.index(),
            filament_checked::model::temporal::CaptureSite::Activations => {
                self.selected_activation.unwrap_or_else(|| position.index())
            }
        };
        let captures = self
            .capture_values
            .get(&capture_position)
            .map_or(&[][..], Vec::as_slice);
        self.letters
            .atom_with_captures(atom, &self.instance, self.state(position)?, captures, meter)
            .map_err(Into::into)
    }

    fn activation(
        &mut self,
        position: crate::temporal::TemporalPosition,
        meter: &mut Meter,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        crate::model_subject::ModelLetters::activation(
            self.letters,
            &self.instance,
            self.state(position)?,
            meter,
        )
        .map_err(Into::into)
    }

    fn captures(
        &mut self,
        position: crate::temporal::TemporalPosition,
        meter: &mut Meter,
    ) -> Result<crate::temporal::CaptureReading, crate::temporal::LetterStop> {
        let (reading, values) = self
            .letters
            .captures_with_values(&self.instance, self.state(position)?, meter)
            .map_err(crate::temporal::LetterStop::from)?;
        self.capture_values.insert(position.index(), values);
        Ok(reading)
    }

    #[implements("FSpec-FR-803-AC-2")]
    fn select_activation(
        &mut self,
        activation: crate::temporal::TemporalPosition,
    ) -> Result<(), crate::temporal::LetterStop> {
        let position = activation.index();
        if !self.capture_values.contains_key(&position) {
            return Err(crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "captured-activation-has-retained-values",
                ),
            ));
        }
        self.selected_activation = Some(position);
        Ok(())
    }

    fn reads_captures(&self, atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
        self.node.atom_reads_captures(
            filament_checked::model::temporal::FormulaNodeId::from_arena_index(atom.index()),
        )
    }
}
