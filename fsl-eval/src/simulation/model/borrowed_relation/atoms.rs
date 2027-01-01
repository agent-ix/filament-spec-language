// SPDX-License-Identifier: AGPL-3.0-or-later
//! C4 access to authenticated temporal atoms on the shared C3 loans.

use filament_checked::{key::DeclarationKey, model::temporal::FormulaNodeId};
use filament_exact::{ObjectReference, Value};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use super::super::{PredicateReading, PreparedClauseLetters};
use super::{
    observation, BorrowedRelation, EvalContext, ExpansionFailure, ObservationContext, RowRef,
};
use crate::model_subject::{AtomStop, ModelInstance};
use crate::temporal::{AtomReading, CaptureReading};
use crate::value::{RowFieldRead, TemporalUseFailure};

/// A temporal atom's original evaluation or observation failure.
#[derive(Debug, thiserror::Error)]
pub enum BorrowedPredicateError {
    /// The row, preparation, or binding could not be observed.
    #[error("{0}")]
    Expansion(ExpansionFailure),
    /// The checked evaluator rejected the consuming occurrence or its call.
    #[error(transparent)]
    Evaluation(#[from] TemporalUseFailure),
    /// The original typed activation or capture stop.
    #[error("temporal predicate stopped: {0:?}")]
    Atom(AtomStop),
    /// The original checked position or reference admission failed.
    #[error(transparent)]
    Admission(#[from] fsl_semantics::model::observation::AdmissionFailure),
    /// This package preparation did not select a consuming claim.
    #[error("the temporal atom has no selected consuming claim")]
    MissingClaim,
    /// The supplied capture vector does not belong to the checked clause shape.
    #[error("the temporal atom expects {expected} captures, received {actual}")]
    CaptureCount {
        /// Capture count in the checked clause.
        expected: usize,
        /// Capture count in the activation.
        actual: usize,
    },
    /// A value does not conform to the corresponding checked capture type.
    #[error("capture {index} does not conform to its checked type")]
    CaptureType {
        /// Position in source capture order.
        index: usize,
    },
    /// A protocol step observation cannot be read from a discrete row visit.
    #[error("the temporal clause requires a protocol step position")]
    ProtocolStepRequired,
}

impl From<ExpansionFailure> for BorrowedPredicateError {
    fn from(error: ExpansionFailure) -> Self {
        Self::Expansion(error)
    }
}

impl From<AtomStop> for BorrowedPredicateError {
    fn from(error: AtomStop) -> Self {
        Self::Atom(error)
    }
}

/// Read C4 predicates with the relation and original evaluation owner.
pub struct BorrowedPredicateReader<'r, 'bounds, 's, 'm> {
    relation: &'r BorrowedRelation<'s, 'm>,
    eval: &'r mut EvalContext<'bounds>,
}

impl<'s, 'm> BorrowedRelation<'s, 'm> {
    /// Lend predicate execution to a consumer for the original request.
    pub fn predicate_reader<'r, 'bounds>(
        &'r self,
        eval: &'r mut EvalContext<'bounds>,
    ) -> BorrowedPredicateReader<'r, 'bounds, 's, 'm> {
        BorrowedPredicateReader {
            relation: self,
            eval,
        }
    }
}

impl BorrowedPredicateReader<'_, '_, '_, '_> {
    /// Authenticate and admit the row loan for a property with no predicate to read.
    #[implements("FR-1097-AC-10")]
    pub fn validate_observation(
        &self,
        prepared: &PreparedClauseLetters<'_, '_>,
        context: &ObservationContext<'_>,
    ) -> Result<(), BorrowedPredicateError> {
        let row = self.checked_row(prepared, context)?;
        let observations = observation::RowObservations::for_context(
            self.relation.system,
            &self.relation.layout,
            row,
            context,
            self.eval,
        )?;
        prepared.check_borrowed_population(observations.current_environment(), self.eval)
    }

    fn checked_row<'row>(
        &self,
        prepared: &PreparedClauseLetters<'_, '_>,
        context: &ObservationContext<'row>,
    ) -> Result<RowRef<'row>, BorrowedPredicateError> {
        if !prepared.matches_borrowed_model(self.relation.system) {
            return Err(super::stop(super::BROKEN).into());
        }
        Ok(self.relation.checked_observation_row(context)?)
    }

    /// Read the checked activation guard at the authenticated position.
    #[implements("FR-1097-AC-10")]
    pub fn read_activation(
        &mut self,
        prepared: &PreparedClauseLetters<'_, '_>,
        instance: &ModelInstance,
        context: &ObservationContext<'_>,
    ) -> Result<AtomReading, BorrowedPredicateError> {
        self.with_observation(prepared, context, |members, objects, field, eval| {
            prepared.read_borrowed_activation(instance, members, objects, field, eval)
        })
    }

    /// Read capture initializers in checked declaration order at this position.
    #[implements("FR-1097-AC-10")]
    pub fn read_captures(
        &mut self,
        prepared: &PreparedClauseLetters<'_, '_>,
        instance: &ModelInstance,
        context: &ObservationContext<'_>,
    ) -> Result<(CaptureReading, Vec<Value>), BorrowedPredicateError> {
        self.with_observation(prepared, context, |members, objects, field, eval| {
            prepared.read_borrowed_captures(instance, members, objects, field, eval)
        })
    }

    /// Read one authenticated temporal expression at the producer-issued position.
    ///
    /// `captures` are the fixed values of the selected activation in checked
    /// declaration order. A discrete model visit can supply model pre/post rows.
    /// Protocol step identities require their own protocol observation.
    #[implements("FR-1097-AC-10")]
    pub fn read_holds(
        &mut self,
        prepared: &PreparedClauseLetters<'_, '_>,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        captures: &[Value],
        context: &ObservationContext<'_>,
    ) -> Result<PredicateReading, BorrowedPredicateError> {
        let system = self.relation.system;
        self.with_observation(prepared, context, |members, objects, field, eval| {
            prepared.read_borrowed_atom(
                system, atom, instance, captures, members, objects, field, eval,
            )
        })
    }

    fn with_observation<R>(
        &mut self,
        prepared: &PreparedClauseLetters<'_, '_>,
        context: &ObservationContext<'_>,
        visit: impl FnOnce(
            &[(&DeclarationKey, &ObjectReference)],
            &ObjectEnvironment,
            &RowFieldRead<'_>,
            &mut EvalContext<'_>,
        ) -> Result<R, BorrowedPredicateError>,
    ) -> Result<R, BorrowedPredicateError> {
        let relation = self.relation;
        let system = relation.system;
        let row = self.checked_row(prepared, context)?;
        let observations = observation::RowObservations::for_context(
            system,
            &relation.layout,
            row,
            context,
            self.eval,
        )?;
        let members = observation::live_members(system, &relation.layout, row, self.eval)?;
        let fields = |pre,
                      reference: &filament_exact::ObjectReference,
                      field: &filament_semantic_value::declaration::FieldRef,
                      eval: &EvalContext<'_>| {
            observations.read_observed_field(system, pre, reference, field, eval)
        };
        visit(
            &members,
            observations.current_environment(),
            &fields,
            self.eval,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simulation::model::native_ir::NativeParentOrdinal;
    use crate::simulation::model::{ClauseSource, ModelSystem};
    use crate::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, ObservationPhase, SuccessorSink,
    };
    use crate::simulation::sampled::world::{initial, Model, Operation, World, BOOLEAN};
    use filament_checked::model::temporal::FormulaNode;
    use filament_semantic_value::provenance::OccurrenceKey;
    use ix_trace_rs::trace;
    use serde_json::json;

    struct SuccessorAtoms<'r, 's, 'm, 'p> {
        relation: &'r BorrowedRelation<'s, 'm>,
        prepared: &'r PreparedClauseLetters<'p, 'm>,
        instance: &'r ModelInstance,
        atom: FormulaNodeId,
        seen: bool,
    }

    impl SuccessorSink for SuccessorAtoms<'_, '_, '_, '_> {
        type Error = BorrowedPredicateError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                panic!("expected the operation to enable one state-changing occurrence");
            };
            assert!(!self.seen);
            self.seen = true;
            let context = self
                .relation
                .step_observation_context(NativeParentOrdinal(0), step)?;
            assert_eq!(context.phase(), ObservationPhase::Successor);
            assert!(context.pre_state().is_some());
            assert_eq!(context.binding().unwrap().occurrence(), step.occurrence());
            let mut reader = self.relation.predicate_reader(eval);
            assert_eq!(
                reader.read_activation(self.prepared, self.instance, &context)?,
                AtomReading::True,
            );
            let (reading, values) = reader.read_captures(self.prepared, self.instance, &context)?;
            assert_eq!(reading, CaptureReading::Fixed);
            assert!(matches!(values.as_slice(), [Value::Boolean(true)]));
            assert!(matches!(
                reader.read_holds(
                    self.prepared,
                    self.atom,
                    self.instance,
                    &[Value::Boolean(true)],
                    &context,
                )?,
                PredicateReading::True
            ));
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1097-AC-9", "FR-1097-AC-10")]
    fn temporal_atoms_read_the_producers_root_parent_and_successor() {
        let fixture = World::with_profiles(
            &Model {
                package: "test/borrowed-atoms",
                object: "Cell",
                population: "cells",
                key: "a",
                integers: vec![],
                fields: vec![("ready", BOOLEAN.to_owned())],
                operations: vec![Operation {
                    name: "advance",
                    parameters: vec![],
                    modifies: vec!["ready"],
                }],
                body: "post Advance using v on M::Cell::advance { self.ready = true }\n\
                       temporal Progress using inf over (cell: M::Cell) clock \"model-steps\" \
                       on each (picked: M::Cell) when (picked.ready) {
                         capture expected: Boolean = cell.ready; always holds(cell.ready = expected)
                       }"
                .to_owned(),
                initial: json!({"ready": {"boolean": false}}),
            },
            &[("inf", "filament.temporal.infinite-trace/v1")],
        );
        let node = &fixture.package.checked().temporal_clauses()[0];
        let exercise = |system: ModelSystem<'_>| {
            let initial = initial(&system);
            crate::simulation::test_route::with_ctx(|eval| {
                let claim = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
                let package_form;
                let source = if let Some(owner) = system.input().package_owner() {
                    package_form = owner
                        .temporal_clause(&claim, 100, eval.bounds(), eval.builder())
                        .unwrap();
                    ClauseSource::Package {
                        clause: &package_form,
                        key: claim.node(),
                        use_claim: Some(&claim),
                        parameter: Some(node.over()),
                    }
                } else {
                    ClauseSource::Source(node)
                };
                let prepared = system.prepare_plan_clause_letters(source, eval).unwrap();
                let atom = prepared
                    .clause()
                    .formula()
                    .nodes()
                    .iter()
                    .position(|node| matches!(node, FormulaNode::Holds))
                    .map(FormulaNodeId::from_arena_index)
                    .unwrap();
                let instance = ModelInstance {
                    population: system.populations()[0].key.clone(),
                    key: "a".to_owned(),
                };
                let relation = system
                    .borrowed_product_relation(&initial, eval)
                    .unwrap()
                    .unwrap();
                let foreign = system
                    .borrowed_product_relation(&initial, eval)
                    .unwrap()
                    .unwrap();
                relation
                    .with_admitted_root(&initial, eval, |loan, eval| {
                        let root = loan.observation_context();
                        assert_eq!(root.phase(), ObservationPhase::Initial);
                        assert!(root.pre_state().is_none());
                        let mut reader = relation.predicate_reader(eval);
                        assert_eq!(
                            reader.read_activation(&prepared, &instance, &root).unwrap(),
                            AtomReading::False,
                        );
                        let (reading, values) =
                            reader.read_captures(&prepared, &instance, &root).unwrap();
                        assert_eq!(reading, CaptureReading::Fixed);
                        assert!(matches!(values.as_slice(), [Value::Boolean(false)]));
                        assert!(matches!(
                            reader.read_holds(&prepared, atom, &instance, &[], &root),
                            Err(BorrowedPredicateError::CaptureCount {
                                expected: 1,
                                actual: 0
                            })
                        ));
                        assert!(matches!(
                            reader.read_holds(
                                &prepared,
                                atom,
                                &instance,
                                &[Value::Integer(filament_exact::Integer::from(0_i64))],
                                &root,
                            ),
                            Err(BorrowedPredicateError::CaptureType { index: 0 })
                        ));
                        let captures = [Value::Boolean(true)];
                        assert!(matches!(
                            reader
                                .read_holds(&prepared, atom, &instance, &captures, &root)
                                .unwrap(),
                            PredicateReading::False
                        ));
                        assert!(matches!(
                            foreign
                                .predicate_reader(eval)
                                .read_holds(&prepared, atom, &instance, &captures, &root,),
                            Err(BorrowedPredicateError::Expansion(_))
                        ));
                        let mut foreign_reader = foreign.predicate_reader(eval);
                        assert!(matches!(
                            foreign_reader.read_activation(&prepared, &instance, &root),
                            Err(BorrowedPredicateError::Expansion(_))
                        ));
                        assert!(matches!(
                            foreign_reader.read_captures(&prepared, &instance, &root),
                            Err(BorrowedPredicateError::Expansion(_))
                        ));
                        let parent = relation.context(NativeParentOrdinal(0), loan.row())?;
                        assert_eq!(parent.phase(), ObservationPhase::Parent);
                        assert!(matches!(
                            relation
                                .predicate_reader(eval)
                                .read_holds(&prepared, atom, &instance, &captures, &parent,)
                                .unwrap(),
                            PredicateReading::False
                        ));
                        let mut sink = SuccessorAtoms {
                            relation: &relation,
                            prepared: &prepared,
                            instance: &instance,
                            atom,
                            seen: false,
                        };
                        relation
                            .expand(
                                loan.row(),
                                &parent,
                                eval,
                                &mut ExpansionScratch::new(&mut []),
                                &mut sink,
                            )
                            .unwrap();
                        assert!(sink.seen);
                        Ok(())
                    })
                    .unwrap();
            });
        };
        exercise(fixture.system());
        fixture.with_package_system(exercise);
    }

    #[test]
    #[trace("FR-1097-AC-10")]
    fn borrowed_captures_preserve_the_prefix_before_an_unused_undefined_capture() {
        let fixture = World::with_check_mode(
            &Model {
                package: "test/borrowed-unused-capture",
                object: "Cell",
                population: "cells",
                key: "a",
                integers: vec![("Digit", 0, 1)],
                fields: vec![
                    ("ready", BOOLEAN.to_owned()),
                    ("divisor", "ix://test/borrowed-unused-capture/Digit".to_owned()),
                ],
                operations: Vec::new(),
                body: concat!(
                    "function quotient using v(n: Integer): Integer pure { 2 div n }\n",
                    "temporal Progress using inf over (cell: M::Cell) clock \"model-steps\" on origin {\n",
                    "  capture expected: Boolean = cell.ready;\n",
                    "  capture copied: Boolean = expected;\n",
                    "  capture unused: Integer = quotient(cell.divisor);\n",
                    "  always holds(cell.ready = copied)\n",
                    "}",
                )
                .to_owned(),
                initial: json!({"ready": {"boolean": true}, "divisor": {"integer": "0"}}),
            },
            &[
                ("inf", "filament.temporal.infinite-trace/v1"),
                ("d", "filament.value.integer-division.truncating/v1"),
            ],
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let node = &fixture.package.checked().temporal_clauses()[0];
        let exercise = |system: ModelSystem<'_>| {
            let initial = initial(&system);
            crate::simulation::test_route::with_ctx(|eval| {
                let claim = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
                let package_form;
                let source = if let Some(owner) = system.input().package_owner() {
                    package_form = owner
                        .temporal_clause(&claim, 100, eval.bounds(), eval.builder())
                        .unwrap();
                    ClauseSource::Package {
                        clause: &package_form,
                        key: claim.node(),
                        use_claim: Some(&claim),
                        parameter: Some(node.over()),
                    }
                } else {
                    ClauseSource::Source(node)
                };
                let prepared = system.prepare_plan_clause_letters(source, eval).unwrap();
                let instance = ModelInstance {
                    population: system.populations()[0].key.clone(),
                    key: "a".to_owned(),
                };
                let relation = system
                    .borrowed_product_relation(&initial, eval)
                    .unwrap()
                    .unwrap();
                relation
                    .with_admitted_root(&initial, eval, |loan, eval| {
                        let context = loan.observation_context();
                        let mut reader = relation.predicate_reader(eval);
                        if system.source_package().is_some() {
                            assert!(matches!(
                                reader.read_activation(&prepared, &instance, &context),
                                Err(BorrowedPredicateError::Atom(AtomStop::Fault(_)))
                            ));
                        }
                        let (reading, values) = reader
                            .read_captures(&prepared, &instance, &context)
                            .unwrap();
                        assert!(matches!(
                            values.as_slice(),
                            [Value::Boolean(true), Value::Boolean(true)]
                        ));
                        assert_eq!(
                            reading,
                            CaptureReading::Undefined {
                                capture: "unused".to_owned(),
                                cause: crate::temporal::UndefinedCause::Kernel(
                                    filament_exact::Undefined::DivisionByZero
                                ),
                            }
                        );
                        Ok(())
                    })
                    .unwrap();
            });
        };
        exercise(fixture.system());
        fixture.with_package_system(exercise);
    }
}
