// SPDX-License-Identifier: AGPL-3.0-or-later
//! C4 access to authenticated temporal atoms on the shared C3 loans.

use filament_checked::{key::DeclarationKey, model::temporal::FormulaNodeId};
use filament_exact::{ObjectReference, Value};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use super::super::{
    letters::{
        require_borrowed_population, BorrowedPopulation, BorrowedPositionReceiver, PositionMembers,
    },
    walk::Row,
    ClauseOutcome, PredicateReading, PreparedClauseLetters,
};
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

/// An atom reader using the already-checked captures of one activation.
pub type BoundAtomReader<'a> =
    dyn FnMut(FormulaNodeId) -> Result<PredicateReading, BorrowedPredicateError> + 'a;

/// Activation, capture and atom access to one original position and instance.
pub struct BoundPredicateReader<'a, 's, 'm, 'bounds> {
    prepared: &'a PreparedClauseLetters<'s, 'm>,
    instance: &'a ModelInstance,
    members: PositionMembers<'a>,
    population: Option<BorrowedPopulation>,
    receiver: Option<BorrowedPositionReceiver>,
    objects: &'a ObjectEnvironment,
    fields: Option<&'a RowFieldRead<'a>>,
    eval: &'a mut EvalContext<'bounds>,
}

impl BoundPredicateReader<'_, '_, '_, '_> {
    /// Read the selected clause's activation at the bound position.
    ///
    /// # Errors
    /// Returns the original typed activation failure.
    #[implements("FR-1097-AC-10")]
    pub fn read_activation(&mut self) -> Result<AtomReading, BorrowedPredicateError> {
        require_borrowed_population(self.population())?;
        let receiver = self.prepared.borrowed_position_receiver(
            &mut self.receiver,
            self.instance,
            self.members,
            self.eval,
        )?;
        self.prepared
            .read_borrowed_activation(receiver, self.objects, self.fields, self.eval)
    }

    /// Read the capture initializers in checked declaration order.
    ///
    /// # Errors
    /// Returns the original typed capture failure.
    #[implements("FR-1097-AC-10")]
    pub fn read_captures(
        &mut self,
    ) -> Result<(CaptureReading, Vec<Value>), BorrowedPredicateError> {
        require_borrowed_population(self.population())?;
        if self.prepared.clause().captures().iter().next().is_none() {
            return Ok((CaptureReading::Fixed, Vec::new()));
        }
        let receiver = self.prepared.borrowed_position_receiver(
            &mut self.receiver,
            self.instance,
            self.members,
            self.eval,
        )?;
        self.prepared.read_borrowed_captures(
            self.instance,
            receiver,
            self.objects,
            self.fields,
            self.eval,
        )
    }

    /// Supply atom reads with one validated capture vector for this activation.
    ///
    /// The first demanded atom validates the capture vector. Each atom read
    /// returns its original typed admission or evaluation failure.
    #[implements("FR-1097-AC-10")]
    pub fn with_atoms<T>(
        &mut self,
        captures: &[Value],
        visit: impl FnOnce(&mut BoundAtomReader<'_>) -> T,
    ) -> T {
        self.with_atom_captures(Some(captures), visit)
    }

    /// Supply atoms at a position where the product has no active capture
    /// vector. Atoms that read captures require a validated capture vector.
    pub fn with_uncaptured_atoms<T>(
        &mut self,
        visit: impl FnOnce(&mut BoundAtomReader<'_>) -> T,
    ) -> T {
        self.with_atom_captures(None, visit)
    }

    fn with_atom_captures<T>(
        &mut self,
        captures: Option<&[Value]>,
        visit: impl FnOnce(&mut BoundAtomReader<'_>) -> T,
    ) -> T {
        let mut captures_validated = false;
        let mut read = |atom| {
            self.prepared.check_borrowed_atom(atom)?;
            match self.population() {
                Ok(None) => {}
                Ok(Some(refusal)) => {
                    return Ok(PredicateReading::Refused(std::sync::Arc::new(
                        ClauseOutcome::KernelRefused(refusal.clone()),
                    )));
                }
                Err(failure) => return Err(BorrowedPredicateError::Admission(failure.clone())),
            }
            match captures {
                Some(captures) if !captures_validated => {
                    self.prepared.validate_borrowed_captures(captures, self.eval)?;
                    captures_validated = true;
                }
                None if self.prepared.atom_reads_captures(atom) => {
                    return Err(super::stop(super::BROKEN).into());
                }
                _ => {}
            }
            let receiver = self.prepared.borrowed_position_receiver(
                &mut self.receiver,
                self.instance,
                self.members,
                self.eval,
            )?;
            self.prepared.read_borrowed_atom(
                atom,
                receiver,
                captures.unwrap_or_default(),
                self.objects,
                self.fields,
                self.eval,
            )
        };
        visit(&mut read)
    }

    fn population(&mut self) -> &BorrowedPopulation {
        self.population.get_or_insert_with(|| {
            self.prepared
                .borrowed_population_refusal(self.objects, self.eval)
        })
    }
}

impl<'a, 's, 'm, 'bounds> BoundPredicateReader<'a, 's, 'm, 'bounds> {
    pub(in crate::simulation::model) fn materialized(
        prepared: &'a PreparedClauseLetters<'s, 'm>,
        instance: &'a ModelInstance,
        members: &'a [Row],
        objects: &'a ObjectEnvironment,
        eval: &'a mut EvalContext<'bounds>,
    ) -> Self {
        Self {
            prepared,
            instance,
            members: PositionMembers::Materialized(members),
            population: None,
            receiver: None,
            objects,
            fields: None,
            eval,
        }
    }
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

    /// Authenticate the producer-issued position for one checked instance.
    ///
    /// The visitor can read activation, captures and checked holds expressions
    /// on the same position. The first read that needs the receiver resolves
    /// its identity and absence for the rest of the visit. A discrete model visit supplies its original pre
    /// and post rows. Protocol step identities use a separate observation path.
    ///
    /// # Errors
    /// Returns the original typed failure to authenticate or bind the position.
    #[implements("FR-1097-AC-10")]
    pub fn with_position<T>(
        &mut self,
        prepared: &PreparedClauseLetters<'_, '_>,
        instance: &ModelInstance,
        context: &ObservationContext<'_>,
        visit: impl FnOnce(&mut BoundPredicateReader<'_, '_, '_, '_>) -> T,
    ) -> Result<T, BorrowedPredicateError> {
        self.with_observation(prepared, context, |members, objects, field, eval| {
            prepared.check_borrowed_binding(instance)?;
            Ok(visit(&mut BoundPredicateReader {
                prepared,
                instance,
                members: PositionMembers::Packed(members),
                population: None,
                receiver: None,
                objects,
                fields: Some(field),
                eval,
            }))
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

    fn assert_population_stop_types(
        position: &mut BoundPredicateReader<'_, '_, '_, '_>,
        atom: FormulaNodeId,
        captures: &[Value],
    ) {
        use filament_exact::{CancelCause, Stop};
        use fsl_foundation::stop_record::StopCause;
        use fsl_semantics::model::observation::AdmissionFailure;

        let stop = Stop::Cancelled {
            cause: CancelCause::Deadline,
        };
        position.population = Some(Err(AdmissionFailure::Stopped(stop.clone())));
        assert!(matches!(
            position.read_activation(),
            Err(BorrowedPredicateError::Atom(AtomStop::Stopped(record)))
                if record.cause == StopCause::Deadline
        ));
        assert!(matches!(
            position.read_captures(),
            Err(BorrowedPredicateError::Atom(AtomStop::Stopped(record)))
                if record.cause == StopCause::Deadline
        ));
        assert!(matches!(
            position.with_atoms(captures, |read| read(atom)),
            Err(BorrowedPredicateError::Admission(AdmissionFailure::Stopped(cause)))
                if cause == stop
        ));
    }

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
            self.relation.predicate_reader(eval).with_position(
                self.prepared,
                self.instance,
                &context,
                |position| {
                    assert_eq!(position.read_activation()?, AtomReading::True);
                    let (reading, values) = position.read_captures()?;
                    assert_eq!(reading, CaptureReading::Fixed);
                    assert!(matches!(values.as_slice(), [Value::Boolean(true)]));
                    assert!(matches!(
                        position.with_atoms(&values, |read| read(self.atom))?,
                        PredicateReading::True
                    ));
                    Ok(())
                },
            )?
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
                        let captures = [Value::Boolean(true)];
                        relation
                            .predicate_reader(eval)
                            .with_position(&prepared, &instance, &root, |position| {
                                position.with_atoms(&[], |_| ());
                                assert!(position.population.is_none());
                                assert!(position.receiver.is_none());
                                assert!(matches!(
                                    position.with_atoms(&[], |read| read(atom)),
                                    Err(BorrowedPredicateError::CaptureCount {
                                        expected: 1,
                                        actual: 0
                                    })
                                ));
                                assert!(matches!(
                                    position.with_atoms(
                                        &[Value::Integer(filament_exact::Integer::from(0_i64))],
                                        |read| read(atom),
                                    ),
                                    Err(BorrowedPredicateError::CaptureType { index: 0 })
                                ));
                                assert!(position.receiver.is_none());
                                assert_eq!(position.read_activation().unwrap(), AtomReading::False);
                                let (reading, values) = position.read_captures().unwrap();
                                assert_eq!(reading, CaptureReading::Fixed);
                                assert!(matches!(values.as_slice(), [Value::Boolean(false)]));
                                position.with_atoms(&captures, |read| {
                                    assert!(matches!(read(atom).unwrap(), PredicateReading::False));
                                    assert!(matches!(read(atom).unwrap(), PredicateReading::False));
                                });
                                assert_population_stop_types(position, atom, &captures);
                            })
                            .unwrap();
                        assert!(matches!(
                            foreign.predicate_reader(eval).with_position(
                                &prepared,
                                &instance,
                                &root,
                                |_| panic!("a foreign row cannot bind"),
                            ),
                            Err(BorrowedPredicateError::Expansion(_))
                        ));
                        let parent = relation.context(NativeParentOrdinal(0), loan.row())?;
                        assert_eq!(parent.phase(), ObservationPhase::Parent);
                        assert!(matches!(
                            relation
                                .predicate_reader(eval)
                                .with_position(&prepared, &instance, &parent, |position| {
                                    position.with_atoms(&captures, |read| read(atom))
                                })
                                .flatten()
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
                        relation
                            .predicate_reader(eval)
                            .with_position(&prepared, &instance, &context, |position| {
                                if system.source_package().is_some() {
                                    assert!(matches!(
                                        position.read_activation(),
                                        Err(BorrowedPredicateError::Atom(AtomStop::Fault(_)))
                                    ));
                                }
                                let (reading, values) = position.read_captures().unwrap();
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
                            })
                            .unwrap();
                        Ok(())
                    })
                    .unwrap();
            });
        };
        exercise(fixture.system());
        fixture.with_package_system(exercise);
    }
}
