// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evaluate the sealed instruction order for the selected assertion.

use filament_exact::{Bounds, SemanticStop, Stop, Value, ValueType};
use filament_semantic_value::loss::ValueLoss;
use fsl_eval_kernel::collections::{Shape as QueryShape, Spec, ValueCollectionHalt};
use ix_trace_rs::implements;

use crate::law::{CollectionVisit, Law, OperationId, Recipe, ScalarEvaluation, ScalarObservation};
use crate::shape::{Shape, Size};
use crate::term::storage as memory;
use crate::term::{
    Block, Cause, Child, Diagnostic, DiagnosticCode, Eval, Instruction, Op, Program, ProofRefusal,
    Site, SiteId, Slot, TypedSlot,
};
use crate::transport::{admit, TransportError};

use super::{check_reached_value, Goal, GoalValue};

mod construct;
mod iteration;
mod switch;

struct Region<'program, 'source> {
    id: usize,
    block: &'program Block<'source>,
    instructions: std::slice::Iter<'program, Instruction<'source>>,
    destinations: &'program [TypedSlot],
}

impl<'program, 'source> Region<'program, 'source> {
    fn new(
        id: usize,
        block: &'program Block<'source>,
        destinations: &'program [TypedSlot],
    ) -> Self {
        Self {
            id,
            block,
            instructions: block.body().iter(),
            destinations,
        }
    }

    fn leave(
        &self,
        slots: &mut [Option<RuntimeSlot>],
        active: &mut [bool],
        bounds: &Bounds,
    ) -> Result<(), Stop> {
        for (slot, _) in self
            .block
            .params()
            .iter()
            .chain(self.block.body().iter().flat_map(Instruction::outputs))
        {
            bounds.poll()?;
            slots[slot.ordinal() as usize] = None;
        }
        active[self.id] = false;
        Ok(())
    }
}

struct Parent<'program, 'source> {
    region: Region<'program, 'source>,
    iteration: Option<iteration::State<'program, 'source>>,
}

enum RuntimeSlot {
    Value { owner: usize, value: Value },
    Alias(Slot),
}

fn value_at<'slots, 'source>(
    slots: &'slots [Option<RuntimeSlot>],
    mut slot: Slot,
    bounds: &Bounds,
    invalid: Diagnostic<'source>,
) -> Result<(Slot, &'slots Value), ProofRefusal<'source>> {
    for _ in slots {
        bounds.poll()?;
        match &slots[slot.ordinal() as usize] {
            Some(RuntimeSlot::Value { value, .. }) => return Ok((slot, value)),
            Some(RuntimeSlot::Alias(original)) => slot = *original,
            None => return Err(invalid.into()),
        }
    }
    Err(invalid.into())
}

fn enter_region<'program, 'source>(
    program: &'program Program<'source>,
    (selected, arguments): &'program Child,
    destinations: &'program [TypedSlot],
    (slots, entered): (&mut [Option<RuntimeSlot>], &mut [bool]),
    values: impl ExactSizeIterator<Item = Result<Value, Stop>>,
    bounds: &Bounds,
    invalid: Diagnostic<'source>,
) -> Result<Region<'program, 'source>, ProofRefusal<'source>> {
    let selected = selected.ordinal() as usize;
    if std::mem::replace(&mut entered[selected], true) {
        return Err(invalid.into());
    }
    let block = &program.blocks()[selected];
    let parameters = block.params();
    if parameters.len().checked_sub(arguments.len()) != Some(values.len()) {
        return Err(invalid.into());
    }
    for (argument, (param, _)) in arguments.iter().zip(parameters) {
        let (source, _) = value_at(slots, *argument, bounds, invalid)?;
        slots[param.ordinal() as usize] = Some(RuntimeSlot::Alias(source));
    }
    for ((parameter, _), value) in parameters[arguments.len()..].iter().zip(values) {
        if parameter.site().is_some() {
            return Err(invalid.into());
        }
        slots[parameter.ordinal() as usize] = Some(RuntimeSlot::Value {
            owner: selected,
            value: value?,
        });
    }
    Ok(Region::new(selected, block, destinations))
}

fn return_to_parent<'source>(
    child: &Region<'_, 'source>,
    parent: usize,
    slots: &mut [Option<RuntimeSlot>],
    bounds: &Bounds,
    invalid: Diagnostic<'source>,
) -> Result<(), ProofRefusal<'source>> {
    let returned = child.block.exit().inputs();
    if returned.len() != child.destinations.len() {
        return Err(invalid.into());
    }
    for (operand, (destination, _)) in returned.iter().zip(child.destinations) {
        let (source, _) = value_at(slots, *operand, bounds, invalid)?;
        let root = &mut slots[source.ordinal() as usize];
        let result = if matches!(&root, Some(RuntimeSlot::Value { owner, .. }) if *owner == child.id)
        {
            // Keep this forwarding edge until all returns have resolved. Two
            // destinations can share the same child-owned root.
            let Some(RuntimeSlot::Value { value, .. }) =
                root.replace(RuntimeSlot::Alias(*destination))
            else {
                return Err(invalid.into());
            };
            RuntimeSlot::Value {
                owner: parent,
                value,
            }
        } else {
            RuntimeSlot::Alias(source)
        };
        slots[destination.ordinal() as usize] = Some(result);
    }
    Ok(())
}

impl<'program, 'source> Goal<'program, 'source> {
    /// Evaluate the selected assertion by executing its sealed Program.
    ///
    /// The caller supplies values only at actual original read instructions.
    /// Completion and truth use the same evaluation and goal projection.
    /// Use [`Self::evaluate_observing`] for operations with scalar observations.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn evaluate(
        self,
        read: impl FnMut(SiteId, &Site<'source>) -> Eval<Value, ()>,
    ) -> Result<Eval<GoalValue, ()>, ProofRefusal<'source>> {
        self.evaluate_program(read, None)
    }

    /// Evaluate the same selected goal and retain native scalar observations
    /// at their original reached sites, in order. The observer receives each
    /// event before evaluation can proceed to a later instruction or stop.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn evaluate_observing(
        self,
        read: impl FnMut(SiteId, &Site<'source>) -> Eval<Value, ()>,
        mut observe: impl FnMut(SiteId, ScalarObservation) -> Result<(), Stop>,
    ) -> Result<Eval<GoalValue, ()>, ProofRefusal<'source>> {
        self.evaluate_program(read, Some(&mut observe))
    }

    fn evaluate_program(
        self,
        mut read: impl FnMut(SiteId, &Site<'source>) -> Eval<Value, ()>,
        mut observe: Option<&mut dyn FnMut(SiteId, ScalarObservation) -> Result<(), Stop>>,
    ) -> Result<Eval<GoalValue, ()>, ProofRefusal<'source>> {
        let program = self.program();
        let at = |code| Diagnostic::at(code, program.original());
        let invalid = || at(DiagnosticCode::InvalidProgram);
        let (bounds, storage) = program
            .evaluation
            .ok_or_else(|| at(DiagnosticCode::MissingMember))?;
        bounds.poll()?;
        let count = program.slot_count();
        let mut allowance = storage.reserve(0)?;
        let mut slots: Vec<Option<RuntimeSlot>> = Vec::new();
        memory::reserve(&mut slots, count, &mut allowance, storage)?;
        for _ in 0..count {
            bounds.poll()?;
            slots.push(None);
        }
        let entry = program.entry().ordinal() as usize;
        let block = &program.blocks()[entry];
        let mut region = Region::new(entry, block, &[]);
        let mut parents: Vec<Parent<'_, '_>> = Vec::new();
        let mut advancing: Option<(iteration::State<'_, '_>, Option<Value>)> = None;
        let mut entered = Vec::new();
        memory::reserve(
            &mut entered,
            program.blocks().len(),
            &mut allowance,
            storage,
        )?;
        for _ in program.blocks() {
            bounds.poll()?;
            entered.push(false);
        }
        entered[entry] = true;
        let store = |slots: &mut [Option<RuntimeSlot>],
                     owner: usize,
                     slot: Slot,
                     value: Value|
         -> Result<(), ProofRefusal<'source>> {
            let site = slot
                .site()
                .and_then(|site| program.site(site))
                .ok_or_else(invalid)?;
            check_reached_value(program, site, &value, (bounds, storage))?;
            slots[slot.ordinal() as usize] = Some(RuntimeSlot::Value { owner, value });
            Ok(())
        };
        loop {
            bounds.poll()?;
            if let Some((state, result)) = advancing.take() {
                let instruction = state.instruction;
                let law = state.law;
                match state.advance(result, (bounds, storage)) {
                    Ok(iteration::Step::Unavailable(position)) => {
                        return self.reify(
                            self.evidence(),
                            Eval::Incomplete(
                                instruction.site(),
                                Cause::UnavailableOccurrence(law, position),
                            ),
                        );
                    }
                    Ok(iteration::Step::Observed(state, loss)) => {
                        let observe = observe.as_mut().ok_or_else(|| {
                            Diagnostic::at(DiagnosticCode::MissingMember, instruction.origin())
                        })?;
                        let observation = match loss {
                            ValueLoss::Decimal(loss) => ScalarObservation::DecimalLoss(loss),
                            ValueLoss::IeeeFlags(flags) => ScalarObservation::IeeeFlags(flags),
                            ValueLoss::IeeeExact(loss) => ScalarObservation::IeeeExactLoss(loss),
                        };
                        observe(instruction.site(), observation)?;
                        advancing = Some((state, None));
                    }
                    Ok(iteration::Step::Visit(state, accumulator, element)) => {
                        let [body] = instruction.children() else {
                            return Err(invalid().into());
                        };
                        let single = usize::from(accumulator.is_none());
                        let values = [accumulator, Some(element)]
                            .into_iter()
                            .skip(single)
                            .map(|argument| Ok(argument.expect("filled iteration formal")));
                        let next = enter_region(
                            program,
                            body,
                            &[],
                            (&mut slots, &mut entered),
                            values,
                            bounds,
                            invalid(),
                        )?;
                        memory::push(
                            &mut parents,
                            Parent {
                                region,
                                iteration: Some(state),
                            },
                            &mut allowance,
                            storage,
                        )?;
                        region = next;
                    }
                    Ok(iteration::Step::Complete(value)) => {
                        let [(output, _)] = instruction.outputs() else {
                            return Err(invalid().into());
                        };
                        store(&mut slots, region.id, *output, value)?;
                    }
                    Err(error) => return self.iteration_halt(instruction, law, error),
                }
                continue;
            }
            let Some(instruction) = region.instructions.next() else {
                let exit = region.block.exit();
                match exit.operation() {
                    Op::Undefined(cause) => {
                        return self
                            .reify(self.evidence(), Eval::Undefined(exit.site(), cause.clone()));
                    }
                    Op::Refused(cause) => {
                        return self
                            .reify(self.evidence(), Eval::Refused(exit.site(), cause.clone()));
                    }
                    Op::Return => {
                        let Parent {
                            region: parent,
                            iteration,
                        } = parents
                            .pop()
                            .ok_or_else(|| at(DiagnosticCode::MissingMember))?;
                        if let Some(iteration) = iteration {
                            let [returned] = exit.inputs() else {
                                return Err(invalid().into());
                            };
                            let (slot, value) = value_at(&slots, *returned, bounds, invalid())?;
                            let root = slot.ordinal() as usize;
                            let result = if matches!(&slots[root], Some(RuntimeSlot::Value { owner, .. }) if *owner == region.id)
                            {
                                let Some(RuntimeSlot::Value { value, .. }) = slots[root].take()
                                else {
                                    return Err(invalid().into());
                                };
                                value
                            } else {
                                value.checked_copy(bounds, storage)?
                            };
                            advancing = Some((iteration, Some(result)));
                        } else {
                            return_to_parent(&region, parent.id, &mut slots, bounds, invalid())?;
                        }
                        region.leave(&mut slots, &mut entered, bounds)?;
                        region = parent;
                        continue;
                    }
                    _ => return Err(invalid().into()),
                }
            };
            let value = match instruction.operation() {
                Op::Read => {
                    let active = instruction.site();
                    let site = program.site(active).ok_or_else(invalid)?;
                    let reached = |reported| {
                        if reported == active {
                            Ok(())
                        } else {
                            Err(at(DiagnosticCode::ForeignOwner))
                        }
                    };
                    match read(active, site) {
                        Eval::Val(value, ()) => value,
                        Eval::Undefined(site, cause) => {
                            reached(site)?;
                            return self.reify(self.evidence(), Eval::Undefined(site, cause));
                        }
                        Eval::Refused(site, cause) => {
                            reached(site)?;
                            return self.reify(self.evidence(), Eval::Refused(site, cause));
                        }
                        Eval::Incomplete(site, cause) => {
                            reached(site)?;
                            return self.reify(self.evidence(), Eval::Incomplete(site, cause));
                        }
                        Eval::Stop(stop) => return Ok(Eval::Stop(stop)),
                    }
                }
                Op::Const(constant) => program
                    .constant(*constant)
                    .ok_or_else(invalid)?
                    .checked_copy(bounds, storage)?,
                Op::Apply(law_id) => {
                    let Some(Law::Catalog(law)) = program.law(*law_id) else {
                        return Err(invalid().into());
                    };
                    if law.operation() == OperationId::ControlLet {
                        let child = instruction.binding_body(law).ok_or_else(invalid)?;
                        let next = enter_region(
                            program,
                            child,
                            instruction.outputs(),
                            (&mut slots, &mut entered),
                            std::iter::empty(),
                            bounds,
                            invalid(),
                        )?;
                        memory::push(
                            &mut parents,
                            Parent {
                                region,
                                iteration: None,
                            },
                            &mut allowance,
                            storage,
                        )?;
                        region = next;
                        continue;
                    }
                    let Some(evaluator) = law.exact_application() else {
                        return Ok(Eval::Incomplete(instruction.site(), Cause::Unsupported));
                    };
                    let target = program.site(instruction.site()).ok_or_else(invalid)?;
                    let domain = target.read().read_domain();
                    let borrow = |slot: &Slot| {
                        value_at(&slots, *slot, bounds, invalid()).map(|(_, value)| value)
                    };
                    if law.operation() == OperationId::CollectionRemoveOne {
                        let [source, probe] = instruction.inputs() else {
                            return Err(invalid().into());
                        };
                        let Some(Shape::Seq { elem, .. }) = program
                            .slot_shape(*source)
                            .and_then(|shape| program.shape(shape))
                        else {
                            return Err(invalid().into());
                        };
                        let site = instruction.site();
                        match admit(program, *elem, borrow(probe)?, bounds, storage) {
                            Ok(_) => {}
                            Err(TransportError::Stopped(stop)) => return Err(stop.into()),
                            Err(TransportError::MissingObservation(_)) => {
                                return self.reify(
                                    self.evidence(),
                                    Eval::Incomplete(site, Cause::Binding(site)),
                                );
                            }
                            Err(_) => {
                                return self.reify(
                                    self.evidence(),
                                    Eval::Refused(site, Cause::Domain(*law_id)),
                                );
                            }
                        }
                    }
                    let inputs = instruction.inputs();
                    let evaluate = |operands: &[&Value]| {
                        domain.with_type(|domain| {
                            evaluator.evaluate(operands, domain, bounds, storage)
                        })
                    };
                    let value = match inputs {
                        [] => evaluate(&[]),
                        [one] => evaluate(&[borrow(one)?]),
                        [one, two] => evaluate(&[borrow(one)?, borrow(two)?]),
                        _ => {
                            let mut held = storage.reserve(0)?;
                            let mut operands = Vec::new();
                            memory::reserve(&mut operands, inputs.len(), &mut held, storage)?;
                            for input in inputs {
                                operands.push(borrow(input)?);
                            }
                            evaluate(&operands)
                        }
                    };
                    let cause = |reason| match (law.operation().recipe(), law.operation()) {
                        (
                            Recipe::Ieee
                            | Recipe::Quantity
                            | Recipe::Collection
                            | Recipe::Fraction
                            | Recipe::Decimal
                            | Recipe::Text,
                            _,
                        )
                        | (
                            _,
                            OperationId::RationalNarrow
                            | OperationId::NumericConvertRounding
                            | OperationId::OptionValue,
                        ) => Cause::Semantic(*law_id, reason),
                        _ => Cause::Domain(*law_id),
                    };
                    let value = match value {
                        Ok(value) => {
                            let mut value = value.ok_or_else(invalid)?;
                            if let ScalarEvaluation::IncompleteCollection(index) = value {
                                return self.reify(
                                    self.evidence(),
                                    Eval::Incomplete(
                                        instruction.site(),
                                        Cause::UnavailableOccurrence(*law_id, index),
                                    ),
                                );
                            }
                            if let Some(observation) = value.take_observation(bounds, storage)? {
                                let observe = observe.as_mut().ok_or_else(|| {
                                    Diagnostic::at(
                                        DiagnosticCode::MissingMember,
                                        instruction.origin(),
                                    )
                                })?;
                                observe(instruction.site(), observation)?;
                            }
                            value.into_value(bounds, storage)
                        }
                        Err(stop) => Err(stop),
                    };
                    match value {
                        Ok(value) => value,
                        Err(Stop::Semantic(reason @ SemanticStop::Undefined(_))) => {
                            return self.reify(
                                self.evidence(),
                                Eval::Undefined(instruction.site(), cause(reason)),
                            );
                        }
                        Err(Stop::Semantic(reason)) => {
                            return self.reify(
                                self.evidence(),
                                Eval::Refused(instruction.site(), cause(reason)),
                            );
                        }
                        Err(stop) => return Err(stop.into()),
                    }
                }
                Op::Cover(_) => continue,
                Op::Assert(goal) if *goal == self.evidence().goal() => {
                    let (result, _) = value_at(&slots, self.condition(), bounds, invalid())?;
                    let Some(RuntimeSlot::Value { value: result, .. }) =
                        slots[result.ordinal() as usize].take()
                    else {
                        return Err(invalid().into());
                    };
                    return self.reify(self.evidence(), Eval::Val(result, ()));
                }
                Op::Branch => {
                    let [selector] = instruction.inputs() else {
                        return Err(invalid().into());
                    };
                    let (_, Value::Boolean(take_true)) =
                        value_at(&slots, *selector, bounds, invalid())?
                    else {
                        return Err(invalid().into());
                    };
                    let [yes, no] = instruction.children() else {
                        return Err(invalid().into());
                    };
                    let selected = if *take_true { yes } else { no };
                    let next = enter_region(
                        program,
                        selected,
                        instruction.outputs(),
                        (&mut slots, &mut entered),
                        std::iter::empty(),
                        bounds,
                        invalid(),
                    )?;
                    memory::push(
                        &mut parents,
                        Parent {
                            region,
                            iteration: None,
                        },
                        &mut allowance,
                        storage,
                    )?;
                    region = next;
                    continue;
                }
                Op::Iterate(bound, law) => {
                    let Some(Law::Catalog(catalog)) = program.law(*law) else {
                        return Err(invalid().into());
                    };
                    let shape = if catalog.accumulation() {
                        QueryShape::Fold
                    } else {
                        let visit = catalog.collection_visit().ok_or_else(invalid)?;
                        if !matches!(
                            visit,
                            CollectionVisit::Count
                                | CollectionVisit::Exists
                                | CollectionVisit::Forall
                                | CollectionVisit::Filter
                                | CollectionVisit::Map
                                | CollectionVisit::Sum
                        ) {
                            return Ok(Eval::Incomplete(instruction.site(), Cause::Unsupported));
                        }
                        QueryShape::Query(visit)
                    };
                    let [source_slot, seed @ ..] = instruction.inputs() else {
                        return Err(invalid().into());
                    };
                    let (_, Value::Collection(source)) =
                        value_at(&slots, *source_slot, bounds, invalid())?
                    else {
                        return Err(invalid().into());
                    };
                    let Some((original, size)) = program.bound(bound.ordinal()) else {
                        return Err(invalid().into());
                    };
                    if original != *bound
                        || matches!(size, Size::Finite(extent)
                        if extent.violation(u64::try_from(source.elements().len()).unwrap_or(u64::MAX)).is_some())
                    {
                        return Err(invalid().into());
                    }
                    let target = program.site(instruction.site()).ok_or_else(invalid)?;
                    let read_domain = target.read().read_domain();
                    let Some(domain) = read_domain.exact() else {
                        return Err(invalid().into());
                    };
                    let spec = Spec::new(shape, domain);
                    let flat_map = if catalog.operation() == OperationId::CollectionFlatMap {
                        let domain = |slot| {
                            program
                                .slot_shape(slot)
                                .and_then(|shape| program.shape_domain(shape))
                        };
                        let Some(ValueType::Collection(outer)) = domain(*source_slot) else {
                            return Err(invalid().into());
                        };
                        let [body] = instruction.children() else {
                            return Err(invalid().into());
                        };
                        let [result] = program.blocks()[body.0.ordinal() as usize].exit().inputs()
                        else {
                            return Err(invalid().into());
                        };
                        let body = domain(*result).ok_or_else(invalid)?;
                        Some((&**outer, body))
                    } else {
                        None
                    };
                    let seed = match (catalog.operation(), seed) {
                        (OperationId::CollectionFold, [seed]) => Some(
                            value_at(&slots, *seed, bounds, invalid())?
                                .1
                                .checked_copy(bounds, storage)?,
                        ),
                        (OperationId::CollectionFold, _) | (_, [_, ..]) => {
                            return Err(invalid().into())
                        }
                        (_, []) => None,
                    };
                    match iteration::State::start(
                        instruction,
                        (*law, catalog),
                        spec,
                        source.clone(),
                        flat_map,
                        seed,
                        (bounds, storage),
                    ) {
                        Ok(state) => advancing = Some((state, None)),
                        Err(error) => return self.iteration_halt(instruction, *law, error),
                    }
                    continue;
                }
                Op::Switch(tags) => {
                    let Some((selected, union)) =
                        switch::select(program, instruction, tags, &slots, bounds, invalid())?
                    else {
                        return Ok(Eval::Incomplete(instruction.site(), Cause::Unsupported));
                    };
                    let payload = union
                        .payload()
                        .iter()
                        .map(|value| value.checked_copy(bounds, storage));
                    let next = enter_region(
                        program,
                        selected,
                        instruction.outputs(),
                        (&mut slots, &mut entered),
                        payload,
                        bounds,
                        invalid(),
                    )?;
                    memory::push(
                        &mut parents,
                        Parent {
                            region,
                            iteration: None,
                        },
                        &mut allowance,
                        storage,
                    )?;
                    region = next;
                    continue;
                }
                Op::Construct(shape) if instruction.constructor_tag().is_some() => {
                    construct::union(
                        program,
                        instruction,
                        *shape,
                        &slots,
                        (bounds, storage),
                        invalid(),
                    )?
                }
                Op::Construct(_)
                | Op::Select(_)
                | Op::Call(_)
                | Op::Observe(_)
                | Op::Require
                | Op::Assert(_)
                | Op::Return
                | Op::Undefined(_)
                | Op::Refused(_)
                | Op::RunProduct(_) => {
                    return Ok(Eval::Incomplete(instruction.site(), Cause::Unsupported));
                }
            };
            let [(output, _)] = instruction.outputs() else {
                return Err(invalid().into());
            };
            store(&mut slots, region.id, *output, value)?;
        }
    }

    fn iteration_halt(
        self,
        instruction: &Instruction<'source>,
        law: crate::term::LawId,
        halt: ValueCollectionHalt,
    ) -> Result<Eval<GoalValue, ()>, ProofRefusal<'source>> {
        let site = instruction.site();
        match halt {
            ValueCollectionHalt::Stop(Stop::Semantic(reason @ SemanticStop::Undefined(_))) => self
                .reify(
                    self.evidence(),
                    Eval::Undefined(site, Cause::Semantic(law, reason)),
                ),
            ValueCollectionHalt::Stop(Stop::Semantic(reason)) => self.reify(
                self.evidence(),
                Eval::Refused(site, Cause::Semantic(law, reason)),
            ),
            ValueCollectionHalt::Stop(stop) => Err(stop.into()),
            ValueCollectionHalt::SumSeedOutOfDomain => {
                let [body] = instruction.children() else {
                    return Err(Diagnostic::at(
                        DiagnosticCode::InvalidProgram,
                        instruction.origin(),
                    )
                    .into());
                };
                let reached = self.program().blocks()[body.0.ordinal() as usize]
                    .exit()
                    .site();
                let reason = SemanticStop::Undefined(filament_exact::Undefined::SumOutOfDomain);
                self.reify(
                    self.evidence(),
                    Eval::Undefined(reached, Cause::Semantic(law, reason)),
                )
            }
            _ => Err(Diagnostic::at(DiagnosticCode::InvalidProgram, instruction.origin()).into()),
        }
    }
}
