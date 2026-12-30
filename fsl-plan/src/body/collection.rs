// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower construction and iteration into exact-kernel instructions and back edges.

use filament_checked::node::{RecordSlot, Slot, Visit};
use filament_exact::{CardinalityBound, CollectionKind};
use fsl_eval::value::collections::Shape;

use super::*;

pub(super) enum CollectionWork<'g, N: PlanNode<'g>> {
    Add {
        owner: N,
        builder: SlotId,
    },
    Finish {
        owner: N,
        builder: SlotId,
        kind: KernelOp<'g>,
    },
    StartLoop(Iteration<N>),
    LoopBack(Loop<N>),
}

pub(super) struct Iteration<N> {
    owner: N,
    source: N,
    step: N,
    binder: Slot,
    accumulator: Option<Slot>,
    identity: Option<N>,
    shape: Shape,
}

pub(super) struct Loop<N> {
    iteration: Iteration<N>,
    head: BlockId,
    finish: BlockId,
    state: SlotId,
}

impl<'g, N: PlanNode<'g>> Lower<'g, '_, '_, N> {
    pub(super) fn collection_node(&mut self, node: N) -> Result<(), BodyFailure> {
        match node.kind() {
            NodeKind::Record { declaration, slots } => self.construct(
                node,
                KernelOp::BuildRecord {
                    declaration: declaration.clone(),
                    slots: slots
                        .iter()
                        .map(|slot| match slot {
                            RecordSlot::Absent => RecordSlot::Absent,
                            RecordSlot::Null => RecordSlot::Null,
                            RecordSlot::Present(_) => RecordSlot::Present(()),
                        })
                        .collect(),
                },
                slots.iter().filter_map(|slot| match slot {
                    RecordSlot::Present(child) => Some(node.at(*child)),
                    _ => None,
                }),
            ),
            NodeKind::Tuple {
                declaration,
                arguments,
            } => self.construct(
                node,
                KernelOp::BuildTuple {
                    declaration: declaration.clone(),
                },
                arguments.iter().map(|argument| node.at(*argument)),
            ),
            NodeKind::UnionValue {
                declaration,
                member,
                arguments,
            } => self.construct(
                node,
                KernelOp::BuildUnion {
                    declaration: declaration.clone(),
                    member: *member,
                },
                arguments.iter().map(|argument| node.at(*argument)),
            ),
            NodeKind::Collection {
                collection_type,
                elements,
            } => self.construct(
                node,
                KernelOp::BuildCollection { collection_type },
                elements.iter().map(|element| node.at(*element)),
            ),
            NodeKind::PopulationObjects { population } => {
                let value = self.kernel(
                    node,
                    KernelOp::PopulationObjects {
                        population: population.clone(),
                        value_type: node.value_type(),
                    },
                    [None; 2],
                    Rep::Handle,
                );
                self.values.push(value);
            }
            NodeKind::AllInstances { population } => {
                let source = node.at(*population);
                let ValueType::Collection(collection) = node.value_type() else {
                    return Err(outside(node, "allinstances"));
                };
                let ValueType::Reference(target) = collection.element() else {
                    return Err(outside(node, "allinstances"));
                };
                self.named_instances(node, source, target, collection.kind(), collection.bound())?;
            }
            NodeKind::Query {
                visit,
                slot,
                source,
                body,
                ..
            } => {
                if matches!(visit, Visit::Only) {
                    return Err(outside(node, "operator"));
                }
                self.schedule_iteration(Iteration {
                    owner: node,
                    source: node.at(*source),
                    step: node.at(*body),
                    binder: *slot,
                    accumulator: None,
                    identity: None,
                    shape: Shape::Query(*visit),
                })?;
            }
            NodeKind::Fold {
                accumulator,
                binder,
                source,
                step,
                identity,
                ..
            } => {
                self.schedule_iteration(Iteration {
                    owner: node,
                    source: node.at(*source),
                    step: node.at(*step),
                    binder: *binder,
                    accumulator: Some(*accumulator),
                    identity: identity.map(|id| node.at(id)),
                    shape: Shape::Fold,
                })?;
            }
            _ => return Err(fault("plan-collection-node-kind").into()),
        }
        Ok(())
    }

    fn named_instances(
        &mut self,
        owner: N,
        source: N,
        target: &'g filament_exact::EffectiveId,
        kind: CollectionKind,
        bound: Option<CardinalityBound>,
    ) -> Result<(), BodyFailure> {
        self.meter.visit_node()?;
        let NodeKind::NamedPopulation {
            population,
            members,
        } = source.kind()
        else {
            return Err(outside(owner, "allinstances"));
        };
        let value = self.kernel(
            owner,
            KernelOp::NamedAllInstances {
                population: population.clone(),
                members,
                kind,
                target,
                bound,
            },
            [None; 2],
            Rep::Handle,
        );
        self.values.push(value);
        Ok(())
    }

    fn construct(
        &mut self,
        owner: N,
        kind: KernelOp<'g>,
        children: impl DoubleEndedIterator<Item = N>,
    ) {
        let builder = self.kernel(owner, KernelOp::BuildStart, [None; 2], Rep::Handle);
        self.work.push(Work::Collection(CollectionWork::Finish {
            owner,
            builder,
            kind,
        }));
        for child in children.rev() {
            self.work
                .push(Work::Collection(CollectionWork::Add { owner, builder }));
            self.work.push(Work::Visit(child));
        }
    }

    pub(super) fn collection(&mut self, work: CollectionWork<'g, N>) -> Result<(), BodyFailure> {
        match work {
            CollectionWork::Add { owner, builder } => {
                let value = self.pop()?;
                let rep = self.builder.rep(value);
                self.kernel(
                    owner,
                    KernelOp::BuildValue {
                        boolean: rep == Rep::Boolean,
                        integer: matches!(rep, Rep::Int { .. }),
                    },
                    [Some(builder), Some(value)],
                    Rep::Handle,
                );
            }
            CollectionWork::Finish {
                owner,
                builder,
                kind,
            } => {
                let value = self.kernel(owner, kind, [Some(builder), None], Rep::Handle);
                self.values.push(value);
            }
            CollectionWork::StartLoop(iteration) => self.start_loop(iteration)?,
            CollectionWork::LoopBack(state) => self.loop_back(state)?,
        }
        Ok(())
    }

    fn schedule_iteration(&mut self, iteration: Iteration<N>) -> Result<(), BodyFailure> {
        let Iteration {
            owner,
            source,
            identity,
            ..
        } = iteration;
        self.work
            .push(Work::Collection(CollectionWork::StartLoop(iteration)));
        if let Some(identity) = identity {
            self.work.push(Work::Visit(identity));
        }
        if let (NodeKind::NamedPopulation { members, .. }, ValueType::Population(maximum)) =
            (source.kind(), source.value_type())
        {
            let [target] = members.as_slice() else {
                return Err(outside(source, "population"));
            };
            self.named_instances(
                owner,
                source,
                target,
                CollectionKind::Set,
                maximum.map(CardinalityBound::at_most),
            )?;
        } else {
            self.work.push(Work::Visit(source));
        }
        Ok(())
    }

    fn start_loop(&mut self, iteration: Iteration<N>) -> Result<(), BodyFailure> {
        let Iteration {
            owner,
            source,
            step,
            shape,
            binder,
            accumulator,
            identity,
        } = iteration;
        let identity_value = identity.map(|_| self.pop()).transpose()?;
        let source_value = self.pop()?;
        let query_binder = matches!(shape, Shape::Query(_));
        let element_boolean = matches!(source.value_type(), ValueType::Collection(ty) if ty.element() == &ValueType::Boolean);
        let direct_integer_sum = shape == Shape::Query(Visit::Sum)
            && matches!(step.kind(), NodeKind::Local(slot) if *slot == binder)
            && matches!(source.value_type(), ValueType::Collection(ty)
                if matches!(ty.element(), ValueType::Integer | ValueType::Int(_)))
            && matches!(owner.value_type(), ValueType::Integer | ValueType::Int(_));
        let source_location = self.location(source);
        let identity_rep = identity_value.map(|value| self.builder.rep(value));
        let state = self.kernel(
            owner,
            KernelOp::IterationStart {
                shape,
                value_type: owner.value_type(),
                source: Some(source_location.clone()),
                direct_integer_sum,
                reduce: accumulator.is_some() && identity.is_none(),
                has_identity: identity.is_some(),
                identity_boolean: identity_rep == Some(Rep::Boolean),
                identity_integer: matches!(identity_rep, Some(Rep::Int { .. })),
            },
            [Some(source_value), identity_value],
            Rep::Handle,
        );
        let head = self.builder.block();
        let visit = self.builder.block();
        let finish = self.builder.block();
        self.jump(head, vec![])?;
        self.builder.switch(head);
        let element_rep = if element_boolean {
            Rep::Boolean
        } else {
            Rep::Handle
        };
        let item = self.kernel(
            owner,
            KernelOp::IterationNext {
                element_boolean,
                element_integer: false,
                source: source_location,
                binder,
                query_binder,
            },
            [Some(state), None],
            element_rep,
        );
        let available = self.builder.allocate(Rep::Boolean);
        self.builder.push(Instr::HasItem {
            dst: available,
            item,
        });
        self.branch(available, visit, finish, None)?;
        self.builder.switch(visit);
        self.work
            .push(Work::Collection(CollectionWork::LoopBack(Loop {
                iteration,
                head,
                finish,
                state,
            })));
        if let Some(local) = accumulator {
            let rep = Rep::for_type(step.value_type()).ok_or_else(|| outside(owner, "operator"))?;
            let value = self.kernel(
                owner,
                KernelOp::IterationAccumulator {
                    boolean: rep == Rep::Boolean,
                    integer: matches!(rep, Rep::Int { .. }),
                },
                [Some(state), None],
                rep,
            );
            let old = self.locals.insert(local, value);
            self.work.push(Work::Restore { local, old });
        }
        let old = self.locals.insert(binder, item);
        self.work.push(Work::Restore { local: binder, old });
        self.work.push(Work::Visit(step));
        Ok(())
    }

    fn loop_back(&mut self, state: Loop<N>) -> Result<(), BodyFailure> {
        let Loop {
            iteration: Iteration {
                owner, step, shape, ..
            },
            head,
            finish,
            state,
        } = state;
        let value = self.pop()?;
        let rep = self.builder.rep(value);
        let summand = matches!(shape, Shape::Query(Visit::Sum)).then(|| self.location(step));
        self.kernel(
            owner,
            KernelOp::IterationAbsorb {
                shape,
                value_type: owner.value_type(),
                summand,
                result_boolean: rep == Rep::Boolean,
                result_integer: matches!(rep, Rep::Int { .. }),
            },
            [Some(state), Some(value)],
            Rep::Handle,
        );
        if matches!(shape, Shape::Query(Visit::Forall | Visit::Exists)) {
            let join = self.builder.block();
            let result = self.builder.param(join, Rep::Boolean);
            let early = self.builder.block();
            let (then, otherwise) = if shape == Shape::Query(Visit::Forall) {
                (head, early)
            } else {
                (early, head)
            };
            self.branch(value, then, otherwise, None)?;
            self.builder.switch(early);
            self.jump(join, vec![value])?;
            self.builder.switch(finish);
            let finished = self.kernel(
                owner,
                KernelOp::IterationFinish {
                    shape,
                    value_type: owner.value_type(),
                    result_boolean: true,
                    result_integer: false,
                },
                [Some(state), None],
                Rep::Boolean,
            );
            self.jump(join, vec![finished])?;
            self.builder.switch(join);
            self.values.push(result);
        } else {
            self.jump(head, vec![])?;
            self.builder.switch(finish);
            let result =
                Rep::for_type(owner.value_type()).ok_or_else(|| outside(owner, "operator"))?;
            let result_boolean = result == Rep::Boolean;
            let rep = if result_boolean {
                Rep::Boolean
            } else {
                Rep::Handle
            };
            let value = self.kernel(
                owner,
                KernelOp::IterationFinish {
                    shape,
                    value_type: owner.value_type(),
                    result_boolean,
                    result_integer: false,
                },
                [Some(state), None],
                rep,
            );
            self.values.push(value);
        }
        Ok(())
    }
}
