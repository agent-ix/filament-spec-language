// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356 Behavior 11 (TC-902), E13, E14, E15: the recursive bodies of
//! [`Machine::navigated`], [`Machine::located`] and
//! [`Machine::reads_witnessed`] that the iterative chain loops replaced
//! (#4539), kept verbatim (adapted only to compile) as the oracle those loops
//! are compared with. Only a test build has them (`test-support`); the
//! iterative walks call them only while
//! [`chain_oracle::recursive`](super::super::chain_oracle::recursive) is in
//! force on the calling thread.

use super::{
    allocation_stop, copy_path, Machine, NodeKind, NodeSource, RuntimeValuePath, Stop,
    ValuePathStep,
};

impl<'a, N: NodeSource<'a>> Machine<'a, '_, '_, N> {
    pub(super) fn reads_witnessed_recursive(&self, operand: N) -> bool {
        match operand.kind() {
            NodeKind::Attribute { .. } => operand
                .location()
                .is_some_and(|location| self.witnessed_reads.contains(location)),
            NodeKind::Value(inner) => self.reads_witnessed_recursive(operand.at(*inner)),
            _ => false,
        }
    }

    pub(super) fn navigated_recursive(node: N) -> bool {
        match node.kind() {
            NodeKind::Navigate { .. } => true,
            NodeKind::Value(operand) | NodeKind::Pre(operand) | NodeKind::Coerce(operand, _) => {
                Self::navigated_recursive(node.at(*operand))
            }
            _ => false,
        }
    }

    pub(super) fn located_recursive(&self, node: N) -> Result<Option<RuntimeValuePath>, Stop> {
        let Some(trail) = self.trail.as_ref() else {
            return Ok(None);
        };
        let (bounds, storage) = (self.ctx.bounds(), self.ctx.builder());
        match node.kind() {
            NodeKind::Local(slot) => {
                if let Some(path) = trail.element_paths.get(slot) {
                    return copy_path(path, bounds, storage).map(Some);
                }
                let Some(Some(subject)) = trail.bindings.get(*slot) else {
                    return Ok(None);
                };
                Ok(Some(RuntimeValuePath {
                    observation: trail.observation.clone(),
                    subject: subject.clone(),
                    steps: Vec::new(),
                }))
            }
            NodeKind::Attribute { .. } | NodeKind::Field { .. } => node
                .location()
                .and_then(|location| trail.selection_path(location))
                .map(|path| copy_path(path, bounds, storage))
                .transpose(),
            NodeKind::Value(operand) => {
                let Some(mut path) = self.located_recursive(node.at(*operand))? else {
                    return Ok(None);
                };
                path.steps
                    .try_reserve(1)
                    .map_err(|_| allocation_stop::<ValuePathStep>(1))?;
                path.steps.push(ValuePathStep::OptionValue);
                Ok(Some(path))
            }
            NodeKind::Pre(operand) | NodeKind::Coerce(operand, _) => {
                self.located_recursive(node.at(*operand))
            }
            _ => Ok(None),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::s6a::separation::ObservationIdentity;
    use super::super::node_source::Callee;
    use super::super::{InvocationBinding, Trail, ValuePathSubject};
    use super::super::{Location, ObjectEnvironment};
    use super::*;
    use crate::context::{EvalContext, StorageSettings};
    use filament_checked::node::CheckedLiteral;
    use filament_eval::StorageLimits;
    use filament_exact::{Bounds, Cancel, Value, ValueType};
    use filament_semantic_value::location::ExpressionOwner;
    use filament_semantic_value::provenance::OccurrenceKey;
    use ix_trace_rs::trace;

    /// A flat fixture arena for the otherwise unrepresentable nested Option
    /// read. Only the chain walkers read it; no evaluator admission is bypassed.
    #[derive(Clone, Copy)]
    struct Chain<'a> {
        nodes: &'a [NodeKind<usize>],
        index: usize,
        location: &'a Location,
        value_type: &'a ValueType,
    }

    impl<'a> NodeSource<'a> for Chain<'a> {
        type Child = usize;
        type Literal = CheckedLiteral;
        type Children = std::iter::Empty<Self>;
        fn kind(self) -> &'a NodeKind<usize> {
            &self.nodes[self.index]
        }
        fn literal(literal: &'a CheckedLiteral) -> &'a Value {
            &literal.0
        }
        fn at(self, index: usize) -> Self {
            Self { index, ..self }
        }
        fn value_type(self) -> &'a ValueType {
            self.value_type
        }
        fn location(self) -> Option<&'a Location> {
            Some(self.location)
        }
        fn occurrence(self) -> Option<OccurrenceKey> {
            None
        }
        fn occurrence_ref(self) -> Option<&'a OccurrenceKey> {
            None
        }
        fn children(self) -> Self::Children {
            panic!("chain walkers follow their single operand directly")
        }
        fn try_for_each_child<E>(self, _: &mut impl FnMut(Self) -> Result<(), E>) -> Result<(), E> {
            panic!("chain walkers follow their single operand directly")
        }
        fn callee(
            self,
            _: Option<&'a filament_checked::CheckedGraph>,
            _: usize,
        ) -> Option<Callee<'a, Self>> {
            None
        }
    }

    fn witnessed(depth: usize, compare: bool) {
        let (package, _) = super::super::tests::population_function_package();
        let graph = package.checked();
        let objects = ObjectEnvironment::default();
        let location = Location::root(ExpressionOwner::Expression);
        let field = filament_semantic_value::declaration::FieldRef::new(
            graph
                .scope()
                .types()
                .object_types()
                .next()
                .expect("fixture object")
                .key()
                .clone(),
            "x",
        );
        let chain = |head| {
            let mut nodes = vec![head];
            nodes.extend((0..depth).map(NodeKind::Value));
            nodes
        };
        let nodes = chain(NodeKind::Attribute {
            reference: 0,
            field,
            optional: true,
            derefed: false,
        });
        let non_attribute = chain(NodeKind::Local(0));
        let navigation = chain(NodeKind::Navigate {
            reference: 0,
            relationship: filament_checked::key::DeclarationKey::fixture("relationship"),
            role: "target".into(),
            near: filament_checked::node::EndSide::Source,
            unique: true,
        });
        let value_type = ValueType::Boolean;
        let root = Chain {
            nodes: &nodes,
            index: depth,
            location: &location,
            value_type: &value_type,
        };
        let bounds = Bounds::new(crate::test_support::value_limits(), Cancel::new());
        let mut ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes: 1 << 20,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        );
        let mut machine = Machine::new(
            graph.scope(),
            graph,
            None,
            &objects,
            &mut ctx,
            graph.dispatch_tables(),
        );
        for expected in [false, true] {
            if expected {
                machine.witnessed_reads.insert(location.clone());
            }
            assert_eq!(machine.reads_witnessed(root), expected);
            if compare {
                assert_eq!(
                    machine.reads_witnessed(root),
                    machine.reads_witnessed_recursive(root)
                );
            }
        }
        let observation = ObservationIdentity {
            authority: "test".into(),
            identity: "chain".into(),
        };
        let mut trail = Trail::new(observation.clone(), None);
        trail
            .read(
                &location,
                Some(RuntimeValuePath {
                    observation: observation.clone(),
                    subject: ValuePathSubject::Invocation {
                        invocation:
                            filament_semantic_value::value_path::InvocationIdentity::Observation(
                                observation,
                            ),
                        binding: InvocationBinding::Receiver,
                    },
                    steps: Vec::new(),
                }),
                machine.ctx.bounds(),
                machine.ctx.builder(),
            )
            .expect("the read path copy completes");
        machine.trail = Some(trail);
        let located = machine
            .located(root)
            .expect("the read path copy completes")
            .expect("the attribute has a read path");
        assert_eq!(located.steps.len(), depth);
        assert!(located
            .steps
            .iter()
            .all(|step| matches!(step, ValuePathStep::OptionValue)));
        if compare {
            let recursive = machine
                .located_recursive(root)
                .expect("the read path copy completes")
                .expect("the recursive oracle has the same read path");
            assert_eq!(located.observation, recursive.observation);
            assert_eq!(located.subject, recursive.subject);
            assert_eq!(recursive.steps.len(), depth);
            assert!(recursive
                .steps
                .iter()
                .all(|step| matches!(step, ValuePathStep::OptionValue)));
        }
        // A non-attribute leaf must stay false, even at a witnessed location.
        let root = Chain {
            nodes: &non_attribute,
            index: depth,
            location: &location,
            value_type: &value_type,
        };
        assert!(!machine.reads_witnessed(root));
        if compare {
            assert!(!machine.reads_witnessed_recursive(root));
        }
        assert!(!Machine::navigated(root));
        let root = Chain {
            nodes: &navigation,
            index: depth,
            location: &location,
            value_type: &value_type,
        };
        assert!(Machine::navigated(root));
        if compare {
            assert!(Machine::navigated_recursive(root));
        }
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_reads_witnessed_and_located_match_recursive() {
        for depth in 0..40 {
            witnessed(depth, true);
        }
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_reads_witnessed_and_located_deep() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| witnessed(100_000, false))
            .expect("small stack thread")
            .join()
            .expect("witnessed and unwitnessed reads complete");
    }
}
