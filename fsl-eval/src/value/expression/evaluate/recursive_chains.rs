// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356 Behavior 11 (TC-902), E13, E14, E15: the recursive bodies of
//! [`Machine::navigated`], [`Machine::located`] and
//! [`Machine::reads_witnessed`] that the iterative chain loops replaced
//! (#4539), kept verbatim (adapted only to compile) as the oracle those loops
//! are compared with. Only a test build has them (`test-support`); the
//! iterative walks call them only while
//! [`chain_oracle::recursive`](super::super::chain_oracle::recursive) is in
//! force on the calling thread.

use super::{Machine, NodeKind, NodeSource, RuntimeValuePath, ValuePathStep};

impl<'a, 'm, N: NodeSource<'a>> Machine<'a, 'm, N> {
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

    pub(super) fn located_recursive(&self, node: N) -> Option<RuntimeValuePath> {
        let trail = self.trail.as_ref()?;
        match node.kind() {
            NodeKind::Local(slot) => trail.element_paths.get(slot).cloned().or_else(|| {
                let subject = trail.bindings.get(*slot)?.clone()?;
                Some(RuntimeValuePath {
                    observation: trail.observation.clone(),
                    subject,
                    steps: Vec::new(),
                })
            }),
            NodeKind::Attribute { .. } | NodeKind::Field { .. } => node
                .location()
                .and_then(|location| trail.selection_path(location))
                .cloned(),
            NodeKind::Value(operand) => {
                let mut path = self.located_recursive(node.at(*operand))?;
                path.steps.push(ValuePathStep::OptionValue);
                Some(path)
            }
            NodeKind::Pre(operand) | NodeKind::Coerce(operand, _) => {
                self.located_recursive(node.at(*operand))
            }
            _ => None,
        }
    }
}
