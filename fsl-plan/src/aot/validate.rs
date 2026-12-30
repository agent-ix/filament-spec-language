// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural admission of a decoded control-flow projection.

use std::collections::HashMap;

use fsl_foundation::identity_text::{node_from_text, node_text, WireLimits};

use crate::{
    BlockId, CallGraph, CallKind, Edge, Function, FunctionId, Instr, Rep, SlotId, Terminator,
};

use super::operations::Kind;
use super::{Document, ProjectionError};

type Invalid = ProjectionError;

impl Document {
    pub(super) fn validate(&self, limits: &WireLimits<'_>) -> Result<(), Invalid> {
        if self.entries.is_empty() || self.identities.len() != self.functions.len() {
            return Err(Invalid::Reference("entry or function identity table"));
        }
        for entry in &self.entries {
            self.function(entry.function)?;
        }
        for identity in self.identities.iter().flatten() {
            limits.bounds.poll()?;
            let key =
                node_from_text(identity, limits)?.ok_or(Invalid::Reference("function identity"))?;
            if node_text(&key, limits)? != *identity {
                return Err(Invalid::Reference("noncanonical function identity"));
            }
        }
        for function in &self.functions {
            self.validate_function(function, limits)?;
        }
        self.validate_native_calls(limits)
    }

    fn validate_native_calls(&self, limits: &WireLimits<'_>) -> Result<(), Invalid> {
        let edges = self
            .functions
            .iter()
            .enumerate()
            .map(|(index, function)| {
                let targets = function.blocks.iter().filter_map(|block| match &block.end {
                    Terminator::Call { callee, .. } | Terminator::TailCall { callee, .. } => {
                        Some(callee.0)
                    }
                    _ => None,
                });
                (index, targets.collect())
            })
            .collect::<HashMap<_, _>>();
        let calls = CallGraph::new(&edges);
        for (caller, function) in self.functions.iter().enumerate() {
            for block in &function.blocks {
                limits.bounds.poll()?;
                if let Terminator::Call {
                    callee,
                    kind: CallKind::Native,
                    ..
                } = &block.end
                {
                    if calls.kind(Some(caller), callee.0) != CallKind::Native {
                        return Err(Invalid::Reference("unproven native call role"));
                    }
                }
            }
        }
        Ok(())
    }

    fn function(&self, id: FunctionId) -> Result<&Function, Invalid> {
        self.functions
            .get(id.0)
            .ok_or(Invalid::Reference("function"))
    }

    fn validate_function(
        &self,
        function: &Function,
        limits: &WireLimits<'_>,
    ) -> Result<(), Invalid> {
        if function.blocks.is_empty() {
            return Err(Invalid::Reference("entry block"));
        }
        for &parameter in function.params.iter().flatten() {
            slot(function, parameter)?;
        }
        for rep in function.slots.iter().chain([&function.result]) {
            if matches!(rep, Rep::Int { low, high } if low > high) {
                return Err(Invalid::Reference("integer interval"));
            }
        }
        for block in &function.blocks {
            limits.bounds.poll()?;
            for &parameter in &block.params {
                slot(function, parameter)?;
            }
            for instruction in &block.instrs {
                limits.bounds.poll()?;
                self.instruction(function, instruction)?;
            }
            self.transfer(function, &block.end)?;
        }
        Ok(())
    }

    fn instruction(&self, function: &Function, instruction: &Instr) -> Result<(), Invalid> {
        match instruction {
            Instr::Const { dst, word } => {
                let fits = match slot(function, *dst)? {
                    Rep::Boolean => matches!(word, 0 | 1),
                    Rep::Int { low, high } => (low..=high).contains(word),
                    Rep::Handle => false,
                };
                if !fits {
                    return Err(Invalid::Reference("constant representation"));
                }
            }
            Instr::HasItem { dst, item } => {
                if slot(function, *dst)? != Rep::Boolean {
                    return Err(Invalid::Reference("cursor test representation"));
                }
                slot(function, *item)?;
            }
            Instr::Kernel { dst, op, args }
            | Instr::Native {
                dst,
                check: op,
                args,
                ..
            } => {
                slot(function, *dst)?;
                let operation = self
                    .operations
                    .get(op.0)
                    .ok_or(Invalid::Reference("operation"))?;
                let native = matches!(instruction, Instr::Native { .. });
                if native != matches!(operation.operation, Kind::CheckNative) {
                    return Err(Invalid::Reference("native check"));
                }
                for &argument in args.iter().flatten() {
                    slot(function, argument)?;
                }
            }
        }
        Ok(())
    }

    fn transfer(&self, function: &Function, transfer: &Terminator) -> Result<(), Invalid> {
        match transfer {
            Terminator::Return(result) => {
                require_flow(
                    slot(function, *result)?,
                    function.result,
                    "return representation",
                )?;
            }
            Terminator::Jump(edge) => edge_arguments(function, edge)?,
            Terminator::Branch {
                on,
                then,
                otherwise,
                ..
            } => {
                if slot(function, *on)? != Rep::Boolean {
                    return Err(Invalid::Reference("branch selector"));
                }
                edge_arguments(function, then)?;
                edge_arguments(function, otherwise)?;
            }
            Terminator::Call {
                callee,
                args,
                resume,
                ..
            }
            | Terminator::TailCall {
                callee,
                args,
                resume,
                ..
            } => {
                let target = self.function(*callee)?;
                let [result] = block_params(function, *resume)? else {
                    return Err(Invalid::Reference("call or resume arity"));
                };
                if target.params.len() != args.len() {
                    return Err(Invalid::Reference("call or resume arity"));
                }
                require_flow(
                    target.result,
                    slot(function, *result)?,
                    "resume representation",
                )?;
                if matches!(transfer, Terminator::TailCall { .. }) {
                    require_flow(target.result, function.result, "tail result representation")?;
                }
                for (&argument, &parameter) in args.iter().zip(&target.params) {
                    let argument = slot(function, argument)?;
                    if let Some(parameter) = parameter {
                        let parameter = slot(target, parameter)?;
                        // Calls convert arguments through the exact-value frame. Integer
                        // ranges are checked on the converted value, after guarded narrowing.
                        if matches!(
                            (argument, parameter),
                            (Rep::Boolean, Rep::Int { .. }) | (Rep::Int { .. }, Rep::Boolean)
                        ) {
                            return Err(Invalid::Reference("call argument representation"));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

pub(super) fn slot(function: &Function, id: SlotId) -> Result<Rep, Invalid> {
    function
        .slots
        .get(id.0)
        .copied()
        .ok_or(Invalid::Reference("slot"))
}

fn block_params(function: &Function, id: BlockId) -> Result<&[SlotId], Invalid> {
    function
        .blocks
        .get(id.0)
        .map(|block| block.params.as_slice())
        .ok_or(Invalid::Reference("block"))
}

fn edge_arguments(function: &Function, edge: &Edge) -> Result<(), Invalid> {
    let parameters = block_params(function, edge.to)?;
    if parameters.len() != edge.args.len() {
        return Err(Invalid::Reference("edge arity"));
    }
    for (&argument, &parameter) in edge.args.iter().zip(parameters) {
        require_flow(
            slot(function, argument)?,
            slot(function, parameter)?,
            "edge representation",
        )?;
    }
    Ok(())
}

fn require_flow(from: Rep, to: Rep, error: &'static str) -> Result<(), Invalid> {
    if from.can_flow_to(to) {
        Ok(())
    } else {
        Err(Invalid::Reference(error))
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
    use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
    use ix_trace_rs::trace;

    use super::*;
    use crate::Block;

    #[test]
    #[trace("FR-1059-AC-6")]
    fn checks_raw_transfers_and_rejects_unproven_native_roles() {
        let bounded = Rep::Int { low: 0, high: 9 };
        let location = ExpressionLocation::at(ExpressionOwner::Expression, &[0]);
        let mut document = Document {
            version: String::new(),
            package_digest: String::new(),
            entries: vec![],
            functions: vec![Function {
                location: location.clone(),
                params: vec![Some(SlotId(0))],
                slots: vec![bounded, Rep::Handle, Rep::Int { low: 0, high: 0 }],
                blocks: vec![
                    Block {
                        params: vec![],
                        instrs: vec![],
                        end: Terminator::Return(SlotId(0)),
                    },
                    Block {
                        params: vec![SlotId(2)],
                        instrs: vec![],
                        end: Terminator::Return(SlotId(2)),
                    },
                ],
                result: bounded,
            }],
            identities: vec![],
            operations: vec![],
        };
        let function = &document.functions[0];
        assert!(matches!(
            document.transfer(function, &Terminator::Return(SlotId(1))),
            Err(Invalid::Reference("return representation"))
        ));
        assert!(matches!(
            document.transfer(
                function,
                &Terminator::Jump(Edge {
                    to: BlockId(1),
                    args: vec![SlotId(0)]
                })
            ),
            Err(Invalid::Reference("edge representation"))
        ));
        let call = Terminator::Call {
            callee: FunctionId(0),
            args: vec![SlotId(1)],
            resume: BlockId(1),
            kind: CallKind::Native,
            location,
        };
        assert!(matches!(
            document.transfer(function, &call),
            Err(Invalid::Reference("resume representation"))
        ));
        let function = &mut document.functions[0];
        function.blocks[1].params = vec![SlotId(0)];
        function.blocks[0].end = call;
        let function = &document.functions[0];
        assert!(document.transfer(function, &function.blocks[0].end).is_ok());
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 64,
                decimal_digits: 16,
                scale_expansion: 16,
                text_input_bytes: 1024,
                text_scalars: 1024,
                normalized_scalars: 1024,
                unit_edges: 16,
                value_occurrences: 32,
            },
            Cancel::new(),
        );
        let storage = StorageBudget::new(StorageClass::Workspace, 1024);
        assert!(matches!(
            document.validate_native_calls(&WireLimits::new(&bounds, &storage)),
            Err(Invalid::Reference("unproven native call role"))
        ));
    }
}
