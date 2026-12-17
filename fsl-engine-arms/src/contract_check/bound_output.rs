// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission for the retained bound execution and its JSON projection.

use std::mem::size_of;

use filament_exact::{Cancel, CancelCause, NodeKey, NodePathIter};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use fsl_replay_base::contract_check::vocabulary::{
    ContractCounterexampleDocument, DocumentArgument,
};
use serde_json::Value;

type JsonMember = (String, Value);

pub(super) enum Stop {
    Denied(OutputAdmissionFailure),
    Cancelled(CancelCause),
    Allocation,
}

impl From<OutputAdmissionFailure> for Stop {
    fn from(failure: OutputAdmissionFailure) -> Self {
        Self::Denied(failure)
    }
}

pub(super) struct Admission<'a> {
    pub output: &'a mut OutputAdmission,
    pub cancel: &'a Cancel,
}

impl Admission<'_> {
    pub(super) fn poll(&self) -> Result<(), Stop> {
        self.cancel
            .cause()
            .map_or(Ok(()), |cause| Err(Stop::Cancelled(cause)))
    }

    fn work(&mut self, units: usize) -> Result<(), Stop> {
        self.poll()?;
        Ok(self
            .output
            .admit_work(u64::try_from(units).unwrap_or(u64::MAX))?)
    }

    fn storage(&mut self, bytes: usize) -> Result<(), Stop> {
        Ok(self.output.admit_output_materialization(bytes)?)
    }

    fn text(&mut self, value: &str) -> Result<(), Stop> {
        self.work(value.len())?;
        self.storage(value.len())
    }

    fn push<T>(&mut self, stack: &mut Vec<T>, value: T) -> Result<(), Stop> {
        if stack.len() == stack.capacity() {
            self.storage(size_of::<T>())?;
            stack.try_reserve_exact(1).map_err(|_| Stop::Allocation)?;
        }
        stack.push(value);
        Ok(())
    }

    fn json(&mut self, root: &Value) -> Result<(), Stop> {
        enum Frame<'a> {
            Array(std::slice::Iter<'a, Value>),
            Object(serde_json::map::Iter<'a>),
        }
        let mut frames = Vec::new();
        let mut next = Some(root);
        loop {
            self.work(1)?;
            next = if let Some(value) = next {
                match value {
                    Value::Array(items) => {
                        self.storage(items.len().saturating_mul(size_of::<Value>()))?;
                        self.push(&mut frames, Frame::Array(items.iter()))?;
                    }
                    Value::Object(items) => {
                        self.storage(items.len().saturating_mul(size_of::<JsonMember>()))?;
                        self.push(&mut frames, Frame::Object(items.iter()))?;
                    }
                    Value::String(value) => self.text(value)?,
                    Value::Number(value) => self.text(value.as_str())?,
                    Value::Bool(_) | Value::Null => {}
                }
                None
            } else {
                let Some(frame) = frames.last_mut() else {
                    return Ok(());
                };
                let item = match frame {
                    Frame::Array(items) => items.next(),
                    Frame::Object(items) => match items.next() {
                        Some((name, value)) => {
                            self.text(name)?;
                            Some(value)
                        }
                        None => None,
                    },
                };
                if item.is_none() {
                    frames.pop();
                }
                item
            };
        }
    }

    fn arguments(&mut self, arguments: &[DocumentArgument], json: bool) -> Result<(), Stop> {
        let row_bytes = if json {
            size_of::<Value>()
        } else {
            size_of::<DocumentArgument>()
        };
        self.storage(arguments.len().saturating_mul(row_bytes))?;
        for argument in arguments {
            self.work(1)?;
            if json {
                self.object(&["parameter", "value"])?;
            }
            self.text(&argument.parameter)?;
            self.json(&argument.value)?;
        }
        Ok(())
    }

    fn object(&mut self, names: &[&str]) -> Result<(), Stop> {
        self.storage(names.len().saturating_mul(size_of::<JsonMember>()))?;
        for name in names {
            self.text(name)?;
        }
        Ok(())
    }

    /// In the typed copy the NodeKeys share their backing allocation. On the
    /// wire their borrowed paths are expanded by the existing identity codec.
    pub(super) fn document(
        &mut self,
        document: &ContractCounterexampleDocument,
        json: bool,
    ) -> Result<(), Stop> {
        self.work(1)?;
        let row_bytes = if json {
            self.object(&["type", "obligation", "violated", "bound", "executions"])?;
            self.object(&["node", "occurrence"])?;
            self.object(&["role", "ordinal"])?;
            self.text("contract-counterexample")?;
            self.text(document.obligation.as_str())?;
            self.node(&document.violated.node.0)?;
            size_of::<Value>()
        } else {
            self.storage(size_of::<ContractCounterexampleDocument>())?;
            size_of::<fsl_replay_base::contract_check::vocabulary::ContractExecutionDocument>()
        };
        self.text(&document.violated.occurrence.role)?;
        self.storage(document.executions.len().saturating_mul(row_bytes))?;
        for execution in &document.executions {
            self.work(1)?;
            if json {
                self.object(&[
                    "operation",
                    "context_object",
                    "pre_state",
                    "arguments",
                    "result",
                    "post_state",
                ])?;
                if let Some(node) = &execution.operation {
                    self.node(&node.0)?;
                }
            }
            self.json(&execution.pre_state)?;
            for value in [
                &execution.context_object,
                &execution.result,
                &execution.post_state,
            ]
            .into_iter()
            .flatten()
            {
                self.json(value)?;
            }
            self.arguments(&execution.arguments, json)?;
            if let Some(arguments) = &execution.abstract_arguments {
                if json {
                    self.object(&["abstract_arguments"])?;
                }
                self.arguments(arguments, json)?;
            }
            if let Some(concrete) = &execution.concrete {
                if json {
                    self.object(&["concrete"])?;
                    self.object(&["receiver", "pre_state", "arguments", "result", "post_state"])?;
                } else {
                    self.storage(std::mem::size_of_val(concrete.as_ref()))?;
                }
                self.json(&concrete.pre_state)?;
                for value in [&concrete.receiver, &concrete.result, &concrete.post_state]
                    .into_iter()
                    .flatten()
                {
                    self.json(value)?;
                }
                self.arguments(&concrete.arguments, json)?;
            }
        }
        self.poll()
    }

    fn node(&mut self, node: &NodeKey) -> Result<(), Stop> {
        project_node_key(node, &mut NodeAdmission(self))
    }
}

// WireNodeId serializes through a temporary JSON tree. Each event funds that
// tree and the serializer's retained copy before either is built.
struct NodeAdmission<'a, 'b>(&'a mut Admission<'b>);

impl NodeIdentitySink for NodeAdmission<'_, '_> {
    type Error = Stop;

    fn visit(&mut self) -> Result<(), Stop> {
        self.0.work(1)
    }
    fn begin_object(&mut self) -> Result<(), Stop> {
        self.0.storage(2 * size_of::<Value>())
    }
    fn name(&mut self, name: &'static str) -> Result<(), Stop> {
        self.0.storage(2 * size_of::<JsonMember>())?;
        self.0.text(name)?;
        self.0.text(name)
    }
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Stop> {
        self.0
            .storage(2 * ordinal.checked_ilog10().map_or(1, |n| (n + 1) as usize))
    }
    fn text(&mut self, value: &str) -> Result<(), Stop> {
        self.0.storage(2 * size_of::<Value>())?;
        self.0.text(value)?;
        self.0.text(value)
    }
    fn begin_array(&mut self) -> Result<(), Stop> {
        self.0.storage(2 * size_of::<Value>())
    }
    fn end_array(&mut self) -> Result<(), Stop> {
        Ok(())
    }
    fn end_object(&mut self) -> Result<(), Stop> {
        Ok(())
    }
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<NodePathIter<'a>>,
        path: NodePathIter<'a>,
    ) -> Result<(), Stop> {
        // The wire codec's frame also retains its owned path until close.
        self.0
            .storage(size_of::<Vec<Value>>() + size_of::<String>() + size_of::<u64>())?;
        self.0.push(stack, path)
    }
}
