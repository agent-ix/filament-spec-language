// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind frozen operations to the safe executor before invoking generated Rust.

use std::collections::HashMap;

use filament_checked::node::Arithmetic;
use filament_exact::{NodeKey, Value};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use fsl_foundation::identity_text::WireLimits;
use fsl_package_read::reader_protocol_projection::ReaderProtocolFunction;
use fsl_package_read::BareWorld;
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use crate::executor::{Executor, Halt};
use crate::executor_data::OperandMeta;
use crate::{
    CallGraph, CallKind, FunctionId, Instr, Machine, NativeArithmetic, OpId, Repr, Terminator,
};

use super::operands::{self, Bound};
use super::operations::{decode_literal, FrozenOperation, Kind};
use super::validate::slot;
use super::{ContentDigest, ExecutionHalt, Projection, ProjectionError};

type RunPrimitive = fn(&mut Executor<'_, '_>, [Repr; 2], i64, i64) -> Result<i64, Halt>;

enum Resolved<'g> {
    Primitive(RunPrimitive),
    Literal(Value),
    NativeCheck(NativeArithmetic),
    Bound(Bound<'g>),
}

struct Operation<'g> {
    meta: OperandMeta,
    resolved: Resolved<'g>,
}

/// The read AOT plan with its operation payloads decoded against the admitted graph.
pub struct RuntimePlan<'g> {
    operations: Vec<Operation<'g>>,
    pub(super) identities: Vec<Option<NodeKey>>,
    pub(super) projection: &'g Projection,
    pub(super) authority: Authority<'g>,
}

pub(super) enum Authority<'g> {
    Source(&'g SourceCheckedGraph),
    Reader {
        world: &'g BareWorld,
        selected: ReaderProtocolFunction<'g>,
    },
}

impl Authority<'_> {
    pub(super) fn types(&self) -> &TypeEnvironment {
        match self {
            Self::Source(graph) => graph.scope().types(),
            Self::Reader { world, .. } => world.types(),
        }
    }
}

impl<'g> RuntimePlan<'g> {
    /// The admitted type environment used by the linked runtime.
    pub fn types(&self) -> &TypeEnvironment {
        self.authority.types()
    }

    /// The expression locations admitted while binding this frozen plan.
    /// Result readers can use these checked owners to resolve returned stops.
    pub fn expression_locations(
        &self,
    ) -> impl ExactSizeIterator<Item = &ExpressionLocation> + '_ {
        self.operations
            .iter()
            .map(|operation| &operation.meta.location)
    }

    /// Decode one canonical argument against this package's admitted type authority.
    pub fn decode_value(
        &self,
        exact_value: &str,
        limits: WireLimits<'_>,
    ) -> Result<Value, ProjectionError> {
        decode_literal(exact_value, self.authority.types(), limits)
    }

    /// Link operation tags to the shared executor and materialize the exact payloads.
    #[implements("FR-1059-AC-6")]
    pub fn bind(
        projection: &'g Projection,
        read: &'g fsl_package::OriginalPackageRead<'_>,
        limits: WireLimits<'_>,
    ) -> Result<Self, ProjectionError> {
        let read = read.admitted_read();
        if ContentDigest::package(read.canonical_bytes()).to_string() != projection.0.package_digest
        {
            return Err(ProjectionError::Binding);
        }
        let graph = read.source().checker_record();
        verify_source_calls(projection, graph, &limits)?;
        Self::bind_from(
            projection,
            Authority::Source(graph),
            limits,
            |kind, location| operands::bind(kind, graph, location, &limits),
        )
    }

    pub(super) fn bind_from(
        projection: &'g Projection,
        authority: Authority<'g>,
        limits: WireLimits<'_>,
        bind_operand: impl Fn(&Kind, &ExpressionLocation) -> Result<Bound<'g>, ProjectionError>,
    ) -> Result<Self, ProjectionError> {
        let types = authority.types();
        let mut native = native_checks(projection, &limits)?;
        let operations = projection
            .0
            .operations
            .iter()
            .zip(&mut native)
            .map(|(raw, native)| {
                limits.bounds.poll()?;
                let FrozenOperation {
                    operation,
                    operands,
                    location,
                    sites,
                } = raw;
                let location = location.clone().read();
                let resolved = match operation {
                    Kind::Literal { value } => {
                        Resolved::Literal(decode_literal(value, types, limits)?)
                    }
                    Kind::CheckNative => Resolved::NativeCheck(
                        native
                            .take()
                            .ok_or(ProjectionError::Reference("native check is unused"))?,
                    ),
                    kind => match primitive(kind) {
                        Some(run) => Resolved::Primitive(run),
                        None => Resolved::Bound(bind_operand(kind, &location)?),
                    },
                };
                Ok(Operation {
                    meta: OperandMeta {
                        operands: operands.map(Repr::from),
                        location,
                        sites: sites.clone().map(|site| site.map(|wire| wire.read())),
                    },
                    resolved,
                })
            })
            .collect::<Result<_, ProjectionError>>()?;
        let identities = (0..projection.functions().len())
            .map(|id| projection.function_identity(FunctionId(id), &limits))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            operations,
            identities,
            projection,
            authority,
        })
    }

    /// Invoke one already-linked operation for the current generated Rust block.
    pub fn invoke(
        &self,
        id: OpId,
        state: &mut Executor<'_, '_>,
        operands: (i64, i64),
    ) -> Result<i64, ExecutionHalt> {
        let operation = self
            .operations
            .get(id.0)
            .ok_or(ExecutionHalt::Fault("aot-operation-id"))?;
        let (left, right) = operands;
        state.invoke_aot(
            &operation.meta,
            operands,
            |state, location| match &operation.resolved {
                Resolved::Primitive(run) => run(state, operation.meta.operands, left, right),
                Resolved::Literal(value) => state.run_literal(value),
                Resolved::NativeCheck(check) => state.run_check_native(check, left, right),
                Resolved::Bound(run) => run(state, operation.meta.operands, left, right, location),
            },
        )
    }
}

fn verify_source_calls(
    projection: &Projection,
    graph: &SourceCheckedGraph,
    limits: &WireLimits<'_>,
) -> Result<(), ProjectionError> {
    let mut native = Vec::new();
    let mut pending = Vec::new();
    for (id, function) in projection.functions().iter().enumerate() {
        for block in &function.blocks {
            limits.bounds.poll()?;
            if let Terminator::Call {
                callee,
                kind: CallKind::Native,
                location,
                ..
            } = &block.end
            {
                let ExpressionOwner::Body { index: caller, .. } = &function.location.origin else {
                    return Err(ProjectionError::Reference("unproven checked native caller"));
                };
                if graph.function_identity_at(*caller)
                    != projection.function_identity(FunctionId(id), limits)?
                {
                    return Err(ProjectionError::Binding);
                }
                native.push((*caller, *callee, location));
                pending.push(*caller);
            }
        }
    }
    let mut sites = HashMap::new();
    while let Some(caller) = pending.pop() {
        limits.bounds.poll()?;
        if sites.contains_key(&caller) {
            continue;
        }
        let calls = crate::lower::checked_function_calls(graph, caller)
            .map_err(ProjectionError::Prepare)?;
        pending.extend(calls.iter().map(|(callee, _)| *callee));
        sites.insert(caller, calls);
    }
    let calls = CallGraph::new(
        &sites
            .iter()
            .map(|(&caller, calls)| (caller, calls.iter().map(|(callee, _)| *callee).collect()))
            .collect(),
    );
    for (caller, callee, location) in native {
        let matched = sites[&caller]
            .iter()
            .find(|(_, site)| site.location() == location);
        let Some((target, _)) = matched else {
            return Err(ProjectionError::Reference("unproven checked native call"));
        };
        if calls.kind(Some(caller), *target) != CallKind::Native
            || graph.function_identity_at(*target)
                != projection.function_identity(callee, limits)?
        {
            return Err(ProjectionError::Reference("unproven checked native call"));
        }
    }
    Ok(())
}

fn native_checks(
    projection: &Projection,
    limits: &WireLimits<'_>,
) -> Result<Vec<Option<NativeArithmetic>>, ProjectionError> {
    let mut checks = vec![None; projection.0.operations.len()];
    for function in &projection.0.functions {
        for block in &function.blocks {
            for instruction in &block.instrs {
                limits.bounds.poll()?;
                let Instr::Native {
                    dst,
                    check,
                    machine,
                    args,
                } = instruction
                else {
                    continue;
                };
                let [Some(left), Some(right)] = args else {
                    return Err(ProjectionError::Reference("native check arity"));
                };
                let operator = match machine {
                    Machine::Add => Arithmetic::Add,
                    Machine::Subtract => Arithmetic::Subtract,
                    Machine::Multiply => Arithmetic::Multiply,
                    Machine::Negate | Machine::Modulo => {
                        return Err(ProjectionError::Reference("native check operation"));
                    }
                };
                let (_, native, result) = crate::body::native_arithmetic(
                    operator,
                    slot(function, *left)?,
                    slot(function, *right)?,
                )
                .ok_or(ProjectionError::Reference("native arithmetic capacity"))?;
                let stored = checks
                    .get_mut(check.0)
                    .ok_or(ProjectionError::Reference("native check"))?;
                if slot(function, *dst)? != result || stored.is_some() {
                    return Err(ProjectionError::Reference(
                        "native check result or identity",
                    ));
                }
                *stored = Some(NativeArithmetic {
                    plan: native,
                    unary: false,
                });
            }
        }
    }
    Ok(checks)
}

fn primitive(kind: &Kind) -> Option<RunPrimitive> {
    Some(match kind {
        Kind::Literal { .. }
        | Kind::CheckNative
        | Kind::BuildValue { .. }
        | Kind::BuildRecord
        | Kind::BuildTuple
        | Kind::BuildUnion
        | Kind::BuildCollection
        | Kind::Present
        | Kind::OptionValue
        | Kind::OptionSome { .. }
        | Kind::Field
        | Kind::TupleProject
        | Kind::UnionIsMember { .. }
        | Kind::UnionPayload { .. }
        | Kind::Equality { .. }
        | Kind::Contains { .. }
        | Kind::RemoveOne { .. }
        | Kind::Flatten
        | Kind::ConvertCollection
        | Kind::ConvertDecimal
        | Kind::ConvertText
        | Kind::ConvertScalar { .. }
        | Kind::Coerce
        | Kind::Reaches => return None,
        Kind::Divide
        | Kind::ExactDivide
        | Kind::Order
        | Kind::Rational
        | Kind::RationalNegate
        | Kind::Decimal
        | Kind::DecimalNegate
        | Kind::SequencePush { .. }
        | Kind::SequenceFinish
        | Kind::PopulationObjects
        | Kind::NamedAllInstances
        | Kind::IterationStart { .. }
        | Kind::IterationNext { .. }
        | Kind::IterationAccumulator { .. }
        | Kind::IterationAbsorb { .. }
        | Kind::IterationFinish { .. } => return None,
        Kind::Add => |state, repr, a, b| state.run_integer_add(repr, a, b),
        Kind::Subtract => |state, repr, a, b| state.run_integer_subtract(repr, a, b),
        Kind::Multiply => |state, repr, a, b| state.run_integer_multiply(repr, a, b),
        Kind::Modulo => |state, repr, a, b| state.run_modulo(repr, a, b),
        Kind::Negate => |state, repr, a, _| state.run_negate(repr, a),
        Kind::MaterializeInteger => |state, repr, a, _| state.run_materialize(repr, a),
        Kind::UnboxInteger => |state, _, a, _| state.run_unbox(a),
        Kind::Not => |state, _, a, _| state.run_not(a),
        Kind::And => |state, _, a, b| state.run_and(a, b),
        Kind::Or => |state, _, a, b| state.run_or(a, b),
        Kind::Implies => |state, _, a, b| state.run_implies(a, b),
        Kind::Size => |state, _, a, _| state.run_size(a),
        Kind::Index => |state, repr, a, b| state.run_index(repr, a, b),
        Kind::DropFirst => |state, _, a, _| state.run_drop_first(a),
        Kind::BuildStart => |state, _, _, _| state.run_build_start(),
        Kind::SequenceBound => |state, repr, a, _| state.run_sequence_bound(repr, a),
        Kind::SequenceStart => |state, repr, a, b| state.run_sequence_start(repr, a, b),
        Kind::SequenceHasNext => |state, _, a, _| state.run_sequence_has_next(a),
        Kind::SequenceAdvance => |state, _, a, _| state.run_sequence_advance(a),
    })
}
