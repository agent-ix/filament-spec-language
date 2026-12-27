// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve selected entries and their callees into an executable plan.

use std::collections::{HashMap, HashSet, VecDeque};

use filament_checked::CheckedNode;
use filament_eval::UntranslatableConstruct;
use filament_exact::ValueType;
use fsl_eval::execution::coverage::{
    first_outside_body_with_calls, CoverageLocation, OutsideCoverage,
};
use fsl_eval::execution::{BackendCoverage, PrepareFailure, PrepareSteps};
use fsl_semantics::check::SourceCheckedGraph;
use ix_trace_rs::implements;

use crate::analysis::analysis;
use crate::body::lower_body_with_order_literals;
use crate::builder::fault;
use crate::{
    BodyFailure, CallGraph, CallTarget, Function, FunctionId, Instr, KernelOp, OpId, Operation,
    Plan, Rep, Terminator,
};

/// One requested entry, in caller order.
pub enum Root<'g> {
    /// A source function selected by checked function index.
    Function(usize),
    /// A checked state clause and the parameter slots it accepts.
    Body {
        /// Parameter representations in original declaration order.
        params: Vec<Option<Rep>>,
        /// The checked root node.
        body: CheckedNode<'g>,
    },
}

/// The translated functions and a result for each requested root.
pub struct Lowered<'g> {
    /// The closed set of supported functions.
    pub plan: Plan<'g>,
    /// Results aligned to the input roots.
    pub roots: Vec<Result<FunctionId, OutsideCoverage>>,
}

struct Body<'g> {
    node: CheckedNode<'g>,
    params: Vec<Option<Rep>>,
    calls: Vec<(usize, CheckedNode<'g>)>,
    failure: Option<OutsideCoverage>,
}

/// Lower the requested functions and clauses with all reachable supported callees.
///
/// # Errors
/// Propagates cancellation, preparation limits and checked graph invariant failures.
#[implements("FR-560-AC-3", "FR-560-AC-9")]
pub fn lower<'g>(
    graph: &'g SourceCheckedGraph,
    roots: &[Root<'g>],
    coverage: &BackendCoverage,
    meter: &mut PrepareSteps<'_>,
) -> Result<Lowered<'g>, PrepareFailure> {
    lower_entries(graph, roots, coverage, meter, false)
}

/// Lower checked roots, representing exact i64 literals that supply an integer
/// ordering operand as singleton registers, including through conditional arms.
/// Intended for bounded proposal targets with independent native accounting.
///
/// # Errors
/// Propagates cancellation, preparation limits and checked graph invariant failures.
#[implements("FR-1085-AC-3")]
pub fn lower_with_signed_order_literals<'g>(
    graph: &'g SourceCheckedGraph,
    roots: &[Root<'g>],
    coverage: &BackendCoverage,
    meter: &mut PrepareSteps<'_>,
) -> Result<Lowered<'g>, PrepareFailure> {
    lower_entries(graph, roots, coverage, meter, true)
}

fn lower_entries<'g>(
    graph: &'g SourceCheckedGraph,
    roots: &[Root<'g>],
    coverage: &BackendCoverage,
    meter: &mut PrepareSteps<'_>,
    signed_order_literals: bool,
) -> Result<Lowered<'g>, PrepareFailure> {
    let mut source_ids = HashMap::new();
    let mut source_order = Vec::new();
    let mut bodies = Vec::new();
    let mut root_bodies = Vec::with_capacity(roots.len());
    let mut reached = VecDeque::new();
    for root in roots {
        if let Root::Body { params, body } = root {
            let mut entry = scan(graph, coverage, &[], *body)?;
            entry.params.clone_from(params);
            reached.extend(entry.calls.iter().map(|(callee, _)| *callee));
            root_bodies.push(Some(bodies.len()));
            bodies.push(entry);
        } else if let Root::Function(index) = root {
            reached.push_back(*index);
            root_bodies.push(None);
        }
    }
    while let Some(index) = reached.pop_front() {
        if source_ids.contains_key(&index) {
            continue;
        }
        let function = graph
            .checked()
            .functions()
            .function_state(index)
            .ok_or_else(|| fault("plan-checked-function-present"))?;
        let identity = graph
            .function_identity_at(index)
            .ok_or_else(|| fault("plan-checked-function-identity"))?;
        let callable = graph.checked().functions().callable_by_identity(&identity);
        let entry = if let Some(callable) = callable {
            scan(graph, coverage, callable.parameters(), function.body())?
        } else {
            Body {
                node: function.body(),
                params: Vec::new(),
                calls: Vec::new(),
                failure: Some(outside_type(function.body())?),
            }
        };
        source_ids.insert(index, bodies.len());
        source_order.push(index);
        reached.extend(entry.calls.iter().map(|(callee, _)| *callee));
        bodies.push(entry);
    }
    let clause_count = bodies.len() - source_order.len();
    let edges = source_order
        .iter()
        .map(|index| {
            (
                *index,
                bodies[source_ids[index]]
                    .calls
                    .iter()
                    .map(|(callee, _)| *callee)
                    .collect(),
            )
        })
        .collect();
    let calls = CallGraph::new(&edges);
    let results = bodies
        .iter()
        .map(|body| Rep::for_type(body.node.value_type()))
        .collect::<Vec<_>>();
    let mut ops = Vec::new();
    let mut lowered = Vec::with_capacity(bodies.len());
    for (index, body) in bodies.iter_mut().enumerate() {
        let caller = index
            .checked_sub(clause_count)
            .and_then(|index| source_order.get(index))
            .copied();
        let target = |callee| {
            let id = *source_ids.get(&callee)?;
            Some(CallTarget {
                function: FunctionId(id),
                result: results[id]?,
                kind: calls.kind(caller, callee),
            })
        };
        let compiled = match (&body.failure, results[index]) {
            (None, Some(result)) => {
                match lower_body_with_order_literals(
                    body.node,
                    &body.params,
                    result,
                    &target,
                    &mut ops,
                    meter,
                    signed_order_literals,
                ) {
                    Ok(compiled) => Some(compiled),
                    Err(BodyFailure::Prepare(failure)) => return Err(failure),
                    Err(BodyFailure::Outside(outside)) => {
                        body.failure = Some(outside);
                        None
                    }
                }
            }
            _ => None,
        };
        lowered.push(compiled);
    }
    let failure = settle(graph, &bodies, &source_ids)?;
    let mut indices = vec![None; bodies.len()];
    let mut functions = Vec::new();
    let mut identities = Vec::new();
    for (index, body) in lowered.into_iter().enumerate() {
        if failure[index].is_none() {
            let function = body.ok_or_else(|| fault("plan-success-has-body"))?;
            indices[index] = Some(FunctionId(functions.len()));
            functions.push(function);
            let identity = index
                .checked_sub(clause_count)
                .and_then(|index| source_order.get(index))
                .and_then(|index| graph.function_identity_at(*index));
            identities.push(identity);
        }
    }
    for function in &mut functions {
        remap_calls(function, &indices)?;
    }
    let ops = compact_ops(&mut functions, ops)?;
    let roots = roots
        .iter()
        .zip(root_bodies)
        .map(|(root, id)| {
            let id = match root {
                Root::Function(index) => source_ids[index],
                Root::Body { .. } => id.ok_or_else(|| fault("plan-root-body-present"))?,
            };
            match &failure[id] {
                Some(failure) => Ok(Err(copy_outside(failure)?)),
                None => Ok(Ok(indices[id].ok_or_else(|| fault("plan-root-lowered"))?)),
            }
        })
        .collect::<Result<Vec<_>, PrepareFailure>>()?;
    Ok(Lowered {
        plan: Plan {
            functions,
            identities,
            ops,
        },
        roots,
    })
}

fn compact_ops<'g>(
    functions: &mut [Function],
    ops: Vec<Operation<KernelOp<'g>>>,
) -> Result<Vec<Operation<KernelOp<'g>>>, PrepareFailure> {
    let mut ops = ops.into_iter().map(Some).collect::<Vec<_>>();
    let mut remapped = vec![None; ops.len()];
    let mut retained = Vec::new();
    for function in functions {
        for block in &mut function.blocks {
            for instruction in &mut block.instrs {
                let slot = match instruction {
                    Instr::Kernel { op, .. } | Instr::Native { check: op, .. } => op,
                    Instr::Const { .. } | Instr::HasItem { .. } => continue,
                };
                let old = slot.0;
                let id = if let Some(id) = remapped[old] {
                    id
                } else {
                    let id = OpId(retained.len());
                    let operation = ops[old]
                        .take()
                        .ok_or_else(|| fault("plan-operation-present"))?;
                    retained.push(operation);
                    remapped[old] = Some(id);
                    id
                };
                *slot = id;
            }
        }
    }
    Ok(retained)
}

pub(crate) fn checked_function_calls<'g>(
    graph: &'g SourceCheckedGraph,
    index: usize,
) -> Result<Vec<(usize, CheckedNode<'g>)>, PrepareFailure> {
    let functions = graph.checked().functions();
    let node = functions
        .function_state(index)
        .ok_or_else(|| fault("plan-checked-function-present"))?;
    let identity = graph
        .function_identity_at(index)
        .ok_or_else(|| fault("plan-checked-function-identity"))?;
    let callable = functions
        .callable_by_identity(&identity)
        .ok_or_else(|| fault("plan-checked-callable-present"))?;
    Ok(scan(graph, crate::coverage(), callable.parameters(), node.body())?.calls)
}

fn scan<'g>(
    graph: &'g SourceCheckedGraph,
    coverage: &BackendCoverage,
    parameters: &[(String, ValueType)],
    node: CheckedNode<'g>,
) -> Result<Body<'g>, PrepareFailure> {
    let mut calls = Vec::new();
    let context = analysis();
    let failure = first_outside_body_with_calls(
        graph.checked(),
        parameters,
        node,
        coverage,
        context.bounds(),
        context.storage(),
        |callee, site| calls.push((callee, site)),
    )?;
    let failure = match failure {
        None if Rep::for_type(node.value_type()).is_none() => Some(outside_type(node)?),
        failure => failure,
    };
    Ok(Body {
        node,
        params: parameters.iter().map(|(_, ty)| Rep::for_type(ty)).collect(),
        calls,
        failure,
    })
}

fn outside_type(node: CheckedNode<'_>) -> Result<OutsideCoverage, PrepareFailure> {
    let context = analysis();
    Ok(OutsideCoverage {
        construct: UntranslatableConstruct::ValueType(Box::new(
            node.value_type()
                .checked_copy(context.bounds(), context.storage())?,
        )),
        location: CoverageLocation::expression(node.location().clone()),
    })
}

fn copy_outside(outside: &OutsideCoverage) -> Result<OutsideCoverage, PrepareFailure> {
    let construct = match &outside.construct {
        UntranslatableConstruct::ValueType(ty) => {
            let context = analysis();
            UntranslatableConstruct::ValueType(Box::new(
                ty.checked_copy(context.bounds(), context.storage())?,
            ))
        }
        UntranslatableConstruct::ExpressionForm(form) => {
            UntranslatableConstruct::ExpressionForm(form.clone())
        }
        UntranslatableConstruct::Operation(key) => UntranslatableConstruct::Operation(key.clone()),
    };
    Ok(OutsideCoverage {
        construct,
        location: outside.location.clone(),
    })
}

#[implements("FR-560-AC-3")]
fn settle(
    graph: &SourceCheckedGraph,
    bodies: &[Body<'_>],
    ids: &HashMap<usize, usize>,
) -> Result<Vec<Option<OutsideCoverage>>, PrepareFailure> {
    let mut predecessors = vec![Vec::new(); bodies.len()];
    for (caller, body) in bodies.iter().enumerate() {
        for (callee, _) in &body.calls {
            predecessors[ids[callee]].push(caller);
        }
    }
    let mut failed = vec![false; bodies.len()];
    let mut pending = bodies
        .iter()
        .enumerate()
        .filter_map(|(index, body)| body.failure.as_ref().map(|_| index))
        .collect::<Vec<_>>();
    while let Some(index) = pending.pop() {
        if !failed[index] {
            failed[index] = true;
            pending.extend(&predecessors[index]);
        }
    }
    bodies
        .iter()
        .enumerate()
        .map(|(caller, body)| {
            if !failed[caller] {
                return Ok(None);
            }
            // Reachability has already established that this member reaches
            // a direct refusal. A single dependency identifies the site
            // without walking the same long cycle once for every member.
            if let (None, [(_, site)]) = (&body.failure, body.calls.as_slice()) {
                return Ok(Some(call_outside(graph, *site)?));
            }
            let mut seen = HashSet::from([caller]);
            let mut search = Vec::new();
            for &(callee, site) in &body.calls {
                search.push(ids[&callee]);
                while let Some(index) = search.pop() {
                    if !failed[index] || !seen.insert(index) {
                        continue;
                    }
                    if bodies[index].failure.is_some() {
                        return Ok(Some(call_outside(graph, site)?));
                    }
                    search.extend(bodies[index].calls.iter().map(|(callee, _)| ids[callee]));
                }
            }
            body.failure.as_ref().map(copy_outside).transpose()
        })
        .collect()
}

fn call_outside(
    graph: &SourceCheckedGraph,
    site: CheckedNode<'_>,
) -> Result<OutsideCoverage, PrepareFailure> {
    let key = graph
        .checked()
        .node_key(site)
        .ok_or_else(|| fault("plan-call-site-has-key"))?;
    Ok(OutsideCoverage {
        construct: UntranslatableConstruct::Operation(key.clone()),
        location: CoverageLocation::expression(site.location().clone()),
    })
}

fn remap_calls(
    function: &mut Function,
    indices: &[Option<FunctionId>],
) -> Result<(), PrepareFailure> {
    for block in &mut function.blocks {
        if let Terminator::Call { callee, .. } | Terminator::TailCall { callee, .. } =
            &mut block.end
        {
            *callee = indices[callee.0].ok_or_else(|| fault("plan-supported-callee"))?;
        }
    }
    Ok(())
}
