// SPDX-License-Identifier: AGPL-3.0-or-later
//! Supply reader-owned checked terms to the shared typed body lowerer.

use std::collections::{BTreeMap, HashMap, VecDeque};

use filament_checked::node::NodeKind;
use filament_exact::ValueType;
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::execution::PrepareSteps;
use fsl_eval::value::plan_nodes::PlanNode;
use fsl_foundation::identity_text::WireLimits;
use fsl_package_read::input_preparation::InputPreparation;
use fsl_package_read::reader_protocol_projection::{
    ReaderProtocolFunction, ReaderProtocolProjection,
};
use ix_trace_rs::implements;

use crate::body::lower_admitted_body;
use crate::{BodyFailure, CallGraph, CallTarget, FunctionId, Plan, Rep};

use super::{ContentDigest, Projection, ProjectionError, ReaderInput};

/// Lower a selected package-only function through the same typed-plan body
/// lowerer as source JIT. The reader retains all authority over terms, exact
/// types and locations. No checked source graph or Contract IR input is needed.
#[implements("FR-1059-AC-5", "FR-1059-AC-9")]
pub fn lower_reader_function(
    input: &ReaderInput<'_, '_>,
    preparation: &mut InputPreparation<'_>,
    limits: &WireLimits<'_>,
    meter: &mut PrepareSteps<'_>,
) -> Result<Projection, ProjectionError> {
    let bytes = input.package_bytes();
    let projection = input.read(preparation)?;
    let selected = projection
        .selected_function_index()
        .ok_or(ProjectionError::Binding)?;
    let reader = ReaderBodies::admit(&projection, selected, limits)?;
    let mut operations = Vec::new();
    let mut functions = Vec::new();
    let mut identities = Vec::new();
    for &(index, ref function) in &reader.functions {
        let body = reader.node(function.body);
        let params = function
            .parameters
            .iter()
            .map(|parameter| Rep::for_type(&parameter.value_type))
            .collect::<Vec<_>>();
        let result = Rep::for_type(function.result_type).ok_or_else(|| {
            unsupported(
                "function result representation",
                reader.locations.get(&function.body),
            )
        })?;
        let target = |callee| {
            let function = *reader.indices.get(&callee)?;
            Some(CallTarget {
                function: FunctionId(function),
                result: Rep::for_type(reader.functions[function].1.result_type)?,
                kind: reader.calls.kind(Some(index), callee),
            })
        };
        functions.push(
            lower_admitted_body(
                body,
                &params,
                result,
                &target,
                &mut operations,
                meter,
                false,
            )
            .map_err(|failure| match failure {
                BodyFailure::Outside(outside) => ProjectionError::Outside(Box::new(outside)),
                BodyFailure::Prepare(failure) => ProjectionError::Prepare(failure),
            })?,
        );
        identities.push(Some(function.node.clone()));
    }
    Projection::freeze(
        Plan {
            functions,
            identities,
            ops: operations,
        },
        &[(input.declaration, FunctionId(0))],
        ContentDigest::package(bytes),
        limits,
    )
}

struct ReaderBodies<'a> {
    projection: &'a ReaderProtocolProjection,
    functions: Vec<(usize, ReaderProtocolFunction<'a>)>,
    indices: HashMap<usize, usize>,
    locations: BTreeMap<usize, ExpressionLocation>,
    calls: CallGraph,
}

impl<'a> ReaderBodies<'a> {
    fn admit(
        projection: &'a ReaderProtocolProjection,
        selected: usize,
        limits: &WireLimits<'_>,
    ) -> Result<Self, ProjectionError> {
        let mut functions = Vec::new();
        let mut indices = HashMap::new();
        let mut locations = BTreeMap::new();
        let mut edges = HashMap::new();
        let mut pending = VecDeque::from([selected]);
        while let Some(id) = pending.pop_front() {
            if indices.contains_key(&id) {
                continue;
            }
            let function = projection.function(id).ok_or(ProjectionError::Binding)?;
            let root = function
                .body_location
                .or_else(|| projection.location(function.body))
                .ok_or(ProjectionError::Reference("admitted function body owner"))?;
            let calls = locate_body(projection, function.body, root, &mut locations, limits)?;
            pending.extend(calls.iter().copied());
            edges.insert(id, calls);
            indices.insert(id, functions.len());
            functions.push((id, function));
        }
        Ok(Self {
            projection,
            functions,
            indices,
            locations,
            calls: CallGraph::new(&edges),
        })
    }

    fn node(&self, index: usize) -> LocatedNode<'_> {
        LocatedNode {
            projection: self.projection,
            locations: &self.locations,
            index,
        }
    }
}

pub(super) fn locate_body(
    graph: &ReaderProtocolProjection,
    root: usize,
    root_location: &ExpressionLocation,
    locations: &mut BTreeMap<usize, ExpressionLocation>,
    limits: &WireLimits<'_>,
) -> Result<Vec<usize>, ProjectionError> {
    let mut pending = vec![(root, root_location.clone())];
    let mut calls = Vec::new();
    while let Some((index, derived)) = pending.pop() {
        limits.bounds.poll()?;
        let location = graph.location(index).cloned().unwrap_or(derived);
        if let Some(previous) = locations.get(&index) {
            if previous != &location {
                return Err(unsupported(
                    "ambiguous checked expression location",
                    Some(&location),
                ));
            }
            continue;
        }
        let arguments = graph.children(index).ok_or(ProjectionError::Binding)?;
        pending.extend(
            arguments
                .iter()
                .enumerate()
                .rev()
                .map(|(ordinal, child)| (*child, location.child(ordinal))),
        );
        if let Some(NodeKind::Call { function, .. }) = graph.kind(index) {
            calls.push(*function);
        }
        locations.insert(index, location);
    }
    Ok(calls)
}

#[derive(Clone, Copy)]
struct LocatedNode<'a> {
    projection: &'a ReaderProtocolProjection,
    locations: &'a BTreeMap<usize, ExpressionLocation>,
    index: usize,
}

impl<'a> PlanNode<'a> for LocatedNode<'a> {
    type Child = usize;

    fn kind(self) -> &'a NodeKind<usize> {
        self.projection
            .kind(self.index)
            .expect("the admitted traversal checked this node")
    }

    fn at(self, child: usize) -> Self {
        Self {
            index: child,
            ..self
        }
    }

    fn value_type(self) -> &'a ValueType {
        self.projection
            .value_type(self.index)
            .expect("the admitted traversal checked this node")
    }

    fn children(self) -> impl DoubleEndedIterator<Item = Self> + ExactSizeIterator {
        self.projection
            .children(self.index)
            .unwrap_or_default()
            .iter()
            .map(move |&index| self.at(index))
    }

    fn location(self) -> Option<&'a ExpressionLocation> {
        self.locations.get(&self.index)
    }

    fn same_node(self, other: Self) -> bool {
        self.index == other.index && std::ptr::eq(self.projection, other.projection)
    }
}

fn unsupported(construct: &'static str, location: Option<&ExpressionLocation>) -> ProjectionError {
    location.map_or(ProjectionError::Reference(construct), |location| {
        ProjectionError::Unsupported {
            construct,
            location: Box::new(location.clone()),
        }
    })
}
