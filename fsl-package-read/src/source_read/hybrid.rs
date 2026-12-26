// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-447-AC-13, AC-16 (FSpec FR-481): the I2 read-back of the hybrid models
//! and claims of an admitted `filament.checked-package/v2`.
//!
//! IR's reader has already refused every FR-481 defect, so this reads the
//! admitted nodes alone, with no source: the `hybrid` nodes give a
//! [`CheckedHybridModel`] and each `temporal_clause` node whose `over`
//! parameter is typed by a model node gives a [`CheckedHybridClaim`], with
//! the horizon derived from the formula nodes by the one rule S3 uses
//! ([`hybrid_horizon`]). The read is the inverse of S4's emission, so a
//! model or claim read back equals the checked one, with these exceptions
//! that the package, not this read, decides:
//!
//! - a model's position in [`HybridRead::models`] is its position in the
//!   graph, and a claim's `model` indexes that list; the package keeps no
//!   declaration order;
//! - a function a term calls is a [`CheckedFunctionRef`] indexing the
//!   package's `function` nodes in graph order ([`HybridRead::functions`]);
//! - a capture's declared type is carried only by the node of a read of the
//!   capture, so a capture no term reads has no type in the package.

use ix_trace_rs::implements;

use std::collections::BTreeMap;

use crate::reader_protocol_projection::preparation::native_type::{
    exact_with, NativeTypePreparation, NativeTypeProvision,
};
use crate::reader_protocol_projection::{
    hybrid_range_type_native, integer_range_type, rational_range_type,
};
use crate::wire_id::WireGraph;

use filament_contract_model::{
    BoundedDomainForm, CheckedFairnessGranularity, CheckedFairnessKind, CheckedFairnessTarget,
    CheckedIntervalEnd, CheckedLiteralValue, CheckedNodeId, CheckedNodeKind,
    CheckedOperationInterval, CheckedOperationMember, CheckedPackageV2, CheckedSemanticNodeV2,
    CheckedSourceRegion, CheckedTerm, HybridForm, ScalarTypeForm, TemporalForm, ValueForm,
};
use filament_exact::{
    DecimalType, FloatType, Identifier, IeeeWidth, Integer, NodeKey, Rational, RoundingMode,
    ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::{
    hybrid_horizon, ArithmeticOp, CaptureIndex, CheckedFunctionRef, CheckedHybridClaim,
    CheckedHybridModel, CheckedMode, CheckedTransition, CompareOp, ContinuousVariable,
    HybridActivation, HybridCapture, HybridClock, HybridFairness, HybridFormula, HybridInterval,
    HybridModelIndex, HybridTerm, InitialEntry, LogicOp, ModeIndex, ResetConstraint,
    TransitionIndex, VariableClass, VariableIndex,
};

/// The hybrid models and claims of an admitted package.
#[derive(Debug, Eq, PartialEq)]
pub struct HybridRead {
    /// Every `hybrid_model` node, in graph order.
    pub models: Vec<ReadHybridModel>,
    /// Every hybrid claim, in graph order; each `model` indexes
    /// [`Self::models`].
    pub claims: Vec<ReadHybridClaim>,
    /// Every `function` node, in graph order: the [`CheckedFunctionRef`] of a
    /// call indexes it.
    pub functions: Vec<NodeKey>,
}

/// A model read back, with its node.
#[derive(Debug, Eq, PartialEq)]
pub struct ReadHybridModel {
    /// The `hybrid`/`hybrid_model` node.
    pub node: NodeKey,
    /// The model.
    pub model: CheckedHybridModel,
}

/// A claim read back, with its node.
#[derive(Debug, Eq, PartialEq)]
pub struct ReadHybridClaim {
    /// The `temporal`/`temporal_clause` node.
    pub node: NodeKey,
    /// The claim.
    pub claim: CheckedHybridClaim,
}

mod selected;
pub use selected::{
    HybridExpressionLocation, HybridExpressionOccurrence, PackageHybridReader, SelectedHybrid,
    SelectedHybridReadError,
};

/// Why a hybrid read-back stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridReadError {
    /// A node of an admitted package has a shape IR's reader admits and this
    /// read does not expect: a disagreement between the two readers.
    Fault(InternalFault),
    /// A capture no term of its claim reads has no declared type in the
    /// package.
    CaptureTypeNotCarried {
        /// The claim's clause node.
        claim: NodeKey,
        /// The capture's name.
        capture: String,
    },
    /// The read visited more term and formula nodes than its bound.
    Limit {
        /// The bound.
        limit: u64,
        /// The original refused visit count.
        actual: u64,
    },
    /// A selected read's preparation owner recorded the original failure.
    #[doc(hidden)]
    Preparation,
    /// The caller's bounds, cancellation or storage owner stopped the read.
    /// The stop is no judgement of the package.
    Stopped(filament_exact::Stop),
    /// A selected package term calls a function.
    Callable {
        /// The admitted expression node of the call.
        node: NodeKey,
    },
    /// The selected model's exact construct has the wrong count of rows for a term.
    OccurrenceCount(Box<HybridOccurrenceCount>),
}

/// A malformed checked package's hybrid expression occurrence count.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error(
    "hybrid-occurrence-count for {node} at {region:?}: expected {expected}, observed {observed}", node = fsl_foundation::identity_text::node_for_message(&.node))]
pub struct HybridOccurrenceCount {
    /// Original term node.
    pub node: NodeKey,
    /// The independently identified authored construct.
    pub region: CheckedSourceRegion,
    /// Number of term visits in the construct's slot walk.
    pub expected: usize,
    /// Number of expression rows at that exact construct region.
    pub observed: usize,
}

impl HybridReadError {
    /// The setting-backed limit payload for this error, when one exists.
    /// Selected-item node limits have no setting mapping.
    #[implements("FR-255-AC-19")]
    pub fn limit_exceeded(&self) -> Option<fsl_foundation::diagnostic::LimitExceeded> {
        match self {
            Self::Limit { .. }
            | Self::Fault(_)
            | Self::CaptureTypeNotCarried { .. }
            | Self::Callable { .. }
            | Self::OccurrenceCount(_) => None,
            Self::Preparation | Self::Stopped(_) => None,
        }
    }
}

/// A broken invariant between IR's admission and this read.
const SHAPE: InternalFault = InternalFault::new("I2", "admitted-hybrid-shape");

/// A type node the shared type readers refuse: a shape this read does not
/// expect, or the fault they name.
fn type_refusal(error: crate::reader_protocol_projection::TypeError) -> HybridReadError {
    match error {
        crate::reader_protocol_projection::TypeError::Preparation => {
            unreachable!("ordinary hybrid conversion has no preparation owner")
        }
        crate::reader_protocol_projection::TypeError::Unsupported => HybridReadError::Fault(SHAPE),
        crate::reader_protocol_projection::TypeError::Fault(fault) => HybridReadError::Fault(fault),
        crate::reader_protocol_projection::TypeError::Stopped(stop) => {
            HybridReadError::Stopped(stop)
        }
    }
}

fn shape<T>(found: Option<T>) -> Result<T, HybridReadError> {
    found.ok_or(HybridReadError::Fault(SHAPE))
}

/// A structural-key failure: a stop is carried, any other is a broken
/// admission invariant.
fn wire_refusal(error: fsl_package_base::wire_id::WireIdError) -> HybridReadError {
    match error {
        fsl_package_base::wire_id::WireIdError::Stopped(stop) => HybridReadError::Stopped(stop),
        _ => HybridReadError::Fault(SHAPE),
    }
}

/// Read every hybrid model and claim of `package`, building values under the
/// caller's bounds and storage owner.
///
/// # Errors
///
/// [`HybridReadError`]; [`HybridReadError::Stopped`] carries a stop of
/// `bounds` or `storage`.
pub fn read_hybrids(
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<HybridRead, HybridReadError> {
    bounds.poll().map_err(HybridReadError::Stopped)?;
    let graph = super::wire_graph(package, bounds, storage).map_err(wire_refusal)?;
    let reader = Reader::new(package, None, &graph, bounds, storage);
    let nodes = &package.resolved_graph().nodes;
    let kinds = package.node_kinds();
    let mut models = Vec::new();
    let mut facts = Vec::new();
    for (node, kind) in nodes.iter().zip(kinds) {
        if *kind == CheckedNodeKind::Hybrid(HybridForm::Model) {
            let (model, fact) = reader.model(node)?;
            models.push(ReadHybridModel {
                node: reader.key(&node.node_id)?,
                model,
            });
            facts.push(fact);
        }
    }
    let mut claims = Vec::new();
    for (node, kind) in nodes.iter().zip(kinds) {
        if *kind != CheckedNodeKind::Temporal(TemporalForm::TemporalClause) {
            continue;
        }
        let over = reader.over(node)?;
        let Some(model_position) = facts.iter().position(|fact| *fact.id == over.semantic_type)
        else {
            continue;
        };
        let fact = &facts[model_position];
        let model = &models[model_position].model;
        claims.push(ReadHybridClaim {
            node: reader.key(&node.node_id)?,
            claim: reader.claim(
                node,
                over,
                model,
                fact,
                HybridModelIndex::new(model_position),
            )?,
        });
    }
    Ok(HybridRead {
        models,
        claims,
        functions: reader
            .functions
            .iter()
            .flatten()
            .map(|id| reader.key(id))
            .collect::<Result<_, _>>()?,
    })
}

/// Read the hybrid claims already selected by an admitted transport item and
/// their owning models. Claims follow request order, including repeats of a
/// shared clause node. Call indices still refer to the admitted functions in
/// graph order, as in the general source reader. Values are built under
/// `bounds` and `storage`.
///
/// # Errors
///
/// [`HybridReadError`]; [`HybridReadError::Stopped`] carries a stop of
/// `bounds` or `storage`.
#[implements("FR-447-AC-13", "FR-447-AC-20")]
pub fn read_hybrid_items(
    package: &CheckedPackageV2,
    wire: &WireGraph,
    selected: &[&CheckedNodeId],
    limit: u64,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<HybridRead, HybridReadError> {
    bounds.poll().map_err(HybridReadError::Stopped)?;
    let reader = Reader::new(package, Some(limit), wire, bounds, storage);
    let mut models: Vec<ReadHybridModel> = Vec::new();
    let mut facts: Vec<ModelFacts<'_>> = Vec::new();
    let mut claims = Vec::with_capacity(selected.len());
    for &node in selected {
        if reader.kind(node)? != CheckedNodeKind::Temporal(TemporalForm::TemporalClause) {
            return Err(HybridReadError::Fault(SHAPE));
        }
        let node = reader.node(node)?;
        let over = reader.over(node)?;
        if reader.kind(&over.semantic_type)? != CheckedNodeKind::Hybrid(HybridForm::Model) {
            return Err(HybridReadError::Fault(SHAPE));
        }
        let index = match facts.iter().position(|fact| *fact.id == over.semantic_type) {
            Some(position) => position,
            None => {
                let model_node = reader.node(&over.semantic_type)?;
                let (model, fact) = reader.model(model_node)?;
                let position = models.len();
                models.push(ReadHybridModel {
                    node: reader.key(&model_node.node_id)?,
                    model,
                });
                facts.push(fact);
                position
            }
        };
        claims.push(ReadHybridClaim {
            node: reader.key(&node.node_id)?,
            claim: reader.claim(
                node,
                over,
                &models[index].model,
                &facts[index],
                HybridModelIndex::new(index),
            )?,
        });
    }
    Ok(HybridRead {
        models,
        claims,
        functions: reader
            .functions
            .iter()
            .flatten()
            .map(|id| reader.key(id))
            .collect::<Result<_, _>>()?,
    })
}

impl Reader<'_, '_> {
    fn native_result<T>(
        &self,
        result: Result<T, crate::reader_protocol_projection::TypeError>,
    ) -> Result<T, HybridReadError> {
        result.map_err(|error| match error {
            crate::reader_protocol_projection::TypeError::Preparation => {
                HybridReadError::Preparation
            }
            other => type_refusal(other),
        })
    }

    fn work(&self, units: usize) -> Result<(), HybridReadError> {
        if let Route::Native(native) = self.route {
            self.native_result(native.work(units))?;
        }
        Ok(())
    }

    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), HybridReadError> {
        if let Route::Native(native) = self.route {
            self.native_result(native.room(values))?;
        }
        values.push(value);
        Ok(())
    }

    fn boxed<T>(&self, value: T) -> Result<Box<T>, HybridReadError> {
        if let Route::Native(native) = self.route {
            let bytes = std::mem::size_of::<T>();
            self.native_result(native.storage(1, bytes))?;
            self.native_result(native.permit(bytes))?;
        }
        Ok(Box::new(value))
    }

    fn equal_ids(
        &self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<bool, HybridReadError> {
        match self.route {
            Route::Native(native) => self
                .native_result(native.compare_ids(left, right))
                .map(|order| order.is_eq()),
            Route::Plain(..) => Ok(left == right),
        }
    }

    /// `construct`'s value under this read's bounds and storage owner.
    fn exact<T>(
        &self,
        construct: impl FnOnce(
            &filament_exact::Bounds,
            &filament_exact::StorageBudget,
        ) -> Result<T, filament_exact::Stop>,
    ) -> Result<T, HybridReadError> {
        match self.route {
            Route::Native(native) => self.native_result(exact_with(native, construct)),
            Route::Plain(bounds, storage) => {
                construct(bounds, storage).map_err(HybridReadError::Stopped)
            }
        }
    }

    fn name(&self, name: &str) -> Result<Identifier, HybridReadError> {
        self.work(name.len())?;
        if let Route::Native(native) = self.route {
            self.native_result(native.storage(1 + name.len(), name.len()))?;
            self.native_result(native.permit(name.len()))?;
        }
        shape(self.exact(|bounds, storage| crate::exact::identifier(name, bounds, storage))?)
    }

    fn bound<'t>(
        &self,
        term: &'t CheckedTerm,
        name: &str,
    ) -> Result<&'t CheckedTerm, HybridReadError> {
        shape(bound_using(term, name, &mut |units| self.work(units))?)
    }

    fn binds(&self, term: &CheckedTerm, name: &str) -> Result<bool, HybridReadError> {
        Ok(bound_using(term, name, &mut |units| self.work(units))?.is_some())
    }

    fn read_number(&self, term: &CheckedTerm) -> Result<usize, HybridReadError> {
        let spelling = text(term)?;
        self.work(spelling.len())?;
        number(term)
    }

    fn rational_parts(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Rational, HybridReadError> {
        if let Route::Native(native) = self.route {
            return shape(
                self.native_result(native.apply(|input| input.rational(numerator, denominator)))?,
            );
        }
        shape(self.exact(|bounds, storage| {
            crate::exact::ratio(numerator, denominator, bounds, storage)
        })?)
    }

    fn key(&self, id: &CheckedNodeId) -> Result<NodeKey, HybridReadError> {
        match self.route {
            Route::Native(native) => self.native_result(native.key(self.graph, id)),
            Route::Plain(bounds, storage) => {
                self.graph.key(id, bounds, storage).map_err(wire_refusal)
            }
        }
    }
}

/// What a claim needs of the model it is over.
struct ModelFacts<'p> {
    /// The model node's structural identity.
    id: &'p CheckedNodeId,
    /// Each variable node's structural identity, in variable order.
    variables: Vec<&'p CheckedNodeId>,
    /// Each mode node's structural identity, in mode order.
    modes: Vec<&'p CheckedNodeId>,
}

/// What one construct's terms may read.
struct Scope<'s> {
    /// Each variable node's identity and position.
    variables: &'s [&'s CheckedNodeId],
    /// The model's variable count; `0` outside a claim.
    count: usize,
    /// The declared type of each capture a term read, by capture position.
    captured: BTreeMap<usize, ValueType>,
}

struct Reader<'p, 'i> {
    package: &'p CheckedPackageV2,
    /// The package's graph, against which each id's index segments resolve.
    graph: &'p WireGraph,
    positions: BTreeMap<&'p CheckedNodeId, usize>,
    functions: Option<Vec<&'p CheckedNodeId>>,
    route: Route<'p, 'i>,
    /// Optional domain visit limit for a selected hybrid-item read. The
    /// package-wide I2 projection uses kernel bounds and does not meter visits.
    limit: Option<u64>,
    used: std::cell::Cell<u64>,
}

/// Whose bounds and storage owner a read builds its values under.
#[derive(Clone, Copy)]
enum Route<'p, 'i> {
    /// A selected read's native preparation, which also funds its work.
    Native(&'p NativeTypePreparation<'i>),
    /// The caller's bounds and storage owner; an item-scoped read may also
    /// enforce its domain node limit.
    Plain(
        &'p filament_exact::Bounds,
        &'p filament_exact::StorageBudget,
    ),
}

impl<'p, 'i> Reader<'p, 'i> {
    /// A selected read's native preparation; `None` on the plain route.
    fn prepared(&self) -> Option<&'p NativeTypePreparation<'i>> {
        match self.route {
            Route::Native(native) => Some(native),
            Route::Plain(..) => None,
        }
    }

    fn new(
        package: &'p CheckedPackageV2,
        limit: Option<u64>,
        graph: &'p WireGraph,
        bounds: &'p filament_exact::Bounds,
        storage: &'p filament_exact::StorageBudget,
    ) -> Self {
        let nodes = &package.resolved_graph().nodes;
        let kinds = package.node_kinds();
        let positions: BTreeMap<&CheckedNodeId, usize> = nodes
            .iter()
            .enumerate()
            .map(|(position, node)| (&node.node_id, position))
            .collect();
        Reader {
            package,
            graph,
            positions,
            functions: Some(
                nodes
                    .iter()
                    .zip(kinds)
                    .filter(|(_, kind)| matches!(kind, CheckedNodeKind::Function(_)))
                    .map(|(node, _)| &node.node_id)
                    .collect(),
            ),
            route: Route::Plain(bounds, storage),
            limit,
            used: std::cell::Cell::new(0),
        }
    }
}

/// The hybrid route's reading of the type node `id` of `package`, for tests
/// that hold it against the other route's.
#[cfg(feature = "test-support")]
pub fn value_type_of(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ValueType, HybridReadError> {
    bounds.poll().map_err(HybridReadError::Stopped)?;
    let graph = super::wire_graph(package, bounds, storage).map_err(wire_refusal)?;
    Reader::new(package, None, &graph, bounds, storage).value_type(id)
}

/// A term operation by its identity.
enum TermOperation {
    Negate,
    Not,
    Arithmetic(ArithmeticOp),
    Compare(CompareOp),
    Logic(LogicOp),
    If,
    Call,
}

#[ix_trace_rs::string_edge]
fn term_operation(identity: &str) -> Option<TermOperation> {
    Some(match identity {
        "filament.op.rational.negate" => TermOperation::Negate,
        "filament.op.boolean.not" => TermOperation::Not,
        "filament.op.rational.add" => TermOperation::Arithmetic(ArithmeticOp::Add),
        "filament.op.rational.sub" => TermOperation::Arithmetic(ArithmeticOp::Sub),
        "filament.op.rational.mul" => TermOperation::Arithmetic(ArithmeticOp::Mul),
        "filament.op.rational.div" => TermOperation::Arithmetic(ArithmeticOp::Div),
        "filament.op.rational.eq" => TermOperation::Compare(CompareOp::Eq),
        "filament.op.rational.ne" => TermOperation::Compare(CompareOp::Ne),
        "filament.op.rational.lt" => TermOperation::Compare(CompareOp::Lt),
        "filament.op.rational.le" => TermOperation::Compare(CompareOp::Le),
        "filament.op.rational.ge" => TermOperation::Compare(CompareOp::Ge),
        "filament.op.rational.gt" => TermOperation::Compare(CompareOp::Gt),
        "filament.op.boolean.and" => TermOperation::Logic(LogicOp::And),
        "filament.op.boolean.or" => TermOperation::Logic(LogicOp::Or),
        "filament.op.boolean.implies" => TermOperation::Logic(LogicOp::Implies),
        "filament.op.control.if" => TermOperation::If,
        "filament.op.function.call" => TermOperation::Call,
        _ => return None,
    })
}

/// A formula operation by its identity.
enum FormulaOperation {
    Constant(bool),
    Holds,
    Not,
    Logic(LogicOp),
    Always,
    Eventually,
    Historically,
    Once,
    Until,
    Release,
    Since,
    Triggered,
}

#[ix_trace_rs::string_edge]
fn formula_operation(identity: &str) -> Option<FormulaOperation> {
    Some(match identity {
        "filament.op.temporal.true" => FormulaOperation::Constant(true),
        "filament.op.temporal.false" => FormulaOperation::Constant(false),
        "filament.op.temporal.holds" => FormulaOperation::Holds,
        "filament.op.temporal.not" => FormulaOperation::Not,
        "filament.op.temporal.and" => FormulaOperation::Logic(LogicOp::And),
        "filament.op.temporal.or" => FormulaOperation::Logic(LogicOp::Or),
        "filament.op.temporal.implies" => FormulaOperation::Logic(LogicOp::Implies),
        "filament.op.temporal.always" => FormulaOperation::Always,
        "filament.op.temporal.eventually" => FormulaOperation::Eventually,
        "filament.op.temporal.historically" => FormulaOperation::Historically,
        "filament.op.temporal.once" => FormulaOperation::Once,
        "filament.op.temporal.until" => FormulaOperation::Until,
        "filament.op.temporal.release" => FormulaOperation::Release,
        "filament.op.temporal.since" => FormulaOperation::Since,
        "filament.op.temporal.triggered" => FormulaOperation::Triggered,
        _ => return None,
    })
}

#[ix_trace_rs::string_edge]
fn clock(text: &str) -> Option<HybridClock> {
    match text {
        "model-time" => Some(HybridClock::ModelTime),
        "model-steps" => Some(HybridClock::ModelSteps),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn variable_class(text: &str) -> Option<VariableClass> {
    match text {
        "clock" => Some(VariableClass::Clock),
        "hybrid" => Some(VariableClass::Hybrid),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn relation(text: &str) -> Option<CompareOp> {
    match text {
        "ne" => Some(CompareOp::Ne),
        "lt" => Some(CompareOp::Lt),
        "le" => Some(CompareOp::Le),
        "ge" => Some(CompareOp::Ge),
        "gt" => Some(CompareOp::Gt),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn is_text(text: &str, expected: &str) -> bool {
    text == expected
}

#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
pub(crate) fn float_rounding_type_with_native(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    caller: Option<&dyn crate::reader_protocol_projection::ReaderProvision>,
    native: Option<
        &dyn crate::reader_protocol_projection::preparation::native_type::NativeTypeProvision,
    >,
) -> Result<ValueType, crate::reader_protocol_projection::TypeError> {
    scalar::float_rounding_type(package, id, caller, native)
}

#[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-77")]
pub(crate) fn decimal_range_type_with_native(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    caller: Option<&dyn crate::reader_protocol_projection::ReaderProvision>,
    native: Option<
        &dyn crate::reader_protocol_projection::preparation::native_type::NativeTypeProvision,
    >,
    exact: Option<(&filament_exact::Bounds, &filament_exact::StorageBudget)>,
) -> Result<ValueType, crate::reader_protocol_projection::TypeError> {
    scalar::decimal_range_type(package, id, caller, native, exact)
}

mod scalar;

// ---------------------------------------------------------- body navigation

/// The members of the aggregate `term`.
fn members(term: &CheckedTerm) -> Result<&[CheckedTerm], HybridReadError> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(HybridReadError::Fault(SHAPE)),
    }
}

#[implements("FR-226-AC-13")]
fn bound_using<'t, E>(
    term: &'t CheckedTerm,
    name: &str,
    before: &mut impl FnMut(usize) -> Result<(), E>,
) -> Result<Option<&'t CheckedTerm>, E> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return Ok(None);
    };
    for member in members {
        before(1)?;
        if let CheckedTerm::Binding {
            name: bound, value, ..
        } = member
        {
            before(bound.as_ref().len())?;
            before(name.len())?;
            if is_text(bound, name) {
                return Ok(Some(value));
            }
        }
    }
    Ok(None)
}

/// The node a `reference` term names.
fn target(term: &CheckedTerm) -> Result<&CheckedNodeId, HybridReadError> {
    match term {
        CheckedTerm::Reference { target } => Ok(target),
        _ => Err(HybridReadError::Fault(SHAPE)),
    }
}

/// The text of a literal term.
fn text(term: &CheckedTerm) -> Result<&str, HybridReadError> {
    match term {
        CheckedTerm::Literal { value, .. } => shape(value.as_str()),
        _ => Err(HybridReadError::Fault(SHAPE)),
    }
}

/// The non-negative integer of a literal term.
fn number(term: &CheckedTerm) -> Result<usize, HybridReadError> {
    shape(text(term)?.parse().ok())
}

/// The application at `node`'s body root.
fn application(term: &CheckedTerm) -> Result<(&[CheckedTerm], Option<&str>), HybridReadError> {
    match term {
        CheckedTerm::Application {
            operation,
            arguments,
            ..
        } => Ok((arguments, operation.identity())),
        _ => Err(HybridReadError::Fault(SHAPE)),
    }
}

impl Reader<'_, '_> {
    #[implements("FR-255-AC-19")]
    fn charge(&self) -> Result<(), HybridReadError> {
        if let Route::Native(_) = self.route {
            return self.work(1);
        }
        if let Route::Plain(bounds, _) = self.route {
            bounds.poll().map_err(HybridReadError::Stopped)?;
        }
        if let Some(limit) = self.limit {
            let used = self.used.get().saturating_add(1);
            self.used.set(used);
            if used > limit {
                return Err(HybridReadError::Limit {
                    limit,
                    actual: used,
                });
            }
        }
        Ok(())
    }

    fn node(&self, id: &CheckedNodeId) -> Result<&CheckedSemanticNodeV2, HybridReadError> {
        if let Route::Native(native) = self.route {
            return shape(self.native_result(native.node(self.package, id))?);
        }
        let position = shape(self.positions.get(id))?;
        shape(self.package.resolved_graph().nodes.get(*position))
    }

    fn kind(&self, id: &CheckedNodeId) -> Result<CheckedNodeKind, HybridReadError> {
        if let Route::Native(native) = self.route {
            return shape(self.native_result(native.kind(self.package, id))?);
        }
        let position = shape(self.positions.get(id))?;
        shape(self.package.node_kinds().get(*position).copied())
    }

    fn body<'n>(
        &self,
        node: &'n CheckedSemanticNodeV2,
    ) -> Result<&'n CheckedTerm, HybridReadError> {
        self.work(1)?;
        Ok(&node.body)
    }

    /// `(name, level)` of the `value`/`parameter` node `node`.
    fn parameter<'n>(
        &self,
        node: &'n CheckedSemanticNodeV2,
    ) -> Result<(&'n str, usize), HybridReadError> {
        let body = self.body(node)?;
        Ok((
            text(self.bound(body, "name")?)?,
            self.read_number(self.bound(body, "level")?)?,
        ))
    }

    fn last_segment(&self, node: &CheckedSemanticNodeV2) -> Result<Identifier, HybridReadError> {
        let name = shape(node.declaration.as_ref())?;
        self.name(shape(name.qualified_name.last())?)
    }

    /// The `over` parameter node of the clause `clause`.
    fn over(
        &self,
        clause: &CheckedSemanticNodeV2,
    ) -> Result<&CheckedSemanticNodeV2, HybridReadError> {
        let (arguments, _) = application(self.body(clause)?)?;
        self.node(target(shape(arguments.first())?)?)
    }

    // ------------------------------------------------------------- models

    fn model<'r>(
        &'r self,
        node: &'r CheckedSemanticNodeV2,
    ) -> Result<(CheckedHybridModel, ModelFacts<'r>), HybridReadError> {
        let body = self.body(node)?;
        let name = self.last_segment(node)?;

        let mut variables = Vec::new();
        let mut variable_ids = Vec::new();
        for entry in members(self.bound(body, "variables")?)? {
            self.work(1)?;
            let parameter = self.node(target(self.bound(entry, "parameter")?)?)?;
            let class = text(self.bound(entry, "class")?)?;
            self.work(class.len())?;
            self.push(
                &mut variables,
                ContinuousVariable {
                    name: self.name(self.parameter(parameter)?.0)?,
                    class: shape(variable_class(class))?,
                },
            )?;
            self.push(&mut variable_ids, &parameter.node_id)?;
        }

        let mut scope = Scope {
            variables: &variable_ids,
            count: 0,
            captured: BTreeMap::new(),
        };
        let mut mode_ids = Vec::new();
        let mut modes = Vec::new();
        for mode in members(self.bound(body, "modes")?)? {
            self.work(1)?;
            let mode = self.node(target(mode)?)?;
            self.push(&mut modes, self.mode(mode, &mut scope)?)?;
            self.push(&mut mode_ids, &mode.node_id)?;
        }

        let mut initial = Vec::new();
        if self.binds(body, "initial")? {
            for item in members(self.bound(body, "initial")?)? {
                self.work(1)?;
                self.push(
                    &mut initial,
                    InitialEntry {
                        mode: ModeIndex::new(self.read_number(self.bound(item, "mode")?)?),
                        condition: self
                            .term(target(self.bound(item, "condition")?)?, &mut scope)?,
                    },
                )?;
            }
        } else {
            self.push(
                &mut initial,
                InitialEntry {
                    mode: ModeIndex::new(0),
                    condition: HybridTerm::Boolean(true),
                },
            )?;
        }

        let facts = ModelFacts {
            id: &node.node_id,
            variables: variable_ids,
            modes: mode_ids,
        };
        Ok((
            CheckedHybridModel {
                name,
                variables,
                initial,
                modes,
            },
            facts,
        ))
    }

    fn mode(
        &self,
        node: &CheckedSemanticNodeV2,
        scope: &mut Scope<'_>,
    ) -> Result<CheckedMode, HybridReadError> {
        let body = self.body(node)?;
        let mut rates = Vec::new();
        for rate in members(self.bound(body, "rates")?)? {
            self.push(&mut rates, self.term(target(rate)?, scope)?)?;
        }
        let mut transitions = Vec::new();
        for transition in members(self.bound(body, "transitions")?)? {
            self.work(1)?;
            self.push(
                &mut transitions,
                self.transition(self.node(target(transition)?)?, scope)?,
            )?;
        }
        Ok(CheckedMode {
            name: self.last_segment(node)?,
            invariant: self.term(target(self.bound(body, "invariant")?)?, scope)?,
            rates,
            transitions,
        })
    }

    fn transition(
        &self,
        node: &CheckedSemanticNodeV2,
        scope: &mut Scope<'_>,
    ) -> Result<CheckedTransition, HybridReadError> {
        let body = self.body(node)?;
        let mut resets = Vec::new();
        for reset in members(self.bound(body, "resets")?)? {
            let relation = if self.binds(reset, "relation")? {
                shape(relation(text(self.bound(reset, "relation")?)?))?
            } else {
                CompareOp::Eq
            };
            self.push(
                &mut resets,
                ResetConstraint {
                    variable: VariableIndex::new(self.read_number(self.bound(reset, "variable")?)?),
                    relation,
                    value: self.term(target(self.bound(reset, "value")?)?, scope)?,
                },
            )?;
        }
        Ok(CheckedTransition {
            target: ModeIndex::new(self.read_number(self.bound(body, "target")?)?),
            guard: self.term(target(self.bound(body, "guard")?)?, scope)?,
            resets,
        })
    }

    // -------------------------------------------------------------- terms

    /// The term the node `root` is, over `scope`.
    fn term(
        &self,
        root: &CheckedNodeId,
        scope: &mut Scope<'_>,
    ) -> Result<HybridTerm, HybridReadError> {
        enum Step<'p> {
            Visit(&'p CheckedNodeId),
            Build(&'p CheckedSemanticNodeV2, TermOperation),
        }
        let mut steps = Vec::new();
        self.push(&mut steps, Step::Visit(root))?;
        let mut done: Vec<HybridTerm> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(id) => {
                    self.charge()?;
                    let node = self.node(id)?;
                    match self.kind(id)? {
                        CheckedNodeKind::Value(ValueForm::Parameter) => {
                            self.push(&mut done, self.read(node, scope)?)?;
                        }
                        CheckedNodeKind::Value(ValueForm::Literal) => {
                            self.push(&mut done, self.literal(self.body(node)?)?)?;
                        }
                        CheckedNodeKind::Expression(_) => {
                            let (arguments, identity) = application(self.body(node)?)?;
                            let identity = shape(identity)?;
                            self.work(identity.len())?;
                            let operation = shape(term_operation(identity))?;
                            // A call's first argument is the callee.
                            let operands = match operation {
                                TermOperation::Call if self.functions.is_none() => {
                                    return Err(HybridReadError::Callable {
                                        node: self.key(id)?,
                                    });
                                }
                                TermOperation::Call => shape(arguments.get(1..))?,
                                _ => arguments,
                            };
                            self.push(&mut steps, Step::Build(node, operation))?;
                            for operand in operands.iter().rev() {
                                self.push(&mut steps, Step::Visit(target(operand)?))?;
                            }
                        }
                        _ => return Err(HybridReadError::Fault(SHAPE)),
                    }
                }
                Step::Build(node, operation) => {
                    let (arguments, _) = application(self.body(node)?)?;
                    let mut pop = || shape(done.pop());
                    let built = match operation {
                        TermOperation::Negate => HybridTerm::Negate(self.boxed(pop()?)?),
                        TermOperation::Not => HybridTerm::Not(self.boxed(pop()?)?),
                        TermOperation::Arithmetic(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridTerm::Arithmetic(op, self.boxed(left)?, self.boxed(right)?)
                        }
                        TermOperation::Compare(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridTerm::Compare(op, self.boxed(left)?, self.boxed(right)?)
                        }
                        TermOperation::Logic(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridTerm::Logic(op, self.boxed(left)?, self.boxed(right)?)
                        }
                        TermOperation::If => {
                            let (otherwise, then, condition) = (pop()?, pop()?, pop()?);
                            HybridTerm::Conditional(
                                self.boxed(condition)?,
                                self.boxed(then)?,
                                self.boxed(otherwise)?,
                            )
                        }
                        TermOperation::Call => {
                            let callee = target(shape(arguments.first())?)?;
                            let functions = shape(self.functions.as_ref())?;
                            let function = shape(functions.iter().position(|id| **id == *callee))?;
                            let mut operands = Vec::with_capacity(arguments.len());
                            for _ in 1..arguments.len() {
                                operands.push(pop()?);
                            }
                            operands.reverse();
                            HybridTerm::Call(CheckedFunctionRef::new(function), operands)
                        }
                    };
                    self.push(&mut done, built)?;
                }
            }
        }
        match <[HybridTerm; 1]>::try_from(done) {
            Ok([term]) => Ok(term),
            Err(_) => Err(HybridReadError::Fault(SHAPE)),
        }
    }

    fn literal(&self, body: &CheckedTerm) -> Result<HybridTerm, HybridReadError> {
        let read = match self.route {
            Route::Native(native) => self.native_result(native.literal_read(body))?,
            Route::Plain(bounds, storage) => body
                .literal_read(bounds, storage)
                .map_err(HybridReadError::Stopped)?,
        };
        match shape(read)?.value {
            CheckedLiteralValue::Rational {
                numerator,
                denominator,
            } => Ok(HybridTerm::Constant(
                self.rational_parts(&numerator, &denominator)?,
            )),
            CheckedLiteralValue::Boolean(value) => Ok(HybridTerm::Boolean(value)),
            _ => Err(HybridReadError::Fault(SHAPE)),
        }
    }

    /// The read the `value`/`parameter` node `node` is: a model variable, an
    /// activation read at level `n + i` or a capture read at level `2n + j`.
    fn read(
        &self,
        node: &CheckedSemanticNodeV2,
        scope: &mut Scope<'_>,
    ) -> Result<HybridTerm, HybridReadError> {
        for (position, id) in scope.variables.iter().enumerate() {
            self.work(1)?;
            if self.equal_ids(id, &node.node_id)? {
                return Ok(HybridTerm::Variable(VariableIndex::new(position)));
            }
        }
        let (_, level) = self.parameter(node)?;
        let count = scope.count;
        if count == 0 || level < count {
            return Err(HybridReadError::Fault(SHAPE));
        }
        if level < 2 * count {
            return Ok(HybridTerm::ActivationVariable(VariableIndex::new(
                level - count,
            )));
        }
        let capture = level - 2 * count;
        self.work(1)?;
        if let std::collections::btree_map::Entry::Vacant(entry) = scope.captured.entry(capture) {
            let ty = self.value_type(&node.semantic_type)?;
            if let Route::Native(native) = self.route {
                self.native_result(native.storage(1, std::mem::size_of::<(usize, ValueType)>()))?;
                self.native_result(native.permit(std::mem::size_of::<(usize, ValueType)>()))?;
            }
            entry.insert(ty);
        }
        Ok(HybridTerm::Capture(CaptureIndex::new(capture)))
    }

    // -------------------------------------------------------------- types

    /// The `ValueType` the type node `id` is.
    fn value_type(&self, id: &CheckedNodeId) -> Result<ValueType, HybridReadError> {
        let node = self.node(id)?;
        let kind = self.kind(id)?;
        match kind {
            CheckedNodeKind::ScalarType(ScalarTypeForm::Boolean) => Ok(ValueType::Boolean),
            CheckedNodeKind::ScalarType(ScalarTypeForm::Integer) => Ok(ValueType::Integer),
            // The bounds are the reader's own: one reading of a range node.
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::IntegerRange) => match self.route {
                Route::Native(native) => {
                    self.native_result(hybrid_range_type_native(node, false, native))
                }
                Route::Plain(bounds, storage) => {
                    integer_range_type(node, bounds, storage).map_err(type_refusal)
                }
            },
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::RationalRange) => match self.route {
                Route::Native(native) => {
                    self.native_result(hybrid_range_type_native(node, true, native))
                }
                Route::Plain(bounds, storage) => {
                    rational_range_type(node, bounds, storage).map_err(type_refusal)
                }
            },
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::DecimalRange) => {
                let (native, exact) = match self.route {
                    Route::Native(native) => (Some(native as &dyn NativeTypeProvision), None),
                    Route::Plain(bounds, storage) => (None, Some((bounds, storage))),
                };
                self.native_result(decimal_range_type_with_native(
                    self.package,
                    id,
                    None,
                    native,
                    exact,
                ))
            }
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::FloatRounding) => {
                if let Route::Native(native) = self.route {
                    return self.native_result(float_rounding_type_with_native(
                        self.package,
                        id,
                        None,
                        Some(native),
                    ));
                }
                let rounding = shape(RoundingMode::from_code(text(
                    self.bound(self.body(node)?, "rounding")?,
                )?))?;
                let width = match self.kind(&node.semantic_type)? {
                    CheckedNodeKind::ScalarType(ScalarTypeForm::Float32) => IeeeWidth::Binary32,
                    CheckedNodeKind::ScalarType(ScalarTypeForm::Float64) => IeeeWidth::Binary64,
                    _ => return Err(HybridReadError::Fault(SHAPE)),
                };
                Ok(ValueType::Float(FloatType::new(width, rounding)))
            }
            _ => Err(HybridReadError::Fault(SHAPE)),
        }
    }

    // ------------------------------------------------------------- claims

    fn claim(
        &self,
        node: &CheckedSemanticNodeV2,
        over: &CheckedSemanticNodeV2,
        model: &CheckedHybridModel,
        facts: &ModelFacts,
        index: HybridModelIndex,
    ) -> Result<CheckedHybridClaim, HybridReadError> {
        let body = self.body(node)?;
        let (arguments, _) = application(body)?;
        let [_, clock_argument, activation_argument, captures_argument, fairness_argument, formula_argument] =
            arguments
        else {
            return Err(HybridReadError::Fault(SHAPE));
        };
        let CheckedTerm::Application { operation, .. } = body else {
            return Err(HybridReadError::Fault(SHAPE));
        };
        self.work(1)?;
        let operation = operation
            .read()
            .map_err(|_| HybridReadError::Fault(SHAPE))?;
        let law = &shape(operation.laws.first())?.definition.identity;
        self.work(law.len())?;
        let profile = shape(fsl_semantics::check::temporal_profile_from_identity(law))?;
        let clock_name = text(clock_argument)?;
        self.work(clock_name.len())?;
        let clock = shape(clock(clock_name))?;
        let mut scope = Scope {
            variables: &facts.variables,
            count: model.variables.len(),
            captured: BTreeMap::new(),
        };

        let activation_kind = text(self.bound(activation_argument, "kind")?)?;
        self.work(activation_kind.len())?;
        let activation = if is_text(activation_kind, "each") {
            let trigger = self.node(target(self.bound(activation_argument, "trigger")?)?)?;
            let guard = if self.binds(activation_argument, "guard")? {
                Some(self.term(
                    target(self.bound(activation_argument, "guard")?)?,
                    &mut scope,
                )?)
            } else {
                None
            };
            HybridActivation::Each {
                parameter: self.name(self.parameter(trigger)?.0)?,
                guard,
            }
        } else {
            HybridActivation::Origin
        };

        let mut written = Vec::new();
        for capture in members(captures_argument)? {
            let CheckedTerm::Binding { name, value, .. } = capture else {
                return Err(HybridReadError::Fault(SHAPE));
            };
            self.push(
                &mut written,
                (self.name(name)?, self.term(target(value)?, &mut scope)?),
            )?;
        }

        let formula = self.formula(target(formula_argument)?, &mut scope)?;

        let mut captures = Vec::new();
        for (position, (name, value)) in written.into_iter().enumerate() {
            self.work(1)?;
            let Some(ty) = scope.captured.remove(&position) else {
                return Err(HybridReadError::CaptureTypeNotCarried {
                    claim: self.key(&node.node_id)?,
                    capture: match self.route {
                        Route::Native(native) => self.native_result(native.text(name.as_str()))?,
                        Route::Plain(..) => name.as_str().to_owned(),
                    },
                });
            };
            self.push(&mut captures, HybridCapture { name, ty, value })?;
        }

        let mut fairness = Vec::new();
        for member in members(fairness_argument)? {
            self.push(
                &mut fairness,
                self.fairness(self.node(target(member)?)?, model, facts)?,
            )?;
        }

        let horizon = self.exact(|bounds, storage| {
            hybrid_horizon(&formula, clock, &activation, bounds, storage)
        })?;
        let horizon = shape(horizon.ok())?;
        Ok(CheckedHybridClaim {
            model: index,
            profile,
            over: self.name(self.parameter(over)?.0)?,
            clock,
            activation,
            captures,
            fairness,
            formula,
            horizon,
        })
    }

    /// The fairness constraint the `temporal`/`fairness` node `node` is: the
    /// transitions of one mode, or those of one mode that go to one target.
    fn fairness(
        &self,
        node: &CheckedSemanticNodeV2,
        model: &CheckedHybridModel,
        facts: &ModelFacts,
    ) -> Result<HybridFairness, HybridReadError> {
        let CheckedTerm::Application { operation, .. } = self.body(node)? else {
            return Err(HybridReadError::Fault(SHAPE));
        };
        self.work(1)?;
        let operation = operation
            .read()
            .map_err(|_| HybridReadError::Fault(SHAPE))?;
        let Some(CheckedOperationMember::Fairness {
            fairness_kind,
            granularity,
            target: CheckedFairnessTarget::HybridTransition { declaration, name },
        }) = operation.member
        else {
            return Err(HybridReadError::Fault(SHAPE));
        };
        let mut named = None;
        for (position, mode) in model.modes.iter().enumerate() {
            self.work(1 + name.len().max(mode.name.as_str().len()))?;
            if is_text(mode.name.as_str(), name) {
                named = Some(ModeIndex::new(position));
                break;
            }
        }
        let named = shape(named)?;
        let (mode, named_target) = if self.equal_ids(declaration, facts.id)? {
            (named, None)
        } else {
            let mut found = None;
            for (position, id) in facts.modes.iter().enumerate() {
                self.work(1)?;
                if self.equal_ids(id, declaration)? {
                    found = Some(ModeIndex::new(position));
                    break;
                }
            }
            (shape(found)?, Some(named))
        };
        let mut transitions = Vec::new();
        for (position, transition) in model.modes[mode.get()].transitions.iter().enumerate() {
            self.work(1)?;
            if named_target.is_none_or(|target| target == transition.target) {
                self.push(&mut transitions, (mode, TransitionIndex::new(position)))?;
            }
        }
        Ok(HybridFairness {
            kind: match fairness_kind {
                CheckedFairnessKind::Weak => FairnessKind::Weak,
                CheckedFairnessKind::Strong => FairnessKind::Strong,
            },
            granularity: match granularity {
                CheckedFairnessGranularity::Whole => FairnessGranularity::Whole,
                CheckedFairnessGranularity::Each => FairnessGranularity::Each,
            },
            named_target,
            transitions,
        })
    }

    /// The formula the `temporal`/`formula` node `root` is.
    fn formula(
        &self,
        root: &CheckedNodeId,
        scope: &mut Scope<'_>,
    ) -> Result<HybridFormula, HybridReadError> {
        enum Step<'p> {
            Visit(&'p CheckedNodeId),
            Build(&'p CheckedSemanticNodeV2, FormulaOperation),
        }
        let mut steps = Vec::new();
        self.push(&mut steps, Step::Visit(root))?;
        let mut done: Vec<HybridFormula> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(id) => {
                    self.charge()?;
                    let node = self.node(id)?;
                    let (arguments, identity) = application(self.body(node)?)?;
                    let operation = shape(formula_operation(shape(identity)?))?;
                    match operation {
                        FormulaOperation::Constant(value) => {
                            self.push(&mut done, HybridFormula::Holds(HybridTerm::Boolean(value)))?;
                        }
                        FormulaOperation::Holds => {
                            let operand = shape(arguments.first())?;
                            self.push(
                                &mut done,
                                HybridFormula::Holds(self.term(target(operand)?, scope)?),
                            )?;
                        }
                        _ => {
                            self.push(&mut steps, Step::Build(node, operation))?;
                            for operand in arguments.iter().rev() {
                                self.push(&mut steps, Step::Visit(target(operand)?))?;
                            }
                        }
                    }
                }
                Step::Build(node, operation) => {
                    let interval = self.interval(node)?;
                    let mut pop = || shape(done.pop());
                    let built = match operation {
                        FormulaOperation::Not => HybridFormula::Not(self.boxed(pop()?)?),
                        FormulaOperation::Logic(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Logic(op, self.boxed(left)?, self.boxed(right)?)
                        }
                        FormulaOperation::Always => {
                            HybridFormula::Always(interval, self.boxed(pop()?)?)
                        }
                        FormulaOperation::Eventually => {
                            HybridFormula::Eventually(interval, self.boxed(pop()?)?)
                        }
                        FormulaOperation::Historically => {
                            HybridFormula::Historically(interval, self.boxed(pop()?)?)
                        }
                        FormulaOperation::Once => {
                            HybridFormula::Once(interval, self.boxed(pop()?)?)
                        }
                        FormulaOperation::Until => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Until(interval, self.boxed(left)?, self.boxed(right)?)
                        }
                        FormulaOperation::Release => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Release(interval, self.boxed(left)?, self.boxed(right)?)
                        }
                        FormulaOperation::Since => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Since(interval, self.boxed(left)?, self.boxed(right)?)
                        }
                        FormulaOperation::Triggered => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Triggered(
                                interval,
                                self.boxed(left)?,
                                self.boxed(right)?,
                            )
                        }
                        FormulaOperation::Constant(_) | FormulaOperation::Holds => {
                            return Err(HybridReadError::Fault(SHAPE));
                        }
                    };
                    self.push(&mut done, built)?;
                }
            }
        }
        match <[HybridFormula; 1]>::try_from(done) {
            Ok([formula]) => Ok(formula),
            Err(_) => Err(HybridReadError::Fault(SHAPE)),
        }
    }

    /// The interval of the formula node `node`'s operator, in the integer or
    /// the timed form (FSpec FR-370); `None` for an operator with none.
    fn interval(
        &self,
        node: &CheckedSemanticNodeV2,
    ) -> Result<Option<HybridInterval>, HybridReadError> {
        let CheckedTerm::Application { operation, .. } = self.body(node)? else {
            return Err(HybridReadError::Fault(SHAPE));
        };
        self.work(1)?;
        let operation = operation
            .read()
            .map_err(|_| HybridReadError::Fault(SHAPE))?;
        let Some(CheckedOperationMember::TemporalInterval {
            interval: Some(interval),
        }) = operation.member
        else {
            return Ok(None);
        };
        Ok(Some(match interval {
            CheckedOperationInterval::Integer { lower, upper } => {
                let denominator = Integer::one();
                let whole = |integer: &Integer| self.rational_parts(integer, &denominator);
                HybridInterval {
                    lower: whole(lower)?,
                    lower_open: false,
                    upper: upper.as_ref().map(|upper| whole(upper)).transpose()?,
                    upper_open: upper.is_none(),
                    source: None,
                }
            }
            CheckedOperationInterval::Timed {
                lower,
                upper,
                lower_end,
                upper_end,
            } => HybridInterval {
                lower: self.rational_parts(&lower.numerator, &lower.denominator)?,
                lower_open: *lower_end == CheckedIntervalEnd::Open,
                upper: upper
                    .as_ref()
                    .map(|upper| self.rational_parts(&upper.numerator, &upper.denominator))
                    .transpose()?,
                upper_open: *upper_end == CheckedIntervalEnd::Open,
                source: None,
            },
        }))
    }
}

#[cfg(test)]
mod type_form_tests {
    use super::{type_refusal, HybridReadError, SHAPE};
    use crate::reader_protocol_projection::TypeError;

    /// The shared type readers' refusal set, as the hybrid route reports it:
    /// a shape the readers do not read is the hybrid shape fault, and a fault
    /// they name stays that fault.
    #[test]
    fn the_shared_type_readers_refuse_as_the_hybrid_shape_fault() {
        assert_eq!(
            type_refusal(TypeError::Unsupported),
            HybridReadError::Fault(SHAPE)
        );
        let named = || filament_semantic_value::catalog::InternalFault::new("I2", "named");
        assert_eq!(
            type_refusal(TypeError::Fault(named())),
            HybridReadError::Fault(named())
        );
    }
}
