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

mod scalar;

use crate::reader_protocol_projection::{integer_range_type, rational_range_type};

use filament_contract_model::{
    BoundedDomainForm, CheckedNodeId, CheckedNodeKind, CheckedPackageV2, CheckedSemanticNodeV2,
    CheckedTerm, HybridForm, LiteralKind, ScalarTypeForm, TemporalForm, ValueForm,
};
use filament_exact::{
    DecimalType, FloatType, Identifier, IeeeWidth, Integer, NodeKey, Rational, RoundingMode,
    ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_semantics::check::{
    hybrid_horizon, ArithmeticOp, CaptureIndex, CheckedFunctionRef, CheckedHybridClaim,
    CheckedHybridModel, CheckedMode, CheckedTransition, CompareOp, ContinuousVariable,
    HybridActivation, HybridCapture, HybridClock, HybridFairness, HybridFormula, HybridInterval,
    HybridModelIndex, HybridTerm, InitialEntry, LogicOp, ModeIndex, ResetConstraint,
    TemporalProfile, TransitionIndex, VariableClass, VariableIndex,
};

/// The hybrid models and claims of an admitted package.
#[derive(Clone, Debug, Eq, PartialEq)]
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadHybridModel {
    /// The `hybrid`/`hybrid_model` node.
    pub node: NodeKey,
    /// The model.
    pub model: CheckedHybridModel,
}

/// A claim read back, with its node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReadHybridClaim {
    /// The `temporal`/`temporal_clause` node.
    pub node: NodeKey,
    /// The claim.
    pub claim: CheckedHybridClaim,
}

/// Why a hybrid read-back stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HybridReadError {
    /// A node of an admitted package has a shape IR's reader admits and this
    /// read does not expect: a disagreement between the two readers.
    Fault(InternalFault),
    /// The reader's original admitted preparation stopped before type construction.
    Preparation,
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
}

impl HybridReadError {
    /// The I2 reader's original first refused visit, when its work bound was reached.
    /// The reader stops at its first visit beyond this bound.
    #[implements("FR-255-AC-19")]
    pub fn limit_exceeded(&self) -> Option<fsl_foundation::diagnostic::LimitExceeded> {
        match self {
            Self::Limit { limit, actual } => Some(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::I2WorkUnits,
                *limit,
                u128::from(*actual),
            )),
            Self::Fault(_) | Self::Preparation | Self::CaptureTypeNotCarried { .. } => None,
        }
    }
}

/// A broken invariant between IR's admission and this read.
const SHAPE: InternalFault = InternalFault::new("I2", "admitted-hybrid-shape");

/// A type node the shared type readers refuse: a shape this read does not
/// expect, or the fault they name.
fn type_refusal(error: crate::reader_protocol_projection::TypeError) -> HybridReadError {
    match error {
        crate::reader_protocol_projection::TypeError::Unsupported => HybridReadError::Fault(SHAPE),
        crate::reader_protocol_projection::TypeError::Preparation => HybridReadError::Preparation,
        crate::reader_protocol_projection::TypeError::Fault(fault) => HybridReadError::Fault(fault),
    }
}

fn shape<T>(found: Option<T>) -> Result<T, HybridReadError> {
    found.ok_or(HybridReadError::Fault(SHAPE))
}

/// Read every hybrid model and claim of `package`, visiting at most `limit`
/// term and formula nodes.
///
/// # Errors
///
/// [`HybridReadError`].
pub fn read_hybrids(package: &CheckedPackageV2, limit: u64) -> Result<HybridRead, HybridReadError> {
    let reader = Reader::new(package, limit)?;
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
        let Some(model_position) = facts.iter().position(|fact| fact.id == over.semantic_type)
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
            .map(|id| reader.key(id))
            .collect::<Result<_, _>>()?,
    })
}

impl Reader<'_> {
    fn key(&self, id: &CheckedNodeId) -> Result<NodeKey, HybridReadError> {
        self.graph
            .key(id)
            .map_err(|_| HybridReadError::Fault(SHAPE))
    }
}

/// What a claim needs of the model it is over.
struct ModelFacts {
    /// The model node's structural identity.
    id: CheckedNodeId,
    /// Each variable node's structural identity, in variable order.
    variables: Vec<CheckedNodeId>,
    /// Each mode node's structural identity, in mode order.
    modes: Vec<CheckedNodeId>,
}

/// What one construct's terms may read.
struct Scope<'s> {
    /// Each variable node's identity and position.
    variables: BTreeMap<&'s CheckedNodeId, usize>,
    /// The model's variable count; `0` outside a claim.
    count: usize,
    /// The declared type of each capture a term read, by capture position.
    captured: BTreeMap<usize, ValueType>,
}

struct Reader<'p> {
    package: &'p CheckedPackageV2,
    /// The package's graph, against which each id's index segments resolve.
    graph: fsl_semantics::check::wire_id::WireGraph,
    positions: BTreeMap<&'p CheckedNodeId, usize>,
    functions: Vec<&'p CheckedNodeId>,
    limit: u64,
    used: std::cell::Cell<u64>,
}

impl<'p> Reader<'p> {
    fn new(package: &'p CheckedPackageV2, limit: u64) -> Result<Self, HybridReadError> {
        let nodes = &package.resolved_graph().nodes;
        let kinds = package.node_kinds();
        let positions: BTreeMap<&CheckedNodeId, usize> = nodes
            .iter()
            .enumerate()
            .map(|(position, node)| (&node.node_id, position))
            .collect();
        Ok(Reader {
            package,
            graph: super::wire_graph(package).map_err(|_| HybridReadError::Fault(SHAPE))?,
            positions,
            functions: nodes
                .iter()
                .zip(kinds)
                .filter(|(_, kind)| matches!(kind, CheckedNodeKind::Function(_)))
                .map(|(node, _)| &node.node_id)
                .collect(),
            limit,
            used: std::cell::Cell::new(0),
        })
    }
}

/// The hybrid route's reading of the type node `id` of `package`, for tests
/// that hold it against the other route's.
#[cfg(test)]
pub(crate) fn value_type_of(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
) -> Result<ValueType, HybridReadError> {
    Reader::new(package, 100_000)?.value_type(id)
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

/// The canonical spelling of a rational: `0`, `-3`, `1/2`.
#[ix_trace_rs::string_edge]
fn rational(text: &str) -> Option<Rational> {
    let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
    Rational::new(
        numerator.parse::<Integer>().ok()?,
        denominator.parse::<Integer>().ok()?,
    )
    .ok()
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
fn fairness_kind(text: &str) -> Option<FairnessKind> {
    match text {
        "weak" => Some(FairnessKind::Weak),
        "strong" => Some(FairnessKind::Strong),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn fairness_granularity(text: &str) -> Option<FairnessGranularity> {
    match text {
        "whole" => Some(FairnessGranularity::Whole),
        "each" => Some(FairnessGranularity::Each),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn is_text(text: &str, expected: &str) -> bool {
    text == expected
}

/// The `Float32`/`Float64` type with a rounding mode that the
/// `bounded_domain/float_rounding` node `id` declares (FR-397), as the exact
/// type its parameters and results carry.
///
/// # Errors
///
/// A named FR-390 fault where the admitted node is not a float-rounding
/// domain, binds no catalogued `rounding` mode, or has a semantic type other
/// than `Float32` or `Float64`.
pub(crate) fn float_rounding_type(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
) -> Result<ValueType, InternalFault> {
    let fault = |invariant| InternalFault::new("FR-390", invariant);
    let node = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &node.node_id == id)
        .ok_or_else(|| fault("reader-float-rounding-node-is-admitted"))?;
    if !matches!(
        package.node_kind(id),
        Some(CheckedNodeKind::BoundedDomain(
            BoundedDomainForm::FloatRounding
        ))
    ) {
        return Err(fault(
            "reader-float-rounding-node-is-a-float-rounding-domain",
        ));
    }
    let rounding = package
        .term(id)
        .and_then(|body| bound(body, "rounding").ok())
        .and_then(|mode| text(mode).ok())
        .ok_or_else(|| fault("reader-float-rounding-binds-a-rounding-mode"))?;
    let rounding = RoundingMode::from_code(rounding)
        .ok_or_else(|| fault("reader-float-rounding-mode-is-catalogued"))?;
    let width = match package.node_kind(&node.semantic_type) {
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Float32)) => IeeeWidth::Binary32,
        Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Float64)) => IeeeWidth::Binary64,
        _ => return Err(fault("reader-float-rounding-type-is-a-float")),
    };
    Ok(ValueType::Float(FloatType::new(width, rounding)))
}

/// Original float-rounding type read with the admitted caller's preparation owner.
#[implements("FR-226-AC-13")]
pub(crate) fn float_rounding_type_using(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    caller: Option<&dyn crate::reader_protocol_projection::ReaderProvision>,
) -> Result<ValueType, crate::reader_protocol_projection::TypeError> {
    scalar::float_rounding_type(package, id, caller)
}

/// The exact Decimal type declared by an admitted `decimal_range` node.
///
/// # Errors
///
/// A named fault when an admitted range has a missing or invalid member.
pub(crate) fn decimal_range_type(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
) -> Result<ValueType, InternalFault> {
    let fault = |invariant| InternalFault::new("FR-390", invariant);
    if !matches!(
        package.node_kind(id),
        Some(CheckedNodeKind::BoundedDomain(
            BoundedDomainForm::DecimalRange
        ))
    ) {
        return Err(fault("reader-decimal-type-is-a-decimal-range"));
    }
    let body = package
        .term(id)
        .ok_or_else(|| fault("reader-decimal-range-node-is-admitted"))?;
    let member = |name| {
        bound(body, name)
            .and_then(text)
            .map_err(|_| fault("reader-decimal-range-has-typed-members"))
    };
    let integer = |name| {
        member(name)?
            .parse::<Integer>()
            .map_err(|_| fault("reader-decimal-range-coefficient-is-an-integer"))
    };
    let scale = |name| {
        member(name)?
            .parse::<u64>()
            .map_err(|_| fault("reader-decimal-range-scale-is-a-nonnegative-integer"))
    };
    let rounding = RoundingMode::from_code(member("rounding")?)
        .ok_or_else(|| fault("reader-decimal-range-rounding-is-catalogued"))?;
    DecimalType::new(
        integer("coefficient_min")?,
        integer("coefficient_max")?,
        scale("scale_min")?,
        scale("scale_max")?,
        rounding,
    )
    .map(ValueType::Decimal)
    .map_err(|_| fault("reader-decimal-range-bounds-are-valid"))
}

/// Original decimal-range type read with the admitted caller's preparation owner.
#[implements("FR-226-AC-13")]
pub(crate) fn decimal_range_type_using(
    package: &CheckedPackageV2,
    id: &CheckedNodeId,
    caller: Option<&dyn crate::reader_protocol_projection::ReaderProvision>,
) -> Result<ValueType, crate::reader_protocol_projection::TypeError> {
    scalar::decimal_range_type(package, id, caller)
}

// ---------------------------------------------------------- body navigation

/// The members of the aggregate `term`.
fn members(term: &CheckedTerm) -> Result<&[CheckedTerm], HybridReadError> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(HybridReadError::Fault(SHAPE)),
    }
}

/// The value bound to `name` in the aggregate `term`.
fn bound<'t>(term: &'t CheckedTerm, name: &str) -> Result<&'t CheckedTerm, HybridReadError> {
    shape(members(term)?.iter().find_map(|member| match member {
        CheckedTerm::Binding {
            name: bound, value, ..
        } if is_text(bound, name) => Some(&**value),
        _ => None,
    }))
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
            name: actual,
            value,
            ..
        } = member
        {
            before(1)?;
            if matches!(actual.kind(), filament_contract_model::CheckedBindingNameKind::Other(actual) if actual == name)
            {
                return Ok(Some(value));
            }
        }
    }
    Ok(None)
}

/// Whether the aggregate `term` binds `name`.
fn binds(term: &CheckedTerm, name: &str) -> bool {
    members(term).is_ok_and(|members| {
        members.iter().any(
            |member| matches!(member, CheckedTerm::Binding { name: bound, .. } if is_text(bound, name)),
        )
    })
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

/// The last segment of `node`'s declared name.
fn last_segment(node: &CheckedSemanticNodeV2) -> Result<Identifier, HybridReadError> {
    let name = shape(node.declaration.as_ref())?;
    let segment = shape(name.qualified_name.last())?;
    shape(Identifier::new(&**segment).ok())
}

/// The wire record of an application operation, through its public
/// `Serialize` form (the typed carrier keeps its raw record internal).
fn record(operation: &impl serde::Serialize) -> Result<serde_json::Value, HybridReadError> {
    serde_json::to_value(operation).map_err(|_| HybridReadError::Fault(SHAPE))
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

/// A timed interval's bound `value`, `{numerator, denominator}` as decimal
/// strings. A macro, so the JSON type of `value` is never named.
macro_rules! timed_bound {
    ($value:expr) => {{
        let value = $value;
        let part = |name: &str| -> Option<Integer> { value.get(name)?.as_str()?.parse().ok() };
        part("numerator")
            .zip(part("denominator"))
            .and_then(|(numerator, denominator)| Rational::new(numerator, denominator).ok())
    }};
}

impl Reader<'_> {
    #[implements("FR-255-AC-19")]
    fn charge(&self) -> Result<(), HybridReadError> {
        let used = self.used.get().saturating_add(1);
        self.used.set(used);
        if used > self.limit {
            return Err(HybridReadError::Limit {
                limit: self.limit,
                actual: used,
            });
        }
        Ok(())
    }

    fn node(&self, id: &CheckedNodeId) -> Result<&CheckedSemanticNodeV2, HybridReadError> {
        let position = shape(self.positions.get(id))?;
        shape(self.package.resolved_graph().nodes.get(*position))
    }

    fn kind(&self, id: &CheckedNodeId) -> Result<CheckedNodeKind, HybridReadError> {
        let position = shape(self.positions.get(id))?;
        shape(self.package.node_kinds().get(*position).copied())
    }

    fn body(&self, node: &CheckedSemanticNodeV2) -> Result<&CheckedTerm, HybridReadError> {
        shape(self.package.term(&node.node_id))
    }

    /// `(name, level)` of the `value`/`parameter` node `node`.
    fn parameter(&self, node: &CheckedSemanticNodeV2) -> Result<(String, usize), HybridReadError> {
        let body = self.body(node)?;
        Ok((
            text(bound(body, "name")?)?.to_owned(),
            number(bound(body, "level")?)?,
        ))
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

    fn model(
        &self,
        node: &CheckedSemanticNodeV2,
    ) -> Result<(CheckedHybridModel, ModelFacts), HybridReadError> {
        let body = self.body(node)?;
        let name = last_segment(node)?;

        let mut variables = Vec::new();
        let mut variable_ids = Vec::new();
        let mut scope = Scope {
            variables: BTreeMap::new(),
            count: 0,
            captured: BTreeMap::new(),
        };
        for (position, entry) in members(bound(body, "variables")?)?.iter().enumerate() {
            let parameter = self.node(target(bound(entry, "parameter")?)?)?;
            let class = shape(variable_class(text(bound(entry, "class")?)?))?;
            variables.push(ContinuousVariable {
                name: shape(Identifier::new(self.parameter(parameter)?.0).ok())?,
                class,
            });
            variable_ids.push(parameter.node_id.clone());
            scope.variables.insert(&parameter.node_id, position);
        }

        let mode_nodes: Vec<&CheckedSemanticNodeV2> = members(bound(body, "modes")?)?
            .iter()
            .map(|mode| self.node(target(mode)?))
            .collect::<Result<_, _>>()?;
        let mut modes = Vec::with_capacity(mode_nodes.len());
        for mode in &mode_nodes {
            modes.push(self.mode(mode, &mut scope)?);
        }

        let initial = if binds(body, "initial") {
            let mut entries = Vec::new();
            for item in members(bound(body, "initial")?)? {
                entries.push(InitialEntry {
                    mode: ModeIndex::new(number(bound(item, "mode")?)?),
                    condition: self.term(target(bound(item, "condition")?)?, &mut scope)?,
                });
            }
            entries
        } else {
            vec![InitialEntry {
                mode: ModeIndex::new(0),
                condition: HybridTerm::Boolean(true),
            }]
        };

        let facts = ModelFacts {
            id: node.node_id.clone(),
            variables: variable_ids,
            modes: mode_nodes.iter().map(|mode| mode.node_id.clone()).collect(),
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
        for rate in members(bound(body, "rates")?)? {
            rates.push(self.term(target(rate)?, scope)?);
        }
        let mut transitions = Vec::new();
        for transition in members(bound(body, "transitions")?)? {
            transitions.push(self.transition(self.node(target(transition)?)?, scope)?);
        }
        Ok(CheckedMode {
            name: last_segment(node)?,
            invariant: self.term(target(bound(body, "invariant")?)?, scope)?,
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
        for reset in members(bound(body, "resets")?)? {
            let relation = if binds(reset, "relation") {
                shape(relation(text(bound(reset, "relation")?)?))?
            } else {
                CompareOp::Eq
            };
            resets.push(ResetConstraint {
                variable: VariableIndex::new(number(bound(reset, "variable")?)?),
                relation,
                value: self.term(target(bound(reset, "value")?)?, scope)?,
            });
        }
        Ok(CheckedTransition {
            target: ModeIndex::new(number(bound(body, "target")?)?),
            guard: self.term(target(bound(body, "guard")?)?, scope)?,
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
        let mut steps = vec![Step::Visit(root)];
        let mut done: Vec<HybridTerm> = Vec::new();
        while let Some(step) = steps.pop() {
            match step {
                Step::Visit(id) => {
                    self.charge()?;
                    let node = self.node(id)?;
                    match self.kind(id)? {
                        CheckedNodeKind::Value(ValueForm::Parameter) => {
                            done.push(self.read(node, scope)?);
                        }
                        CheckedNodeKind::Value(ValueForm::Literal) => {
                            let CheckedTerm::Literal {
                                value_kind, value, ..
                            } = self.body(node)?
                            else {
                                return Err(HybridReadError::Fault(SHAPE));
                            };
                            done.push(match value_kind {
                                LiteralKind::Rational => {
                                    HybridTerm::Constant(shape(rational(shape(value.as_str())?))?)
                                }
                                LiteralKind::Boolean => {
                                    HybridTerm::Boolean(shape(value.as_bool())?)
                                }
                                _ => return Err(HybridReadError::Fault(SHAPE)),
                            });
                        }
                        CheckedNodeKind::Expression(_) => {
                            let (arguments, identity) = application(self.body(node)?)?;
                            let operation = shape(term_operation(shape(identity)?))?;
                            // A call's first argument is the callee.
                            let operands = match operation {
                                TermOperation::Call => shape(arguments.get(1..))?,
                                _ => arguments,
                            };
                            steps.push(Step::Build(node, operation));
                            for operand in operands.iter().rev() {
                                steps.push(Step::Visit(target(operand)?));
                            }
                        }
                        _ => return Err(HybridReadError::Fault(SHAPE)),
                    }
                }
                Step::Build(node, operation) => {
                    let (arguments, _) = application(self.body(node)?)?;
                    let mut pop = || shape(done.pop());
                    let built = match operation {
                        TermOperation::Negate => HybridTerm::Negate(Box::new(pop()?)),
                        TermOperation::Not => HybridTerm::Not(Box::new(pop()?)),
                        TermOperation::Arithmetic(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridTerm::Arithmetic(op, Box::new(left), Box::new(right))
                        }
                        TermOperation::Compare(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridTerm::Compare(op, Box::new(left), Box::new(right))
                        }
                        TermOperation::Logic(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridTerm::Logic(op, Box::new(left), Box::new(right))
                        }
                        TermOperation::If => {
                            let (otherwise, then, condition) = (pop()?, pop()?, pop()?);
                            HybridTerm::Conditional(
                                Box::new(condition),
                                Box::new(then),
                                Box::new(otherwise),
                            )
                        }
                        TermOperation::Call => {
                            let callee = target(shape(arguments.first())?)?;
                            let function =
                                shape(self.functions.iter().position(|id| **id == *callee))?;
                            let mut operands = Vec::with_capacity(arguments.len());
                            for _ in 1..arguments.len() {
                                operands.push(pop()?);
                            }
                            operands.reverse();
                            HybridTerm::Call(CheckedFunctionRef::new(function), operands)
                        }
                    };
                    done.push(built);
                }
            }
        }
        match <[HybridTerm; 1]>::try_from(done) {
            Ok([term]) => Ok(term),
            Err(_) => Err(HybridReadError::Fault(SHAPE)),
        }
    }

    /// The read the `value`/`parameter` node `node` is: a model variable, an
    /// activation read at level `n + i` or a capture read at level `2n + j`.
    fn read(
        &self,
        node: &CheckedSemanticNodeV2,
        scope: &mut Scope<'_>,
    ) -> Result<HybridTerm, HybridReadError> {
        if let Some(&position) = scope.variables.get(&node.node_id) {
            return Ok(HybridTerm::Variable(VariableIndex::new(position)));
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
        let ty = self.value_type(&node.semantic_type)?;
        scope.captured.entry(capture).or_insert(ty);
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
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::IntegerRange) => {
                integer_range_type(node).map_err(type_refusal)
            }
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::RationalRange) => {
                rational_range_type(node).map_err(type_refusal)
            }
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::DecimalRange) => {
                decimal_range_type(self.package, id).map_err(HybridReadError::Fault)
            }
            CheckedNodeKind::BoundedDomain(BoundedDomainForm::FloatRounding) => {
                let rounding = shape(RoundingMode::from_code(text(bound(
                    self.body(node)?,
                    "rounding",
                )?)?))?;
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
        let record = record(operation)?;
        let profile = shape(
            record
                .get("laws")
                .and_then(|laws| laws.get(0))
                .and_then(|law| law.get("definition"))
                .and_then(|definition| definition.get("identity"))
                .and_then(|identity| identity.as_str())
                .and_then(TemporalProfile::from_identity),
        )?;
        let clock = shape(clock(text(clock_argument)?))?;
        let mut scope = Scope {
            variables: facts
                .variables
                .iter()
                .enumerate()
                .map(|(position, id)| (id, position))
                .collect(),
            count: model.variables.len(),
            captured: BTreeMap::new(),
        };

        let activation = if is_text(text(bound(activation_argument, "kind")?)?, "each") {
            let trigger = self.node(target(bound(activation_argument, "trigger")?)?)?;
            let guard = if binds(activation_argument, "guard") {
                Some(self.term(target(bound(activation_argument, "guard")?)?, &mut scope)?)
            } else {
                None
            };
            HybridActivation::Each {
                parameter: shape(Identifier::new(self.parameter(trigger)?.0).ok())?,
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
            written.push((
                shape(Identifier::new(&**name).ok())?,
                self.term(target(value)?, &mut scope)?,
            ));
        }

        let formula = self.formula(target(formula_argument)?, &mut scope)?;

        let mut captures = Vec::with_capacity(written.len());
        for (position, (name, value)) in written.into_iter().enumerate() {
            let Some(ty) = scope.captured.get(&position).cloned() else {
                return Err(HybridReadError::CaptureTypeNotCarried {
                    claim: self.key(&node.node_id)?,
                    capture: name.as_str().to_owned(),
                });
            };
            captures.push(HybridCapture { name, ty, value });
        }

        let mut fairness = Vec::new();
        for member in members(fairness_argument)? {
            fairness.push(self.fairness(self.node(target(member)?)?, model, facts)?);
        }

        let horizon = shape(hybrid_horizon(&formula, clock, &activation).ok())?;
        Ok(CheckedHybridClaim {
            model: index,
            profile,
            over: shape(Identifier::new(self.parameter(over)?.0).ok())?,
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
        let record = record(operation)?;
        let member = shape(record.get("member"))?;
        let target = shape(member.get("target"))?;
        let field = |name: &str| shape(member.get(name).and_then(|value| value.as_str()));
        if target.get("kind").and_then(|value| value.as_str()) != Some("hybrid_transition") {
            return Err(HybridReadError::Fault(SHAPE));
        }
        let target_field = |name: &str| shape(target.get(name).and_then(|value| value.as_str()));
        let declaration: CheckedNodeId =
            serde_json::from_value(shape(target.get("declaration"))?.clone())
                .map_err(|_| HybridReadError::Fault(SHAPE))?;
        let name = target_field("name")?;
        let mode_named = |name: &str| {
            model
                .modes
                .iter()
                .position(|mode| is_text(mode.name.as_str(), name))
        };
        let (transitions, named_target): (Vec<(ModeIndex, TransitionIndex)>, Option<ModeIndex>) =
            if declaration == facts.id {
                // `fair S`: every transition of `S`.
                let mode = shape(mode_named(name))?;
                (
                    (0..model.modes[mode].transitions.len())
                        .map(|position| (ModeIndex::new(mode), TransitionIndex::new(position)))
                        .collect(),
                    None,
                )
            } else {
                // `fair S::T`: the transitions of `S` that go to `T`.
                let mode = shape(facts.modes.iter().position(|id| *id == declaration))?;
                let target = shape(mode_named(name))?;
                (
                    model.modes[mode]
                        .transitions
                        .iter()
                        .enumerate()
                        .filter(|(_, transition)| transition.target.get() == target)
                        .map(|(position, _)| (ModeIndex::new(mode), TransitionIndex::new(position)))
                        .collect(),
                    Some(ModeIndex::new(target)),
                )
            };
        Ok(HybridFairness {
            kind: shape(fairness_kind(field("fairness_kind")?))?,
            granularity: shape(fairness_granularity(field("granularity")?))?,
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
        let mut steps = vec![Step::Visit(root)];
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
                            done.push(HybridFormula::Holds(HybridTerm::Boolean(value)));
                        }
                        FormulaOperation::Holds => {
                            let operand = shape(arguments.first())?;
                            done.push(HybridFormula::Holds(self.term(target(operand)?, scope)?));
                        }
                        _ => {
                            steps.push(Step::Build(node, operation));
                            for operand in arguments.iter().rev() {
                                steps.push(Step::Visit(target(operand)?));
                            }
                        }
                    }
                }
                Step::Build(node, operation) => {
                    let interval = self.interval(node)?;
                    let mut pop = || shape(done.pop());
                    let built = match operation {
                        FormulaOperation::Not => HybridFormula::Not(Box::new(pop()?)),
                        FormulaOperation::Logic(op) => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Logic(op, Box::new(left), Box::new(right))
                        }
                        FormulaOperation::Always => {
                            HybridFormula::Always(interval, Box::new(pop()?))
                        }
                        FormulaOperation::Eventually => {
                            HybridFormula::Eventually(interval, Box::new(pop()?))
                        }
                        FormulaOperation::Historically => {
                            HybridFormula::Historically(interval, Box::new(pop()?))
                        }
                        FormulaOperation::Once => HybridFormula::Once(interval, Box::new(pop()?)),
                        FormulaOperation::Until => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Until(interval, Box::new(left), Box::new(right))
                        }
                        FormulaOperation::Release => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Release(interval, Box::new(left), Box::new(right))
                        }
                        FormulaOperation::Since => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Since(interval, Box::new(left), Box::new(right))
                        }
                        FormulaOperation::Triggered => {
                            let (right, left) = (pop()?, pop()?);
                            HybridFormula::Triggered(interval, Box::new(left), Box::new(right))
                        }
                        FormulaOperation::Constant(_) | FormulaOperation::Holds => {
                            return Err(HybridReadError::Fault(SHAPE));
                        }
                    };
                    done.push(built);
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
        let record = record(operation)?;
        let Some(interval) = record
            .get("member")
            .and_then(|member| member.get("interval"))
            .filter(|interval| !interval.is_null())
        else {
            return Ok(None);
        };
        let lower = shape(interval.get("lower"))?;
        let upper = shape(interval.get("upper"))?;
        if lower.is_string() {
            // The integer form: both ends closed, `upper` `null` for `[a, *]`.
            let whole = |text: &str| shape(rational(text));
            return Ok(Some(HybridInterval {
                lower: whole(shape(lower.as_str())?)?,
                lower_open: false,
                upper: match upper.as_str() {
                    Some(upper) => Some(whole(upper)?),
                    None => None,
                },
                upper_open: upper.is_null(),
                source: None,
            }));
        }
        let end = |name: &str| -> Result<bool, HybridReadError> {
            Ok(is_text(
                shape(interval.get(name).and_then(|end| end.as_str()))?,
                "open",
            ))
        };
        Ok(Some(HybridInterval {
            lower: shape(timed_bound!(lower))?,
            lower_open: end("lower_end")?,
            upper: if upper.is_null() {
                None
            } else {
                Some(shape(timed_bound!(upper))?)
            },
            upper_open: end("upper_end")?,
            source: None,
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
