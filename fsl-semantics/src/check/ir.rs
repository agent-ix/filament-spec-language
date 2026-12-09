// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only facts the checker retains beside the provider's checked
//! expression bodies: the pre-wire equality facts, and the static integer
//! range and conversion rules lowering shares (FR-400).

use filament_checked::model::dispatch::DispatchTable;
use filament_checked::node::{Arithmetic, CheckedLiteral, NodeId, NodeKind};
use filament_exact::{Integer, IntegerInterval, NodeKey, Value, ValueType};
use filament_semantic_value::declaration::EqualityOperand;
use filament_semantic_value::declaration::{EqualityOperator, EqualitySchedule};
use filament_semantic_value::enumeration::EnumMemberIndex;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::quantity::UnitTable;
use ix_trace_rs::implements;

/// The peer that supplied a bounded integer type to an equality operand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EqualityRangeContext {
    /// The bounded integer type supplied by the peer operand.
    pub(crate) expected: String,
    /// The peer operand's authored name.
    pub(crate) operand: String,
}

/// FSL's pre-wire equality facts, retained from typing through lowering.
/// This is deliberately not IR's checked-term-data wire representation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityProducerData {
    pub(crate) operator: EqualityOperator,
    pub(crate) schedule: EqualitySchedule,
    /// Operands as authored, including conversion source and target.
    pub(crate) authored_operands: [EqualityOperand; 2],
    /// Operands used for the stored equality schedule after explicit
    /// conversions have become their own typed nodes.
    pub(crate) compared_operands: [EqualityOperand; 2],
    /// Exact source and conversion-target type values retained per operand.
    pub(crate) operand_type_facts: Vec<EqualityOperandTypeFact>,
    /// The units resolved for this equality's source and comparison types.
    pub(crate) units: UnitTable,
    /// Exact operand type values paired to the UnitIds selected during typing.
    pub(crate) unit_type_facts: Vec<EqualityUnitTypeFact>,
    /// The compared enum's own filtered member index, or empty otherwise.
    pub(crate) enum_members: EnumMemberIndex,
}

/// Exact FSL identity witnesses retained for one typed equality occurrence.
/// The application key and occurrence come from lowering; quantity type keys
/// come from the checker's typed UnitIds, and nominal unit/dimension keys come
/// from the admitted UnitTable closure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityProducerIdentity {
    application: NodeKey,
    location: Location,
    unit_ids: Vec<filament_exact::UnitId>,
    text_plan_type_nodes: Vec<(usize, NodeKey)>,
    enum_member_facts: Vec<EqualityEnumMemberFact>,
    unit_facts: Vec<EqualityUnitIdentityFact>,
    operand_type_nodes: Vec<EqualityOperandTypeIdentity>,
}

/// Exact selected enum identities: source declaration, lowered declaration,
/// lowered member, case, ordinal, and ordering flag.
pub(crate) type EqualityEnumMemberFact = (NodeKey, NodeKey, NodeKey, Box<str>, usize, bool);

/// The role of a typed quantity operand within equality.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EqualityUnitOperandRole {
    /// The quantity type before an explicit conversion.
    Source,
    /// The quantity type selected as an explicit conversion target.
    ConversionTarget,
}

/// A direct checker-held pairing of an operand's UnitId and exact type value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityUnitTypeFact {
    /// Authored operand position in the equality.
    pub operand_position: usize,
    /// The operand's source or conversion-target role.
    pub role: EqualityUnitOperandRole,
    /// Exact quantity identity selected by typing.
    pub unit_id: filament_exact::UnitId,
    /// Exact checked type value from the typed operand.
    pub value_type: ValueType,
}

/// A typed source or conversion-target type fact for one equality operand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityOperandTypeFact {
    /// Authored operand position in the equality.
    pub operand_position: usize,
    /// The operand's source or conversion-target role.
    pub role: EqualityUnitOperandRole,
    /// Exact checked type value from typing.
    pub value_type: ValueType,
}

/// A structural node paired to one typed operand role by lowering.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityOperandTypeIdentity {
    /// Authored operand position in the equality.
    pub operand_position: usize,
    /// The operand's source or conversion-target role.
    pub role: EqualityUnitOperandRole,
    /// Exact structural key of the type node.
    pub node: NodeKey,
}

/// The producer's exact dimension-declaration role for one resolved unit.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EqualityDimensionRole {
    /// The dimension declared by a source unit.
    UnitDimension,
    /// A dimension declared by a unit on the conversion path.
    ConversionDimension,
    /// A normalized base dimension of a compound unit.
    CompoundBase,
    /// A base dimension reached from a declared dimension's ordered terms.
    BaseDimension,
}

/// One exact dimension declaration retained for a unit identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityDimensionIdentity {
    /// Unit whose checked quantity identity needs this dimension.
    pub unit_id: filament_exact::UnitId,
    /// Exact structural key of the declaration.
    pub node: NodeKey,
    /// The fact's role in this unit's identity closure.
    pub role: EqualityDimensionRole,
    /// Stable order within the retained unit closure.
    pub ordinal: usize,
}

/// One ordered direct term of a nominal dimension used by a unit identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityDimensionTermIdentity {
    /// Unit whose checked quantity identity needs this term.
    pub unit_id: filament_exact::UnitId,
    /// Exact structural key of the dimension declaration containing the term.
    pub declaration: NodeKey,
    /// Position in that declaration's ordered term list.
    pub ordinal: usize,
    /// Exact structural key of the base dimension.
    pub base: NodeKey,
    /// The authored exponent retained by semantic checking.
    pub exponent: Integer,
}

/// One ordered target edge on a declared unit's exact conversion path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityConversionEdgeIdentity {
    /// Unit whose conversion path contains this edge.
    pub unit_id: filament_exact::UnitId,
    /// Exact structural key of this edge's source unit.
    pub source: NodeKey,
    /// Position on the source unit's ordered conversion path.
    pub ordinal: usize,
    /// Exact structural key of the edge's target unit.
    pub target: NodeKey,
}

/// Per-unit identity closure retained by the equality checker.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityUnitIdentityFact {
    /// The exact checked UnitId this fact closure belongs to.
    pub unit_id: filament_exact::UnitId,
    /// Exact type node paired to this UnitId by the equality checker.
    pub structural_node: NodeKey,
    /// Original operand position for this unit/type pairing.
    pub operand_position: usize,
    /// Source or conversion-target role for the pairing.
    pub operand_role: EqualityUnitOperandRole,
    /// Dimension declarations selected for this unit.
    pub dimensions: Vec<EqualityDimensionIdentity>,
    /// Ordered direct terms of selected dimension declarations.
    pub dimension_terms: Vec<EqualityDimensionTermIdentity>,
    /// Ordered conversion path edges selected for this unit.
    pub conversion_edges: Vec<EqualityConversionEdgeIdentity>,
}

/// Type-related identity facts retained for an equality occurrence.
pub(crate) struct EqualityTypeIdentityFacts {
    text_plan_type_nodes: Vec<(usize, NodeKey)>,
    enum_member_facts: Vec<EqualityEnumMemberFact>,
    unit_facts: Vec<EqualityUnitIdentityFact>,
    operand_type_nodes: Vec<EqualityOperandTypeIdentity>,
}

impl EqualityTypeIdentityFacts {
    pub(crate) fn new(
        text_plan_type_nodes: Vec<(usize, NodeKey)>,
        enum_member_facts: Vec<EqualityEnumMemberFact>,
        unit_facts: Vec<EqualityUnitIdentityFact>,
        operand_type_nodes: Vec<EqualityOperandTypeIdentity>,
    ) -> Self {
        Self {
            text_plan_type_nodes,
            enum_member_facts,
            unit_facts,
            operand_type_nodes,
        }
    }
}

impl EqualityProducerIdentity {
    pub(crate) fn new(
        application: NodeKey,
        location: Location,
        unit_ids: Vec<filament_exact::UnitId>,
        type_identity_facts: EqualityTypeIdentityFacts,
    ) -> Self {
        let EqualityTypeIdentityFacts {
            text_plan_type_nodes,
            enum_member_facts,
            unit_facts,
            operand_type_nodes,
        } = type_identity_facts;
        Self {
            application,
            location,
            unit_ids,
            text_plan_type_nodes,
            enum_member_facts,
            unit_facts,
            operand_type_nodes,
        }
    }

    /// The exact checked application node selected by FSL lowering.
    pub fn application(&self) -> &NodeKey {
        &self.application
    }

    /// The authored occurrence paired with the application node.
    pub fn location(&self) -> &Location {
        &self.location
    }

    /// Follow the canonical occurrence name assigned to a checked expression.
    #[implements("FR-1048-AC-1", "FR-1048-AC-8")]
    pub(in crate::check) fn relocate(&mut self, relocate: impl Fn(&Location) -> Option<Location>) {
        if let Some(location) = relocate(&self.location) {
            self.location = location;
        }
    }

    /// Source and compound unit identities retained by the equality checker.
    pub fn unit_ids(&self) -> &[filament_exact::UnitId] {
        &self.unit_ids
    }

    /// Exact Text/Plan comparison type keys by authored operand position.
    pub fn text_plan_type_nodes(&self) -> &[(usize, NodeKey)] {
        &self.text_plan_type_nodes
    }

    /// Exact filtered enum declaration/member facts used by this equality.
    pub fn enum_member_facts(&self) -> &[EqualityEnumMemberFact] {
        &self.enum_member_facts
    }

    /// Per-UnitId dimension and ordered conversion identity facts.
    pub fn unit_facts(&self) -> &[EqualityUnitIdentityFact] {
        &self.unit_facts
    }

    /// Exact source and conversion-target operand type nodes.
    pub fn operand_type_nodes(&self) -> &[EqualityOperandTypeIdentity] {
        &self.operand_type_nodes
    }
}

impl EqualityProducerData {
    /// The operator selected during typing.
    pub fn operator(&self) -> EqualityOperator {
        self.operator
    }

    /// The schedule selected during typing.
    pub fn schedule(&self) -> EqualitySchedule {
        self.schedule
    }

    /// The operands as authored, including conversion source and target.
    pub fn authored_operands(&self) -> &[EqualityOperand; 2] {
        &self.authored_operands
    }

    /// The operands used by the stored equality after explicit conversions.
    pub fn compared_operands(&self) -> &[EqualityOperand; 2] {
        &self.compared_operands
    }

    /// Units resolved while checking this equality.
    pub fn units(&self) -> &UnitTable {
        &self.units
    }

    /// Exact quantity UnitId/type/operand-role joins retained during typing.
    pub fn unit_type_facts(&self) -> &[EqualityUnitTypeFact] {
        &self.unit_type_facts
    }

    /// Exact source and conversion-target type values for each operand.
    pub fn operand_type_facts(&self) -> &[EqualityOperandTypeFact] {
        &self.operand_type_facts
    }

    /// The filtered enum-member index used by this equality, empty unless its
    /// schedule is `Enum`.
    pub fn enum_members(&self) -> &EnumMemberIndex {
        &self.enum_members
    }
}

/// The linked dispatch decision retained for one checked call occurrence.
#[derive(Clone, Debug)]
pub struct DispatchProducerDecision {
    /// The exact checked operation selector used by this call.
    pub operation: super::DispatchOperation,
    /// The linked candidate sequence selected by that operation.
    pub table: DispatchTable,
    /// The selected operation owner's model node.
    pub declaring_node: NodeKey,
    /// The static receiver context's model node.
    pub context_node: NodeKey,
}

/// The inclusive range of an integer: its lower and upper bound.
pub(crate) type IntegerRange = (Integer, Integer);

/// The static range of the integer a node computes (FR-139; FSpec FR-376's
/// "declared bounds" of a `seq` bound or a `sum` summand): the interval of an
/// `Int[..]` node, the value of a literal, and the interval arithmetic of
/// `+`, `-`, `*` and negation over those. `None` when a node on the way has
/// no static range. `node` names the operands of `root`.
///
/// The walk keeps its pending nodes on a heap stack, so no depth of checked
/// expression is a limit (ADR-030 D-1).
pub(crate) fn static_integer_range<'n>(
    root: (&'n NodeKind<NodeId>, &'n ValueType),
    node: &dyn Fn(NodeId) -> Option<(&'n NodeKind<NodeId>, &'n ValueType)>,
) -> Option<IntegerRange> {
    enum Work<'n> {
        Enter((&'n NodeKind<NodeId>, &'n ValueType)),
        Exit(&'n NodeKind<NodeId>),
    }
    let mut work = vec![Work::Enter(root)];
    let mut ranges: Vec<(Integer, Integer)> = Vec::new();
    while let Some(step) = work.pop() {
        match step {
            Work::Enter((kind, value_type)) => {
                if let ValueType::Int(interval) = value_type {
                    ranges.push((interval.lower().clone(), interval.upper().clone()));
                    continue;
                }
                match kind {
                    NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                        ranges.push((value.clone(), value.clone()));
                    }
                    NodeKind::Arithmetic(_, left, right) => {
                        work.push(Work::Exit(kind));
                        work.push(Work::Enter(node(*right)?));
                        work.push(Work::Enter(node(*left)?));
                    }
                    NodeKind::Negate(operand) => {
                        work.push(Work::Exit(kind));
                        work.push(Work::Enter(node(*operand)?));
                    }
                    // Either branch: the range spans both.
                    NodeKind::If {
                        then, otherwise, ..
                    } => {
                        work.push(Work::Exit(kind));
                        work.push(Work::Enter(node(*otherwise)?));
                        work.push(Work::Enter(node(*then)?));
                    }
                    _ => return None,
                }
            }
            Work::Exit(NodeKind::Negate(_)) => {
                let (lower, upper) = ranges.pop()?;
                ranges.push((upper.neg(), lower.neg()));
            }
            Work::Exit(NodeKind::If { .. }) => {
                let (otherwise_lower, otherwise_upper) = ranges.pop()?;
                let (then_lower, then_upper) = ranges.pop()?;
                ranges.push((
                    then_lower.min(otherwise_lower),
                    then_upper.max(otherwise_upper),
                ));
            }
            Work::Exit(NodeKind::Arithmetic(operator, _, _)) => {
                let (right_lower, right_upper) = ranges.pop()?;
                let (left_lower, left_upper) = ranges.pop()?;
                ranges.push(match operator {
                    Arithmetic::Add => (left_lower.add(&right_lower), left_upper.add(&right_upper)),
                    Arithmetic::Subtract => {
                        (left_lower.sub(&right_upper), left_upper.sub(&right_lower))
                    }
                    Arithmetic::Multiply => {
                        let products = [
                            left_lower.mul(&right_lower),
                            left_lower.mul(&right_upper),
                            left_upper.mul(&right_lower),
                            left_upper.mul(&right_upper),
                        ];
                        let lowest = products.iter().min()?.clone();
                        let highest = products.iter().max()?.clone();
                        (lowest, highest)
                    }
                });
            }
            Work::Exit(_) => return None,
        }
    }
    let range = ranges.pop()?;
    ranges.is_empty().then_some(range)
}

/// Whether FR-093 lowers a [`NodeKind::Coerce`] of an `operand`-typed node
/// into `interval` to a `filament.op.numeric.narrow` node: an integer whose
/// type the target range contains is admitted with no node.
pub(crate) fn coerce_builds_narrow(operand: &ValueType, interval: &IntegerInterval) -> bool {
    !matches!(operand, ValueType::Int(source)
        if interval.contains(source.lower()) && interval.contains(source.upper()))
}

/// Whether a `Coerce` of `operand` to `interval` builds a narrowing node: the
/// operand's lowered type is not already contained in the interval.
pub(crate) fn coerce_narrows(
    scope: &super::check::Scope,
    operand: filament_checked::CheckedNode<'_>,
    interval: &IntegerInterval,
) -> bool {
    coerce_builds_narrow(&scope.facts.lowered_value_type(operand), interval)
}

/// Whether a checked [`NodeKind::Coerce`] around `operand` lowers to a
/// `filament.op.numeric.narrow` application. Integer division and reads of
/// its binders lower at Integer, so their bounded coercions remain explicit

/// The type a [`NodeKind::ConvertScalar`] of an `operand`-typed node
/// converts to, when FR-093 lowers it to a node: a conversion to the
/// operand's own type builds none.
pub(crate) fn scalar_conversion_target<'t>(
    target: &'t EqualityOperand,
    operand: &'t ValueType,
) -> Option<&'t ValueType> {
    let target = target.target().unwrap_or(operand);
    (target != operand).then_some(target)
}
