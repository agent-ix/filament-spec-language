// SPDX-License-Identifier: AGPL-3.0-or-later
//! The stored rows of a refinement read from an admitted package (ADR-039
//! rank 0), and the reasons no execution definition is published. The reader
//! that builds them and the row interfaces they implement stay in the parent
//! module.

use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::CheckedStepClass;
use filament_contract_model::{CheckedNodeId, RefinementKey};
use filament_exact::{NodeKey, Value, ValueType};
use fsl_package_read::input_preparation::InputPreparationFailure;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use fsl_package_read::refinement_view::RefinementRowRefusal;
use fsl_package_read::BareWorld;
use fsl_semantics::check::AbstractSide;

/// Why no package refinement execution definition could be published.
#[derive(Debug, thiserror::Error)]
pub enum PackageRefinementRefusal {
    /// The admitted row cannot be executed by the existing package expression machine.
    #[error(transparent)]
    Row(RefinementRowRefusal),
    /// The original package preparation denial or cancellation.
    #[error(transparent)]
    Preparation(Box<InputPreparationFailure>),
    /// The admitted declaration requires a named unsupported execution fact.
    #[error("package refinement requires its {0} form")]
    Unsupported(&'static str),
}

impl From<RefinementRowRefusal> for PackageRefinementRefusal {
    fn from(original: RefinementRowRefusal) -> Self {
        match original {
            RefinementRowRefusal::Preparation(failure) => Self::Preparation(failure),
            other => Self::Row(other),
        }
    }
}

impl From<InputPreparationFailure> for PackageRefinementRefusal {
    fn from(original: InputPreparationFailure) -> Self {
        Self::Preparation(Box::new(original))
    }
}

impl PackageRefinementRefusal {
    /// The exact unsupported fact, when the failure is a subset boundary.
    pub fn pending_fact(&self) -> Option<&'static str> {
        match self {
            Self::Unsupported(fact) => Some(fact),
            Self::Row(RefinementRowRefusal::View(refusal)) => Some(refusal.fact),
            Self::Row(RefinementRowRefusal::Projection(_)) => None,
            Self::Row(
                RefinementRowRefusal::Preparation(_) | RefinementRowRefusal::Diagnostic(_),
            )
            | Self::Preparation(_) => None,
        }
    }
}

/// An admitted row expression and its package-owned evaluation projection.
pub struct Expression<'a> {
    /// The admitted package world that owns the row expression.
    pub world: &'a BareWorld,
    /// The checked row expression and its original bindings.
    pub projection: ReaderProtocolProjection,
}

/// An admitted history field with its native initializer and operation updates.
pub struct PackageHistory<'a> {
    /// The selected concrete object type.
    pub(crate) object_type: DeclarationKey,
    /// The original declared history field name.
    pub(crate) field: &'a str,
    /// The full bounded value type, including its declared bounds.
    pub(crate) declared: ValueType,
    /// The admitted initial literal.
    pub(crate) initial: Value,
    /// Updates for the exact concrete operations named by the row.
    pub(crate) updates: Vec<PackageHistoryUpdate<'a>>,
}

/// An update projected over the original concrete operation's invocation frame.
pub(crate) struct PackageHistoryUpdate<'a> {
    /// The selected concrete operation declaration.
    pub(crate) operation: DeclarationKey,
    /// The package expression and runtime world.
    pub(crate) expression: Expression<'a>,
    /// Positions in the receiver-first invocation frame, in projected-slot order.
    pub(crate) input_slots: Vec<usize>,
}

/// A key-preserving association of two declared populations.
pub struct Population {
    /// The abstract population named by the mapping row.
    pub abstract_population: DeclarationKey,
    /// The concrete population whose keys the row maps.
    pub concrete_population: DeclarationKey,
    /// The abstract population node used for mapping order.
    pub order_key: NodeKey,
}

/// An abstract field and its declared value expression.
pub struct Field<'a> {
    /// The abstract field's declaration identity.
    pub key: DeclarationKey,
    /// The expression that supplies this abstract field.
    pub expression: Expression<'a>,
}

/// An admitted concrete-to-abstract object mapping.
pub struct Object<'a> {
    /// The abstract object type produced by this object row.
    pub abstract_type: DeclarationKey,
    /// The concrete object type selected by this object row.
    pub concrete_type: DeclarationKey,
    /// The visible abstract fields and their row expressions.
    pub fields: Vec<Field<'a>>,
    /// The abstract fields left open by the declaration.
    pub hidden: Vec<DeclarationKey>,
}

/// The abstract operation application written by a step row.
pub struct OperationTarget<'a> {
    /// The abstract operation's declaration identity.
    pub key: DeclarationKey,
    /// The declared receiver type of the abstract operation.
    pub target_type: DeclarationKey,
    /// The row expression that selects the abstract receiver.
    pub receiver: Expression<'a>,
    /// Parameter expressions in declaration order, with absent open slots.
    pub arguments: Vec<Option<Expression<'a>>>,
    /// Whether the row binds the abstract operation result.
    pub binds_result: bool,
}

/// The abstract behaviour selected by an admitted step row.
pub enum Target<'a> {
    /// A declared abstract operation application.
    Operation(Box<OperationTarget<'a>>),
    /// A protocol node identified by its admitted class and declaration.
    ProtocolNode {
        /// The original selected protocol name.
        protocol: String,
        /// Original alias-free node path.
        node: String,
        /// Original argument expressions, with explicit open slots.
        arguments: Vec<Option<Expression<'a>>>,
    },
    /// An authored stuttering step.
    Stutter,
    /// An authored unrestricted abstract step.
    Any,
}

/// A concrete step class and its declared abstract target.
pub struct RefinementPackageStep<'a> {
    /// The declared concrete operation or protocol step class.
    pub class: Option<CheckedStepClass>,
    /// The abstract target written by this step row.
    pub target: Target<'a>,
    /// The original admitted concrete class spelling.
    pub source_class: &'a str,
    /// The original declaration owning that class, when declaration backed.
    pub source_node: Option<&'a CheckedNodeId>,
}

/// The authentic admitted rows read by the same refinement rules as source.
/// Construction accepts an admitted view and the existing model input only.
pub struct PackageRefinement<'a> {
    /// The refinement's declared identifier.
    pub name: &'a str,
    /// The admitted concrete model package identity.
    pub concrete_model: String,
    /// The clause owning the selected concrete protocol step declarations.
    pub concrete_protocol: Option<NodeKey>,
    /// Protocol declaration selected by the concrete rows.
    pub concrete_protocol_name: Option<String>,
    /// Authored fairness assumptions on concrete operations.
    pub concrete_fairness: Vec<filament_semantic_value::fairness::FairnessConstraint>,
    /// Authored fairness requirements on abstract operations.
    pub abstract_fairness: Vec<filament_semantic_value::fairness::FairnessConstraint>,
    /// The admitted abstract model package identity.
    pub abstract_model: String,
    /// The population mappings in stored declaration order.
    pub populations: Vec<Population>,
    /// The object and field mappings in stored declaration order.
    pub objects: Vec<Object<'a>>,
    /// History rows in their canonical execution order.
    pub histories: Vec<PackageHistory<'a>>,
    /// The step mappings in stored declaration order.
    pub steps: Vec<RefinementPackageStep<'a>>,
    /// The generated claim occurrences supplied by the admitted package.
    pub occurrences: &'a [filament_contract_model::CheckedOccurrence],
    /// The authenticated abstract protocol declaration's original name.
    pub abstract_side: AbstractSide,
    /// Exact selected protocol node and owning dependency from the checked body.
    pub protocol: Option<&'a RefinementKey>,
    /// Original admitted internal-class spellings, without source reconstruction.
    pub internal_classes: &'a [Box<str>],
    /// Original declaration correspondence retained by admission.
    pub class_catalog: Option<&'a filament_contract_model::RefinementClassCatalog>,
}

/// Whether a step row may leave an abstract argument open.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OpenArgumentRows {
    /// An open argument is an unsupported form.
    Refuse,
    /// An open argument reads as an unmapped argument.
    Admit,
}
