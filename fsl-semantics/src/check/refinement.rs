// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-135, FR-136, FR-137: the S3 check of a refinement declaration between
//! two state models (ADR-020 §1 RM-1 to RM-6).
//!
//! The assembler resolves a declaration's `using` alias into a
//! [`RefinementDeclaration`]; [`check_refinement`] resolves everything else
//! against the unit's admitted models: both model aliases, the population
//! map, the object map with its field rows, one step row per concrete
//! operation and the two fairness sets. It reports every refusal of the
//! declaration, in source order within each part, and yields a
//! [`CheckedRefinement`] only when there is none.
//!
//! A row expression is typed as a state-clause body is, with `self` bound to
//! the concrete object, and checked against the abstract type it defines
//! after reference lifting: a reference to an abstract object type that an
//! object row maps denotes the concrete object of the same key, so the
//! abstract type is read as a reference to the concrete type it is mapped
//! from.
//!
//! A row may also read a concrete population whole (FR-139, ADR-020 RM-8):
//! the population's name, and the `count`, `sum`, `exists`, `all`, `only` and
//! `seq` forms over it. S3 types them with the population's universe size `n`
//! symbolic. A row whose value depends on a population name, `count` or
//! integer `sum` records the bound that depends on `n` ([`PopulationUse`]),
//! and [`CheckedRefinement::admit_universes`] checks it against the type of
//! the row's use once a subject supplies the universes.

use filament_checked::node::{Arithmetic, NodeKind, Visit};
use crate::check::Edge;
mod catalog;
mod history;
mod internal_list;
mod protocol;
mod rows;
mod step_label;

use fsl_foundation::source::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug, With};
use std::collections::{BTreeMap, BTreeSet};

use crate::check::wire_id::structural_id;

pub use catalog::{
    KeyedCatalogClass, KeyedClassCatalog, KeyedMemoryClass, RefinementCatalogClass,
    RefinementCatalogNode, RefinementClassCatalog,
};
use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, EffectiveId, IllTypedCause, Integer,
    IntegerInterval, NodeKey, Presence, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{
    CompositeShape, FieldDeclaration, TypeEnvironment, UnionMemberDeclaration,
};
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::protocol::ProtocolNodeKind;
use fsl_forms::{
    AbstractSideForm, ArgumentForm, ExpressionForm, FairnessConstraintForm, FairnessSide,
    ProtocolDeclarationForm, RefinementForm, RefinementRowForm, StepRowForm, StepSourceForm,
    StepTargetForm,
};
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};
use fsl_foundation::{Code, Span};
pub use history::{HistoryRow, HistoryUpdate};
pub use internal_list::{AbstractStepClass, AbstractStepKind, ListDefect, ListDefectKind};
pub(crate) use internal_list::{ImportedProtocolClasses, NodeClass, ParsedLists, ProtocolClasses};
pub use protocol::{ChannelStepKind, MemoryStepKind, ProtocolStepKind, RoleStepKind};
pub(crate) use protocol::{ProtocolClause, ProtocolRefinement, SelectedProtocol};
pub(crate) use rows::{
    KeyedFairnessRow, KeyedHistoryRow, KeyedObjectRow, KeyedPopulationRow, KeyedRefinementRows,
    KeyedStepRow, KeyedStepTarget,
};
pub use step_label::{observation, LabelStep, RowObservation, StepLabel};

use super::check::{
    bind_parameters, PopulationScope, ScopedHistory, ScopedPopulation, StateContext, Typer,
};
use super::ir::{static_integer_range, CheckedBody, CheckedNode};
use super::lowering::AdmittedModel;
use super::observation::Observations;
use super::profile::TemporalProfile;
use super::protocol_clause::ProtocolNodeId;
use super::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use super::state_clause::{observation_of, ClauseDeclarations, ClauseOperation, PopulationDomain};
use crate::family::CheckContext;
use crate::model::clause_observation::Observation;
use crate::model::domain_package::PopulationRecord;
use crate::model::intake::type_identity_segment;
use crate::model::operation::OperationLookup;
use crate::model::state::MemberBound;
use crate::value::layer::HeaderLayer;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use ix_trace_rs::implements;

/// One `refinement` declaration the assembler resolved: its form and the
/// profile selection its `using` alias resolved to.
#[derive(Clone, Debug)]
pub struct RefinementDeclaration {
    /// The declaration as S2 built it.
    pub form: RefinementForm,
    /// The profile selection the `using` alias resolved to.
    pub selection: AuthoredProfileSelection,
}

/// Which kind of row a missing row would have been.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum RowClass {
    /// A `population` row for an abstract population.
    Population,
    /// An `object` row for an abstract object type.
    Object,
    /// A `step` row for a concrete operation.
    Step,
    /// A `step` row for a protocol node: an `event`, `send`, `receive`,
    /// `timeout` or `finish` node, an attempt node no operation row covers,
    /// or a `parallel`'s `fork` or `join` (FR-136).
    Node,
    /// A `step` row for a compensation template's `cattempt`, `cend`,
    /// `cfail`, `ctimeout` or `cexpire`.
    Template,
    /// A `step` row for a channel's `duplicate` or `lose`.
    Channel,
    /// A `step` row for a replicated role's `spawn` or `retire`.
    Role,
    /// A `step` row for the `activation on each` trigger.
    Trigger,
    /// A `step` row for a memory step kind.
    Memory,
}

/// A spelling of a refinement declaration that S3 has no checker for yet.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum UnsupportedFeature {
    /// An abstract protocol side (FR-147, FSpec FR-375's
    /// `protocol-abstract-side`).
    ProtocolAbstractSide,
    /// A non-empty resolved internal list (FR-147, FSpec FR-375's
    /// `refinement-internal-list`).
    RefinementInternalList,
    /// A history row whose declared type has values with no FR-181 typed
    /// canonical form (an enum or a decimal), which a product state could not
    /// key (FR-138).
    HistoryRow,
    /// An abstract-operation application as the right side of a protocol
    /// step row: FR-136 binds `self` to the concrete receiver, and a
    /// protocol step has none that the requirement names.
    ProtocolStepApplication,
}

impl UnsupportedFeature {
    /// The feature's name in a refusal.
    pub fn name(self) -> &'static str {
        match self {
            Self::ProtocolAbstractSide => "protocol-abstract-side",
            Self::RefinementInternalList => "refinement-internal-list",
            Self::HistoryRow => "history-row",
            Self::ProtocolStepApplication => "protocol-step-application",
        }
    }
}

/// The refinement features this build has built (FR-135 "Refinement
/// features the build does not check"): a build capability and not a request
/// parameter. A declaration that uses a feature outside the set is refused
/// `unsupported_construct`/`not-yet-implemented`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RefinementSupport {
    /// `protocol-abstract-side`: `abstract <A>::<protocol>` (FR-147).
    pub protocol_abstract_side: bool,
    /// `refinement-internal-list`: a non-empty resolved internal list
    /// (FR-147).
    pub refinement_internal_list: bool,
}

impl RefinementSupport {
    /// What this build has built: both features of FR-147's S3 half.
    pub const BUILD: Self = Self {
        protocol_abstract_side: true,
        refinement_internal_list: true,
    };
}

impl Default for RefinementSupport {
    fn default() -> Self {
        Self::BUILD
    }
}

/// Why a refinement declaration was refused.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum RefinementCause {
    /// The `using` alias does not select the infinite-trace profile:
    /// `unknown_profile`/`wrong-selection-role`.
    WrongProfile {
        /// The identity the alias selected.
        selected: String,
    },
    /// A name resolves to no declaration of the model it must name:
    /// `missing_declaration`/`missing-name`.
    Unresolved {
        /// The name as written.
        name: String,
        /// The model the name belongs to, when it names a declaration of
        /// the other model of the refinement.
        held_by: Option<String>,
    },
    /// A name resolves to several operations, none of whose declaring types
    /// is more derived than every other: `ambiguous_declaration`/`ambiguous-name`.
    Ambiguous {
        /// The name as written.
        name: String,
    },
    /// A population, object type or concrete operation has no row:
    /// `missing_declaration`/`missing-name`.
    MissingRow {
        /// The kind of row.
        class: RowClass,
        /// The population, object type or operation, as qualified names
        /// spell it.
        name: String,
    },
    /// Two rows define one population, object type, field or operation:
    /// `invalid_model_binding`/`conflicting-binding`.
    Conflicting {
        /// The doubly defined name.
        name: String,
        /// The earlier row.
        first: Span,
    },
    /// A row names a declaration that cannot take its place:
    /// `invalid_model_binding`/`malformed-declaration`.
    Malformed {
        /// The name as written.
        name: String,
    },
    /// A row or header spelling the S2 form carries but S3 has no checker
    /// for yet: `unsupported_construct`/`not-yet-implemented` (FR-341-AC-5,
    /// which the spine classifies `unsupported`). A declaration holding one
    /// is refused rather than checked with the row ignored.
    Unsupported {
        /// The feature the declaration spells.
        feature: UnsupportedFeature,
        /// The identity of the profile the declaration selects.
        profile: String,
    },
    /// A row expression uses a form outside the value and model layers that
    /// the governing infinite-trace profile requires: `unsupported_construct`/
    /// `expression-form` (FSpec FR-375 "Row layers").
    UnsupportedRowForm {
        /// The identity of the layer that admits the expression form.
        layer: &'static str,
    },
    /// The abstract model declares relationships, which a refinement cannot
    /// map into its abstract state (FR-135-AC-7).
    AbstractRelationships {
        /// The unsupported declaration form.
        form: &'static str,
        /// The refinement whose abstract side declares it.
        refinement: String,
        /// The selected profile identity.
        profile: String,
    },
    /// A row reads a clock field of the concrete model, so the mapped
    /// abstract state would not be a function of the discrete state alone
    /// (FSpec FR-430 "Timed refinement"): `unsupported_construct`/
    /// `expression-form` at the read.
    ClockRead,
    /// A defect of the unit's `refinement_internals` value, located by the
    /// JSON Pointer inside it and not by a source span (FR-147 "Defects").
    InternalList(ListDefect),
    /// A class the internal list names that a step row's right side also
    /// names: `invalid_model_binding`/`conflicting-binding`, at the row and
    /// naming the entry (FR-147 "One class, one decision").
    ListEntryConflict {
        /// The class, by its alias-free spelling.
        class: String,
        /// The pointer of the list entry that names it.
        entry: String,
    },
    /// A population-valued row whose bound does not fit the type it is used
    /// as once the subject's universe fixes the population's size:
    /// `ill_typed`/`type-mismatch` (FR-139).
    PopulationBound {
        /// The row.
        row: String,
        /// The population, as the row writes it.
        population: String,
        /// The population's universe size.
        size: u64,
    },
    /// A node row's argument list whose length differs from the field count
    /// of the node's binder record: `ill_typed`/`operator-ineligible` at the
    /// node (FR-147 "Step rows and observations").
    NodeArgumentCount {
        /// The node, as written.
        node: String,
        /// The field count of the binder record.
        expected: usize,
        /// The number of arguments written.
        actual: usize,
    },
    /// A node row's argument whose type is not its binder field's type:
    /// `ill_typed`/`type-mismatch` at the argument (FR-147 "Step rows and
    /// observations").
    NodeArgumentType {
        /// The node, as written.
        node: String,
        /// The argument's position, from 0.
        position: usize,
        /// The field's type.
        expected: Box<ValueType>,
        /// The argument's type.
        actual: Box<ValueType>,
    },
    /// A field row's nested record, tuple or union structure does not pair
    /// with the abstract field's structure. The path is relative to the row
    /// field, with tuple positions written as `[n]` (FR-135-AC-17..19).
    CompositeTypeMismatch {
        /// The first mismatched semantic component, such as `box.target`,
        /// `[2]` or `holder.variant`.
        path: String,
    },
    /// A row's expression or type refused.
    Check(CheckCause),
}

/// A refusal of a refinement declaration, at the span of the row or name it
/// is about.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct RefinementRefusal {
    /// The declared name of the refinement.
    pub refinement: String,
    /// The span of the row, name or expression the refusal is about.
    pub span: Span,
    /// Why.
    pub cause: RefinementCause,
}

impl RefinementCause {
    /// One hand-over of [`CheckCause::code`]: the cause a `Check` holds, or
    /// the code this cause decides itself.
    pub(super) fn code_step(&self) -> super::refusal::Step<'_, Code> {
        match self {
            Self::Check(cause) => super::refusal::Step::Next(cause),
            other => super::refusal::Step::Done(other.code()),
        }
    }

    /// One hand-over of [`CheckCause::cause`].
    pub(super) fn cause_step(&self) -> super::refusal::TagStep<'_> {
        match self {
            Self::Check(cause) => super::refusal::TagStep::Next(cause),
            other => super::refusal::TagStep::Done(other.cause()),
        }
    }

    /// The refusal code.
    pub fn code(&self) -> Code {
        match self {
            Self::WrongProfile { .. } => Code::UnknownProfile,
            Self::Unresolved { .. } | Self::MissingRow { .. } => Code::MissingDeclaration,
            Self::Ambiguous { .. } => Code::AmbiguousDeclaration,
            Self::Conflicting { .. } | Self::Malformed { .. } | Self::ListEntryConflict { .. } => {
                Code::InvalidModelBinding
            }
            Self::InternalList(defect) => match defect.kind {
                ListDefectKind::Missing => Code::MissingDeclaration,
                ListDefectKind::Malformed | ListDefectKind::Conflicting => {
                    Code::InvalidModelBinding
                }
            },
            Self::Unsupported { .. }
            | Self::UnsupportedRowForm { .. }
            | Self::AbstractRelationships { .. }
            | Self::ClockRead => Code::UnsupportedConstruct,
            Self::PopulationBound { .. }
            | Self::NodeArgumentCount { .. }
            | Self::NodeArgumentType { .. }
            | Self::CompositeTypeMismatch { .. } => Code::IllTyped,
            Self::Check(cause) => cause.code(),
        }
    }

    /// The closed cause tag.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::WrongProfile { .. } => Some("wrong-selection-role"),
            Self::Unresolved { .. } | Self::MissingRow { .. } => Some("missing-name"),
            Self::Ambiguous { .. } => Some("ambiguous-name"),
            Self::Conflicting { .. } | Self::ListEntryConflict { .. } => {
                Some("conflicting-binding")
            }
            Self::InternalList(defect) => Some(match defect.kind {
                ListDefectKind::Missing => "missing-name",
                ListDefectKind::Malformed => "malformed-declaration",
                ListDefectKind::Conflicting => "conflicting-binding",
            }),
            Self::Malformed { .. } => Some("malformed-declaration"),
            Self::Unsupported { .. } => Some("not-yet-implemented"),
            Self::UnsupportedRowForm { .. } | Self::ClockRead => Some("expression-form"),
            Self::AbstractRelationships { .. } => Some("declaration-form"),
            Self::PopulationBound { .. }
            | Self::NodeArgumentType { .. }
            | Self::CompositeTypeMismatch { .. } => Some("type-mismatch"),
            Self::NodeArgumentCount { .. } => Some("operator-ineligible"),
            Self::Check(cause) => cause.cause(),
        }
    }
}

/// The checked body of one row expression: its parameters (`self`, then a
/// step's operation parameters), the body and the evaluation slots it needs.
pub struct CheckedRow {
    pub(crate) parameters: Vec<(String, ValueType)>,
    pub(crate) body: CheckedBody,
    pub(crate) slots: usize,
    pub(crate) uses: Vec<PopulationUse>,
    /// The observation each model read of the body takes, by the clause kind
    /// the row is typed as (FR-104). A history update reads its post-state
    /// fields at `post` and `pre(..)` operands at `pre`.
    pub(crate) observations: Observations,
    /// The name each body slot was bound under, indexed by slot.
    pub(crate) slot_names: Vec<String>,
    /// The refinement row this expression belongs to, as `Type.field` or
    /// `step operation` (FR-139 diagnostic ownership).
    pub(crate) name: String,
    /// The declaration site the body's locations name: the row
    /// expression, whose span tree [`Self::spans`] is (see [`row_site`]).
    pub(crate) site: String,
    /// The row expression's span tree, which locates the body's nodes.
    pub(crate) spans: fsl_forms::ExpressionSpans,
}

/// The checked value, without the row's source site and span tree.
impl std::fmt::Debug for CheckedRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CheckedRow")
            .field("parameters", &self.parameters)
            .field("body", &self.body)
            .field("slots", &self.slots)
            .field("uses", &self.uses)
            .field("observations", &self.observations)
            .field("slot_names", &self.slot_names)
            .field("name", &self.name)
            .finish_non_exhaustive()
    }
}

impl CheckedRow {
    /// Every model read of the body and the observation it takes, by the
    /// read's location.
    pub fn reads(&self) -> impl Iterator<Item = (&Location, Observation)> {
        self.observations.iter()
    }

    /// The parameters the body is checked over, `self` first.
    pub fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }

    /// The checked body.
    pub fn body(&self) -> CheckedNode<'_> {
        self.body.root()
    }

    /// The number of evaluation slots of the body.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// The bounds of this row that depend on a population's universe size,
    /// which a subject's admission checks (FR-139).
    pub fn population_uses(&self) -> &[PopulationUse] {
        &self.uses
    }

    /// The enclosing refinement row, as `Type.field` or `step operation`.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Project the evaluator row while retaining source spans and row-site
    /// data on this FSL record.
    pub fn evaluator_view(&self) -> filament_checked::model::refinement::CheckedRow {
        use filament_checked::construct;
        use filament_checked::model::observation::Observation as EvaluatorObservation;
        use filament_checked::model::refinement::PopulationValue as EvaluatorPopulationValue;

        let population_uses = self
            .population_uses()
            .iter()
            .map(|usage| {
                let value = match usage.value() {
                    PopulationValue::Objects => EvaluatorPopulationValue::Objects,
                    PopulationValue::Count => EvaluatorPopulationValue::Count,
                    PopulationValue::Sum { summand } => EvaluatorPopulationValue::Sum {
                        summand: summand.clone(),
                    },
                };
                construct::checked_population_use(
                    usage.row().to_owned(),
                    usage.population().to_owned(),
                    usage.key.clone(),
                    usage.member.clone(),
                    value,
                    usage.required().clone(),
                )
            })
            .collect();
        let observations = self
            .reads()
            .map(|(location, observation)| {
                let observation = match observation {
                    crate::model::clause_observation::Observation::Current => {
                        EvaluatorObservation::Current
                    }
                    crate::model::clause_observation::Observation::Pre => EvaluatorObservation::Pre,
                    crate::model::clause_observation::Observation::Post => {
                        EvaluatorObservation::Post
                    }
                };
                (location.clone(), observation)
            })
            .collect();
        construct::checked_row(
            self.name.clone(),
            self.parameters.clone(),
            self.body.evaluator_view().clone(),
            self.slots,
            population_uses,
            construct::observations(observations),
            self.slot_names.clone(),
        )
    }
}

/// The population-size-dependent value a row is (FR-139, ADR-020 RM-8).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PopulationValue {
    /// A concrete population name: `Set<Reference<T>>[0, n]`.
    Objects,
    /// `count(x in P where c)`: `Int[0, n]`.
    Count,
    /// `sum(x in P where c: e)`: the sum of `e`, which has this range, over
    /// at most `n` objects, and 0 over none.
    Sum {
        /// The range of `e`.
        summand: IntegerInterval,
    },
}

/// A row whose result is a population-size-dependent value (FR-139).
/// S3 checks every typing rule that does not depend on the universe size
/// `n` and records the bound that does, against the type of the row's use;
/// [`CheckedRefinement::admit_universes`] checks it once a subject supplies
/// the universes.
#[derive(Clone, Debug)]
pub struct PopulationUse {
    pub(crate) row: String,
    pub(crate) span: Span,
    pub(crate) population: String,
    pub(crate) key: DeclarationKey,
    pub(crate) member: EffectiveId,
    pub(crate) value: PopulationValue,
    pub(crate) required: ValueType,
}

impl PopulationUse {
    /// The row, as `Type.field` or `step operation`.
    pub fn row(&self) -> &str {
        &self.row
    }

    /// The population, as the row writes it.
    pub fn population(&self) -> &str {
        &self.population
    }

    /// The population's declaration.
    pub fn population_key(&self) -> &DeclarationKey {
        &self.key
    }

    /// Which value the row is.
    pub fn value(&self) -> &PopulationValue {
        &self.value
    }

    /// The type the row's value is used as.
    pub fn required(&self) -> &ValueType {
        &self.required
    }

    /// The row value's type once the population's universe has `size`
    /// objects, or `None` when that bound is not representable.
    pub fn admitted_type(&self, size: u64) -> Option<ValueType> {
        let count = Integer::from(size);
        match &self.value {
            PopulationValue::Objects => Some(ValueType::collection(CollectionType::new(
                CollectionKind::Set,
                ValueType::Reference(self.member.clone()),
                Some(CardinalityBound::new(0, size).ok()?),
            ))),
            PopulationValue::Count => Some(ValueType::Int(
                IntegerInterval::new(Integer::zero(), count).ok()?,
            )),
            PopulationValue::Sum { summand } => {
                let lower = summand.lower().mul(&count);
                let upper = summand.upper().mul(&count);
                let zero = Integer::zero();
                Some(ValueType::Int(
                    IntegerInterval::new(
                        if lower < zero { lower } else { zero.clone() },
                        if upper > zero { upper } else { zero },
                    )
                    .ok()?,
                ))
            }
        }
    }

    /// Whether the row's value fits the type it is used as when the
    /// population has `size` objects.
    fn fits_at(&self, size: u64) -> bool {
        let Some(actual) = self.admitted_type(size) else {
            return false;
        };
        match (&actual, &self.required) {
            (ValueType::Int(_), ValueType::Integer) => true,
            (ValueType::Int(source), ValueType::Int(target)) => {
                target.lower() <= source.lower() && source.upper() <= target.upper()
            }
            // `Set<Reference<T>>[0, n]` fits a set of the same element whose
            // bound contains `[0, n]`, or has none.
            (ValueType::Collection(source), ValueType::Collection(target)) => {
                source.kind() == target.kind()
                    && source.element() == target.element()
                    && match (source.bound(), target.bound()) {
                        (_, None) => true,
                        (Some(source), Some(target)) => {
                            target.minimum() <= source.minimum()
                                && source.maximum() <= target.maximum()
                        }
                        (None, Some(_)) => false,
                    }
            }
            _ => actual == self.required,
        }
    }
}

impl CheckedRefinement {
    /// The typed V2 body and key of this refinement (FSpec FR-375): its
    /// `abstract` root, a protocol subject's `protocol` clause and internal
    /// list, its keyed rows and its lowered class catalog. `steps` holds the
    /// authored step rows in declaration order, so the emission's
    /// `step_sources` names entry `i`'s own position, `i`.
    /// Construction remains in the check core; the package writer can
    /// serialize the checked body without depending on JSON or minting a
    /// semantic identity.
    pub fn v2_emission(&self) -> Result<RefinementV2Emission, RefinementV2EncodingError> {
        use filament_contract_model::{
            RefinementAssume, RefinementEnsure, RefinementField, RefinementKey, RefinementObject,
            RefinementOpen, RefinementPackageNodeKey, RefinementPopulation, RefinementStep,
            RefinementStepArgument, RefinementStepTarget,
        };
        let abstract_subject = self
            .abstract_subject_node
            .as_ref()
            .ok_or(RefinementV2EncodingError::MissingSubject)?;
        let concrete_subject = self
            .concrete_subject_node
            .as_ref()
            .ok_or(RefinementV2EncodingError::MissingSubject)?;
        let rows = self
            .row_keys
            .as_ref()
            .ok_or(RefinementV2EncodingError::MissingRows)?;
        let local = |key: &NodeKey| RefinementKey::Local(structural_id(key));
        let selected = |key: &NodeKey, package: Option<&String>| match package {
            Some(package) => RefinementKey::External(RefinementPackageNodeKey {
                package: package.clone().into_boxed_str(),
                node: structural_id(key),
            }),
            None => local(key),
        };
        let protocol_package = match &self.abstract_side {
            AbstractSide::Protocol {
                dependency: Some(dependency),
                ..
            } => Some(dependency.as_str().to_owned()),
            _ => None,
        };
        let abstract_key = self
            .abstract_external_subject_node
            .as_ref()
            .map(|node| selected(node, protocol_package.as_ref()))
            .unwrap_or_else(|| local(abstract_subject));
        let term = leaf_checked_term;
        let arguments = |arguments: &[Option<crate::check::node_key::LeafTerm>]| {
            arguments
                .iter()
                .map(|argument| match argument {
                    Some(leaf) => Ok(RefinementStepArgument::Term(Box::new(term(leaf)?))),
                    None => Ok(RefinementStepArgument::Open(RefinementOpen {
                        term: "open".into(),
                    })),
                })
                .collect::<Result<Vec<_>, RefinementV2EncodingError>>()
        };
        let mut keyed_populations: Vec<&KeyedPopulationRow> = rows.populations.iter().collect();
        keyed_populations
            .sort_by(|left, right| left.abstract_population.cmp(&right.abstract_population));
        let populations = keyed_populations
            .into_iter()
            .map(|row| RefinementPopulation {
                r#abstract: local(&row.abstract_population),
                concrete: structural_id(&row.concrete_population),
            })
            .collect();
        let mut keyed_objects: Vec<&KeyedObjectRow> = rows.objects.iter().collect();
        keyed_objects.sort_by(|left, right| left.abstract_type.cmp(&right.abstract_type));
        let objects = keyed_objects
            .into_iter()
            .map(|row| {
                let mut fields = row
                    .fields
                    .iter()
                    .map(|(name, expression)| {
                        Ok(RefinementField {
                            name: name.as_str().into(),
                            expression: term(expression)?,
                        })
                    })
                    .collect::<Result<Vec<_>, RefinementV2EncodingError>>()?;
                fields.sort_by(|left, right| left.name.as_bytes().cmp(right.name.as_bytes()));
                Ok(RefinementObject {
                    abstract_type: local(&row.abstract_type),
                    concrete_type: structural_id(&row.concrete_type),
                    fields,
                })
            })
            .collect::<Result<Vec<_>, RefinementV2EncodingError>>()?;
        let mut keyed_histories: Vec<&KeyedHistoryRow> = rows.histories.iter().collect();
        keyed_histories.sort_by(|left, right| {
            left.concrete_type
                .cmp(&right.concrete_type)
                .then_with(|| left.name.as_bytes().cmp(right.name.as_bytes()))
        });
        let histories = keyed_histories
            .into_iter()
            .map(|row| {
                let mut updates = row
                    .updates
                    .iter()
                    .map(|(operation, expression)| {
                        Ok(filament_contract_model::RefinementHistoryUpdate {
                            operation: structural_id(operation),
                            expression: term(expression)?,
                        })
                    })
                    .collect::<Result<Vec<_>, RefinementV2EncodingError>>()?;
                updates.sort_by(|left, right| left.operation.cmp(&right.operation));
                Ok(filament_contract_model::RefinementHistory {
                    concrete_type: structural_id(&row.concrete_type),
                    name: row.name.as_str().into(),
                    type_id: structural_id(&row.type_node),
                    initial: term(&row.initial)?,
                    updates,
                })
            })
            .collect::<Result<Vec<_>, RefinementV2EncodingError>>()?;
        let mut steps = Vec::with_capacity(rows.steps.len());
        let mut step_sources = Vec::with_capacity(rows.steps.len());
        for row in &rows.steps {
            let target = match &row.target {
                KeyedStepTarget::Operation {
                    operation,
                    target_type,
                    receiver,
                    arguments: written,
                } => RefinementStepTarget::Operation {
                    operation: local(operation),
                    target_type: local(target_type),
                    receiver: Box::new(term(receiver)?),
                    arguments: arguments(written)?,
                },
                KeyedStepTarget::ProtocolStep {
                    class,
                    node,
                    arguments: written,
                } => RefinementStepTarget::ProtocolStep {
                    class: class.as_str().into(),
                    node: node.as_ref().map(local),
                    arguments: arguments(written)?,
                },
                KeyedStepTarget::Stutter => RefinementStepTarget::Stutter,
                KeyedStepTarget::Any => RefinementStepTarget::Any,
            };
            steps.push(RefinementStep {
                source_class: row.source_class.as_str().into(),
                source_node: row.source_node.as_ref().map(structural_id),
                target,
            });
            step_sources.push(row.source);
        }
        fn fairness(
            rows: &[KeyedFairnessRow],
        ) -> Vec<(
            &NodeKey,
            filament_contract_model::RefinementFairnessKind,
            filament_contract_model::RefinementGranularity,
        )> {
            let mut rows: Vec<_> = rows
                .iter()
                .map(|row| {
                    (
                        &row.operation,
                        v2_fairness_kind(row.kind),
                        v2_granularity(row.granularity),
                    )
                })
                .collect();
            rows.sort_by(|left, right| {
                (left.0, fairness_label(left.1), granularity_label(left.2)).cmp(&(
                    right.0,
                    fairness_label(right.1),
                    granularity_label(right.2),
                ))
            });
            rows
        }
        let assume = fairness(&rows.assume)
            .into_iter()
            .map(|(operation, kind, granularity)| RefinementAssume {
                operation: structural_id(operation),
                kind,
                granularity,
            })
            .collect();
        let ensure = fairness(&rows.ensure)
            .into_iter()
            .map(|(operation, kind, granularity)| RefinementEnsure {
                operation: local(operation),
                kind,
                granularity,
            })
            .collect();
        let body = filament_contract_model::CheckedTerm::Refinement {
            name: self.name.as_str().into(),
            abstract_key: Box::new(abstract_key),
            profile: filament_contract_model::CheckedArtifactRef {
                authority: "agent-ix".into(),
                identity: self.profile.selection.identity.as_str().into(),
            },
            populations,
            objects,
            steps,
            histories,
            assume,
            ensure,
            protocol: self
                .abstract_protocol
                .as_ref()
                .map(|clause| Box::new(selected(clause, protocol_package.as_ref()))),
            abstract_internal: (!self.abstract_internal.is_empty()).then(|| {
                self.abstract_internal
                    .iter()
                    .map(|class| class.spelling().into())
                    .collect()
            }),
            class_catalog: self.class_catalog_keys.as_ref().map(v2_class_catalog),
        };
        let identity = self.v2_identity(concrete_subject)?;
        let protocol_is_external = matches!(
            self.abstract_side,
            AbstractSide::Protocol {
                dependency: Some(_),
                ..
            }
        );
        let mut dependencies: Vec<&NodeKey> = self
            .abstract_external_subject_node
            .is_none()
            .then_some(abstract_subject)
            .into_iter()
            .chain(
                self.abstract_protocol
                    .as_ref()
                    .filter(|_| !protocol_is_external),
            )
            .chain(
                self.class_catalog_keys
                    .iter()
                    .flat_map(KeyedClassCatalog::node_keys),
            )
            .chain(rows.node_keys())
            .collect();
        dependencies.sort();
        dependencies.dedup();
        Ok(RefinementV2Emission {
            identity,
            body,
            dependencies: dependencies.into_iter().cloned().collect(),
            step_sources,
            proof_eligible: self.proof_eligible(),
        })
    }

    /// FR-375: the class catalog of a model-abstract refinement, rebuilt
    /// once the unit's protocol clauses are checked, so the protocol clauses
    /// over the concrete model contribute their classes even when no step
    /// row selects one. The refinement's own check ran before any clause
    /// was checked.
    pub(crate) fn catalog_concrete_protocols(
        &mut self,
        declarations: &ClauseDeclarations<'_>,
        protocols: &[ProtocolView<'_>],
    ) -> Result<(), InternalFault> {
        if self.abstract_side != AbstractSide::Model {
            return Ok(());
        }
        // The models the refinement's check selected, by alias and package.
        let model = |alias: &str, selection: &DomainPackageRef| {
            declarations
                .models
                .iter()
                .find(|model| model.alias() == Some(alias) && model.selection() == selection)
                .ok_or_else(|| {
                    InternalFault::new(
                        "check.refinement-class-catalog",
                        "the-models-of-a-refinement-are-admitted",
                    )
                })
        };
        self.class_catalog = catalog::build(catalog::CatalogBuildInput {
            concrete_alias: &self.concrete_model,
            concrete_model: model(&self.concrete_model, &self.concrete_model_selection)?,
            abstract_alias: &self.abstract_model,
            abstract_model: model(&self.abstract_model, &self.abstract_model_selection)?,
            abstract_classes: None,
            declarations,
            protocols,
            has_abstract_protocol: false,
        })?;
        Ok(())
    }

    /// The refinement node's structural id (FSpec FR-322, FR-375): the
    /// declaring unit's package, which need not own the concrete subject,
    /// and the derived path `["relation", "refinement", name]` over the
    /// refinement's authored name. A declaration has one node, so its
    /// ordinal is zero.
    #[implements("FSpec-FR-322-AC-200")]
    fn v2_identity(
        &self,
        concrete_subject: &NodeKey,
    ) -> Result<NodeKey, RefinementV2EncodingError> {
        crate::check::derived_node_key(
            self.package_name
                .as_deref()
                .unwrap_or_else(|| concrete_subject.package()),
            super::NodeTag::Relation,
            "refinement",
            vec![filament_exact::PathSegment::Text(self.name.clone())],
            0,
        )
        .map_err(RefinementV2EncodingError::Identity)
    }

    /// Whether this declaration is in the current V2 emission slice: its
    /// rows and its class catalog, when it has one, lowered to node keys and
    /// a protocol subject's clause keyed.
    pub fn v2_emittable(&self) -> bool {
        let subject = match &self.abstract_side {
            AbstractSide::Model => self.abstract_internal.is_empty(),
            AbstractSide::Protocol { .. } => self.abstract_protocol.is_some(),
        };
        subject
            && self.row_keys.is_some()
            && self.class_catalog.is_some() == self.class_catalog_keys.is_some()
            && self.abstract_subject_node.is_some()
            && self.concrete_subject_node.is_some()
    }

    /// Whether S5 states step-simulation obligations for this refinement
    /// (FSpec FR-322's proof-eligible owner): no history row, no `any` step
    /// and no hidden abstract field. Such an owner carries one `generated`
    /// occurrence per obligation: the initial one, then one per step row.
    pub fn proof_eligible(&self) -> bool {
        self.history.is_empty()
            && !self
                .steps
                .iter()
                .any(|row| matches!(row.target, StepTarget::Any))
            && self.objects.iter().all(|object| object.hidden.is_empty())
    }

    /// FR-139: checks the bounds that depend on a population's universe
    /// size, once a request admits the concrete subject's `universes` and
    /// before exploration. Each `universes` entry is the number of objects of
    /// one concrete population. A row whose value, with that size
    /// substituted for `n`, does not fit the type it is used as is refused
    /// `ill_typed`/`type-mismatch`, naming the row, the population and its
    /// size; a population with no entry is refused `missing_declaration`/
    /// `missing-name`.
    ///
    /// # Errors
    ///
    /// Every refusal, in row order.
    pub fn admit_universes(
        &self,
        universes: &BTreeMap<DeclarationKey, u64>,
    ) -> Result<(), Vec<RefinementRefusal>> {
        let rows = self
            .objects
            .iter()
            .flat_map(|object| object.fields.iter().map(|field| &field.expression))
            .chain(self.steps.iter().flat_map(|step| {
                match &step.target {
                    StepTarget::Abstract {
                        receiver,
                        arguments,
                        ..
                    } => std::iter::once(receiver.as_ref())
                        .chain(arguments.iter().flatten())
                        .collect::<Vec<_>>(),
                    StepTarget::Node { arguments, .. } => {
                        arguments.iter().flatten().collect::<Vec<_>>()
                    }
                    StepTarget::Stutter | StepTarget::Any => Vec::new(),
                }
            }));
        let mut refusals = Vec::new();
        for row in rows {
            for used in &row.uses {
                let cause = match universes.get(&used.key) {
                    None => RefinementCause::Unresolved {
                        name: used.population.clone(),
                        held_by: None,
                    },
                    Some(size) if used.fits_at(*size) => continue,
                    Some(size) => RefinementCause::PopulationBound {
                        row: used.row.clone(),
                        population: used.population.clone(),
                        size: *size,
                    },
                };
                refusals.push(RefinementRefusal {
                    refinement: self.name.clone(),
                    span: used.span,
                    cause,
                });
            }
        }
        if refusals.is_empty() {
            Ok(())
        } else {
            Err(refusals)
        }
    }
}

/// A refinement's typed V2 node: its key, its body, its dependencies, the
/// source row of each step and whether it is proof-eligible.
#[derive(Debug)]
pub struct RefinementV2Emission {
    /// The refinement's structural node key.
    pub identity: NodeKey,
    /// The FR-375 body.
    pub body: filament_contract_model::CheckedTerm,
    /// Every local node the body names, ascending by structural id.
    pub dependencies: Vec<NodeKey>,
    /// For each `steps` entry in body order, its source row's position among
    /// the authored step rows.
    pub step_sources: Vec<usize>,
    /// See [`CheckedRefinement::proof_eligible`].
    pub proof_eligible: bool,
}

/// A refinement's checked V2 body could not be constructed.
#[derive(Debug)]
pub enum RefinementV2EncodingError {
    /// The checked declaration has no selected model subject.
    MissingSubject,
    /// The authored rows are not lowered to node keys.
    MissingRows,
    /// A row term's canonical bytes did not read back as a V2 term.
    Body(serde_json::Error),
    /// A row literal's value could not be built as a checked JSON value.
    Literal(filament_contract_model::CheckedJsonError),
    /// A row term could not be canonically encoded.
    Term(quire_canonical::Error),
    /// The refinement's structural node id is not a valid node key.
    Identity(filament_exact::InvalidNodeKey),
}

/// FSpec FR-375's `class_catalog` member: each declared class's node and
/// binder types as local node references, or a selected-package reference
/// for a dependency-owned abstract class node, and each memory class as its
/// closed memory entry.
fn v2_class_catalog(
    catalog: &KeyedClassCatalog,
) -> filament_contract_model::RefinementClassCatalog {
    use filament_contract_model::{
        RefinementAbstractClass, RefinementConcreteClass, RefinementDrain, RefinementKey,
        RefinementMemoryClass, RefinementMemoryModel, RefinementPackageNodeKey, RefinementTsoModel,
    };
    let memory = |class: KeyedMemoryClass| match class {
        KeyedMemoryClass::Drain(model) => RefinementMemoryClass::Drain {
            memory_model: match model {
                filament_semantic_value::memory::MemoryModelName::Sc => RefinementMemoryModel::Sc,
                filament_semantic_value::memory::MemoryModelName::Tso => RefinementMemoryModel::Tso,
                filament_semantic_value::memory::MemoryModelName::Ra => RefinementMemoryModel::Ra,
            },
            drain: RefinementDrain::StoreBufferFlush,
        },
        KeyedMemoryClass::Flush => RefinementMemoryClass::Flush {
            memory_model: RefinementTsoModel::Tso,
        },
    };
    let selected = |node: &NodeKey, dependency: Option<&String>| match dependency {
        Some(package) => RefinementKey::External(RefinementPackageNodeKey {
            package: package.clone().into_boxed_str(),
            node: structural_id(node),
        }),
        None => RefinementKey::Local(structural_id(node)),
    };
    filament_contract_model::RefinementClassCatalog {
        concrete: catalog
            .concrete()
            .iter()
            .map(|class| match class {
                KeyedCatalogClass::Declared {
                    class,
                    node,
                    binder_types,
                    ..
                } => RefinementConcreteClass::Declared {
                    class: class.as_str().into(),
                    node: structural_id(node),
                    binder_types: binder_types.iter().map(structural_id).collect(),
                },
                KeyedCatalogClass::Memory(class) => RefinementConcreteClass::Memory(memory(*class)),
            })
            .collect(),
        r#abstract: catalog
            .abstract_side()
            .iter()
            .map(|class| match class {
                KeyedCatalogClass::Declared {
                    class,
                    node,
                    binder_types,
                    dependency,
                } => RefinementAbstractClass::Declared {
                    class: class.as_str().into(),
                    node: selected(node, dependency.as_ref()),
                    binder_types: binder_types
                        .iter()
                        .map(|key| selected(key, dependency.as_ref()))
                        .collect(),
                },
                KeyedCatalogClass::Memory(class) => RefinementAbstractClass::Memory(memory(*class)),
            })
            .collect(),
    }
}

fn v2_fairness_kind(kind: FairnessKind) -> filament_contract_model::RefinementFairnessKind {
    match kind {
        FairnessKind::Weak => filament_contract_model::RefinementFairnessKind::Weak,
        FairnessKind::Strong => filament_contract_model::RefinementFairnessKind::Strong,
    }
}

fn v2_granularity(
    granularity: FairnessGranularity,
) -> filament_contract_model::RefinementGranularity {
    match granularity {
        FairnessGranularity::Each => filament_contract_model::RefinementGranularity::Each,
        FairnessGranularity::Whole => filament_contract_model::RefinementGranularity::Whole,
    }
}

/// The wire spelling a fairness row orders by after its operation.
fn fairness_label(kind: filament_contract_model::RefinementFairnessKind) -> &'static str {
    match kind {
        filament_contract_model::RefinementFairnessKind::Weak => "weak",
        filament_contract_model::RefinementFairnessKind::Strong => "strong",
    }
}

/// The wire spelling a fairness row orders by after its kind.
fn granularity_label(granularity: filament_contract_model::RefinementGranularity) -> &'static str {
    match granularity {
        filament_contract_model::RefinementGranularity::Each => "each",
        filament_contract_model::RefinementGranularity::Whole => "whole",
    }
}

/// A leaf's typed V2 term, built from its structural node references and
/// literal spelling (FSpec FR-322 "Scalar literal values").
#[implements("FSpec-FR-322-AC-36")]
fn leaf_checked_term(
    leaf: &crate::check::node_key::LeafTerm,
) -> Result<filament_contract_model::CheckedTerm, RefinementV2EncodingError> {
    use crate::check::node_key::{LeafTerm, LiteralValue, NodeRef};
    use filament_contract_model::CheckedTerm;
    use serde::de::Error as _;
    use serde_json::{json, Value};
    let admitted = |node: &NodeRef| {
        node.admitted().map(structural_id).ok_or_else(|| {
            RefinementV2EncodingError::Body(serde_json::Error::custom(
                "a refinement row term names a pending node",
            ))
        })
    };
    let spelled = |value: &filament_exact::Rational| {
        if value.is_integer() {
            value.numerator().to_string()
        } else {
            format!("{}/{}", value.numerator(), value.denominator())
        }
    };
    let term = match leaf {
        LeafTerm::Literal { ty, value } => {
            let (kind, value): (&str, Value) = match value {
                LiteralValue::Boolean(value) => ("boolean", json!(value)),
                LiteralValue::Integer(value) => ("integer", json!(value.to_string())),
                LiteralValue::Count(value) => ("integer", json!(value)),
                LiteralValue::Rational(value) => ("rational", json!(spelled(value))),
                LiteralValue::Decimal(value) => ("decimal", json!(value)),
                LiteralValue::Float32Bits(value) => ("float32_bits", json!(format!("{value:08x}"))),
                LiteralValue::Float64Bits(value) => {
                    ("float64_bits", json!(format!("{value:016x}")))
                }
                LiteralValue::Quantity(value) => ("quantity", json!(spelled(value))),
                LiteralValue::ClockBound(value) => {
                    ("quantity", json!(super::node_key::quantity_spelling(value)))
                }
                LiteralValue::Text(value) => ("text", json!(value)),
                LiteralValue::String(value) => ("string", json!(value)),
                LiteralValue::Reference(value) => ("reference", json!(value)),
                LiteralValue::Uuid(value) => ("uuid", json!(value.to_string())),
                LiteralValue::Timestamp(value) => ("timestamp", json!(value.to_string())),
                LiteralValue::Bytes(value) => ("bytes", json!(value)),
                LiteralValue::JsonObject(value) => ("json_object", json!(value)),
                LiteralValue::None => ("none", Value::Null),
                LiteralValue::Enum(case) => ("enum", json!(case)),
            };
            let type_id = admitted(ty)?;
            let value_kind =
                filament_contract_model::LiteralKind::from_wire(kind).ok_or_else(|| {
                    RefinementV2EncodingError::Body(serde_json::Error::custom(
                        "a refinement row literal names no wire kind",
                    ))
                })?;
            let value = filament_contract_model::CheckedJson::from_serializable(&value)
                .map_err(RefinementV2EncodingError::Literal)?;
            CheckedTerm::Literal {
                type_id,
                value_kind,
                value,
            }
        }
        LeafTerm::Reference { target } => CheckedTerm::Reference {
            target: admitted(target)?,
        },
        LeafTerm::DependencyReference { node } => {
            // FR-322 "Dependency references": a declared node, string path.
            let node = node
                .admitted()
                .ok_or_else(|| {
                    RefinementV2EncodingError::Body(serde_json::Error::custom(
                        "a refinement row term names a pending node",
                    ))
                })
                .and_then(|key| {
                    crate::check::wire_id::declared_id(key).map_err(|error| {
                        RefinementV2EncodingError::Body(serde_json::Error::custom(error))
                    })
                })?;
            CheckedTerm::DependencyReference {
                package: node.package.as_ref().into(),
                node,
            }
        }
    };
    // The terms are built directly: `CheckedNodeId` reads its raw JSON text,
    // which the derived `CheckedTerm` reader cannot buffer.
    Ok(term)
}

/// `population A::p from C::q`, resolved.
#[derive(Clone, Eq, PartialEq)]
pub struct PopulationRow {
    /// The abstract population.
    pub abstract_population: DeclarationKey,
    /// The population declaration's canonical model-node key. FR-140 reads
    /// population rows in this key order, independently of source names.
    pub order_key: NodeKey,
    /// The concrete population it is the key-preserving image of.
    pub concrete_population: DeclarationKey,
}

impl DebugWith for PopulationRow {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            abstract_population,
            order_key,
            concrete_population,
        } = self;
        f.debug_struct("PopulationRow")
            .field("abstract_population", &abstract_population)
            .field("order_key", &NodeKeyDebug(order_key, table))
            .field("concrete_population", &concrete_population)
            .finish()
    }
}

impl std::fmt::Debug for PopulationRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// `field = e` of an object row, resolved against an object type or a
/// state-machine field set.
#[derive(Debug)]
pub struct FieldRow {
    /// The abstract field.
    pub field: DeclarationKey,
    /// Its definition over the concrete object.
    pub expression: CheckedRow,
}

/// `object A::T from C::U { ... }`, resolved for an object type or a
/// state-machine field set.
#[derive(Debug)]
pub struct ObjectRow {
    /// The abstract object type.
    pub abstract_type: DeclarationKey,
    /// The concrete object type it is mapped from.
    pub concrete_type: DeclarationKey,
    /// The visible fields, in source order.
    pub fields: Vec<FieldRow>,
    /// The abstract fields no row defines (ADR-020 AX-2).
    pub hidden: Vec<DeclarationKey>,
}

/// The concrete step a `step` row maps (FR-136 Outputs).
///
/// FR-383's minting of the protocol nodes' keys is not built, so a class
/// names a node by its identity in the clause, and a template, channel or
/// role by its declared name, where FR-136 has `NodeKey`s.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepClass {
    /// A concrete operation.
    Operation(DeclarationKey),
    /// An `attempt` node, whose row takes precedence over its operation's.
    AttemptNode(ProtocolNodeId),
    /// A compensation template's `cattempt`, written as the template's name.
    CompensationAttempt(String),
    /// A compensation template's `cend`.
    CompensationEnd(String),
    /// A compensation template's `cfail`: a failed attempt.
    CompensationFail(String),
    /// A compensation template's `ctimeout`: a timed-out attempt.
    CompensationTimeout(String),
    /// A compensation template's `cexpire`: its thread ends with no recovery
    /// evaluated.
    CompensationExpire(String),
    /// A protocol node's step.
    ProtocolNode {
        /// Which step of the node.
        kind: ProtocolStepKind,
        /// The node.
        node: ProtocolNodeId,
    },
    /// A channel's `duplicate` or `lose`.
    Channel {
        /// Which step.
        kind: ChannelStepKind,
        /// The channel's declared name.
        channel: String,
    },
    /// A replicated role's `spawn` or `retire`.
    Role {
        /// Which step.
        kind: RoleStepKind,
        /// The role's declared name.
        role: String,
    },
    /// The `activation on each` trigger's `activate`.
    Trigger,
    /// A step of the memory model of an outermost `parallel`.
    MemoryStep(MemoryStepKind),
}

/// The right side of a `step` row, resolved.
#[derive(Debug)]
pub enum StepTarget {
    /// An abstract operation applied to a receiver and its arguments.
    Abstract {
        /// The abstract operation.
        operation: DeclarationKey,
        /// The abstract object type the row names for the receiver: the declaring
        /// type, or a subtype of it when the operation is inherited (FR-141-AC-16).
        target_type: DeclarationKey,
        /// The receiver, over the concrete step.
        receiver: Box<CheckedRow>,
        /// One entry per abstract parameter; `None` is `_`.
        arguments: Vec<Option<CheckedRow>>,
        /// Whether both operations declare a result, which the abstract
        /// result is then bound to the concrete one for.
        binds_result: bool,
    },
    /// `node <A>::<protocol>::<node>(argument, ...)`: an `attempt`, `event`,
    /// `send`, `receive` or `finish` node of the abstract protocol, with one
    /// entry per argument written (FR-147 "Step rows and observations").
    Node {
        /// The abstract protocol clause.
        protocol: String,
        /// The abstract node.
        node: String,
        /// The expressions over the concrete step, in source order; `None`
        /// is `_`.
        arguments: Vec<Option<CheckedRow>>,
    },
    /// `stutter`.
    Stutter,
    /// `any`.
    Any,
}

/// One `step` row, resolved.
#[derive(Debug)]
pub struct StepRow {
    /// The concrete step.
    pub class: StepClass,
    /// What it maps to.
    pub target: StepTarget,
    /// The class's alias-free spelling (FSpec FR-375 `source_class`): its
    /// FR-432 spelling with the concrete alias removed, such as
    /// `Cell::increment`, `fork Flow::par` or `memory drain`.
    pub(crate) spelling: String,
    /// An operation row's FR-146 record roots; `None` for a protocol row.
    pub(crate) roots: Option<RowRoots>,
}

impl StepRow {
    /// The concrete operation of an operation row, as a record references
    /// it: its declaring type and name; `None` for a protocol row.
    pub fn concrete_operation(&self) -> Option<(EffectiveId, &str)> {
        self.roots
            .as_ref()
            .map(|roots| (roots.operation.0.clone(), roots.operation.1.as_str()))
    }
}

/// FR-146 "Claim extent": what an operation row's `Step` record ranges over
/// besides the populations its contract clauses and the state mapping walk.
#[derive(Clone)]
pub(crate) struct RowRoots {
    /// The concrete operation, as a record references it (ADR-017 AR-4).
    pub(crate) operation: (EffectiveId, String),
    /// The receiver's type, the result's and each parameter's, then the
    /// abstract parameter domain of each `_` argument.
    pub(crate) types: Vec<ValueType>,
    /// The one concrete population covering the receiver's type (FR-104),
    /// or every one covering it in ascending `DeclarationKey` order.
    pub(crate) context: Result<Option<PopulationDomain>, Vec<DeclarationKey>>,
    /// The row's operation name, where an ambiguous context refuses.
    pub(crate) name_span: Span,
}

/// The checked roots, without the row's source span, as [`CheckedRow`]'s
/// value omits its site.
impl std::fmt::Debug for RowRoots {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("RowRoots")
            .field("operation", &self.operation)
            .field("types", &self.types)
            .field("context", &self.context)
            .finish_non_exhaustive()
    }
}

/// FR-146 "Claim extent": the populations a model subject's records range
/// over beyond each row's own roots.
#[derive(Clone, Debug, Default)]
pub(crate) struct SimulationRoots {
    /// The population covering each concrete object type the state mapping
    /// maps: the `Initial` record's roots.
    pub(crate) initial: BTreeSet<PopulationDomain>,
    /// Each population a `reaches` in the state mapping walks.
    pub(crate) mapping: BTreeSet<PopulationDomain>,
}

impl StepRow {
    /// The class's alias-free spelling.
    pub fn spelling(&self) -> &str {
        &self.spelling
    }
}

/// The declaration site of the row expression at `span`: one name per row
/// expression of the unit, under which its span tree locates its nodes.
pub(crate) fn row_site(span: Span) -> String {
    format!("refinement row {}..{}", span.start, span.end)
}

/// The original source region of one checked, authored step row (FR-136,
/// FSpec FR-375-AC-22). The containing [`CheckedRefinement`] is its owner;
/// `ordinal` is its position among that refinement's authored step rows,
/// before S4 reorders the semantic `steps` array.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RefinementStepSource {
    ordinal: usize,
    span: Span,
}

impl RefinementStepSource {
    /// The source-order ordinal among authored `step` rows.
    pub const fn ordinal(&self) -> usize {
        self.ordinal
    }

    /// The original checked source span of the entire row.
    pub const fn span(&self) -> Span {
        self.span
    }
}

/// The origin of a checked refinement fairness member (FR-137).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RefinementFairnessOrigin {
    /// Written as an `assume` or `ensure` row.
    Authored,
    /// Derived from default scheduler fairness over a concrete protocol.
    Scheduler,
}

/// A protocol thread target for a derived scheduler fairness member (FR-137).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RefinementThreadTarget {
    /// The protocol's root thread.
    Root,
    /// One branch of a `parallel`, named by the parallel's static path and
    /// the branch label.
    Branch {
        /// The `parallel` node's static declaration path.
        parallel: String,
        /// The branch label.
        branch: String,
    },
    /// One compensation template's thread target.
    CompensationTemplate {
        /// The compensation template's name.
        name: String,
    },
}

/// One member of a checked refinement fairness set (FR-137).
///
/// Authored members retain FR-123's operation constraint. Scheduler members
/// name a protocol thread target and are always `weak whole`; keeping the two
/// forms distinct prevents a thread obligation from being treated as an
/// operation fairness constraint by model-refinement consumers.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RefinementFairness {
    /// An authored operation constraint.
    Authored(FairnessConstraint),
    /// A scheduler constraint over a protocol thread.
    Scheduler(RefinementThreadTarget),
}

impl RefinementFairness {
    /// The origin of this fairness member.
    pub const fn origin(&self) -> RefinementFairnessOrigin {
        match self {
            Self::Authored(_) => RefinementFairnessOrigin::Authored,
            Self::Scheduler(_) => RefinementFairnessOrigin::Scheduler,
        }
    }

    /// The fairness kind; scheduler members are always weak.
    pub fn kind(&self) -> FairnessKind {
        match self {
            Self::Authored(constraint) => constraint.kind(),
            Self::Scheduler(_) => FairnessKind::Weak,
        }
    }

    /// The fairness granularity; scheduler members are always whole.
    pub fn granularity(&self) -> FairnessGranularity {
        match self {
            Self::Authored(constraint) => constraint.granularity(),
            Self::Scheduler(_) => FairnessGranularity::Whole,
        }
    }

    /// The authored operation constraint, or `None` for a scheduler member.
    pub fn operation_constraint(&self) -> Option<&FairnessConstraint> {
        match self {
            Self::Authored(constraint) => Some(constraint),
            Self::Scheduler(_) => None,
        }
    }

    /// The scheduler thread target, or `None` for an authored member.
    pub fn thread_target(&self) -> Option<&RefinementThreadTarget> {
        match self {
            Self::Authored(_) => None,
            Self::Scheduler(target) => Some(target),
        }
    }
}

/// A refinement between two models that checked (ADR-020 RM-1 to RM-6).
pub struct CheckedRefinement {
    pub(crate) name: String,
    pub(crate) profile: AuthoredProfileSelection,
    pub(crate) abstract_model: String,
    /// The canonical selected package for the abstract side; its identity
    /// is independent of the source alias (FR-135).
    pub(crate) abstract_model_selection: DomainPackageRef,
    /// The admitted version of the abstract package selection, when its
    /// selected package document declares one (FR-135).
    pub(crate) abstract_model_version: Option<String>,
    pub(crate) abstract_side: AbstractSide,
    pub(crate) abstract_internal: Vec<AbstractStepClass>,
    pub(crate) concrete_model: String,
    /// The canonical selected package for the concrete side; its identity
    /// is independent of the source alias (FR-135).
    pub(crate) concrete_model_selection: DomainPackageRef,
    /// The admitted version of the concrete package selection, when its
    /// selected package document declares one (FR-135).
    pub(crate) concrete_model_version: Option<String>,
    pub(crate) populations: Vec<PopulationRow>,
    pub(crate) objects: Vec<ObjectRow>,
    pub(crate) steps: Vec<StepRow>,
    /// Every authored step row's source provenance, including rows whose
    /// mapping makes this refinement ineligible for a proof. This remains
    /// attached to the checked owner independently of any S5 proof records.
    pub(crate) step_sources: Vec<RefinementStepSource>,
    pub(crate) history: Vec<HistoryRow>,
    pub(crate) concrete_fairness: Vec<RefinementFairness>,
    pub(crate) abstract_fairness: Vec<RefinementFairness>,
    pub(crate) concrete_object_types: Vec<EffectiveId>,
    /// The complete checked classes of protocol or memory subjects, derived
    /// independently of the authored step rows (FR-375, FSpec FR-464).
    pub(crate) class_catalog: Option<RefinementClassCatalog>,
    /// [`Self::class_catalog`] lowered to the package graph's node keys,
    /// once every class node is minted; absent while a contributing
    /// protocol clause has no node.
    pub(crate) class_catalog_keys: Option<KeyedClassCatalog>,
    /// The authored rows lowered to node keys, once every node they name is
    /// minted; absent while one is not (FSpec FR-375).
    pub(crate) row_keys: Option<KeyedRefinementRows>,
    /// The protocol clause the step rows select; absent for a model subject.
    /// The clause's node exists once the unit's protocol nodes are minted
    /// (FR-092), so the pipeline fills it after the check.
    pub(crate) concrete_protocol: Option<NodeKey>,
    /// The abstract protocol clause of a protocol subject, once the unit's
    /// protocol nodes are minted; absent for a model subject and for a
    /// clause that has no node.
    pub(crate) abstract_protocol: Option<NodeKey>,
    /// The selected local state-machine nodes, filled from the checked model
    /// selections after protocol refinement resolution.
    pub(crate) abstract_subject_node: Option<NodeKey>,
    /// Imported model root paired with a dependency-owned protocol subject,
    /// so the checked package IR can validate the protocol and its class
    /// catalog against the same selected package.
    pub(crate) abstract_external_subject_node: Option<NodeKey>,
    pub(crate) concrete_subject_node: Option<NodeKey>,
    /// The declaring unit's package: the package of the refinement's own
    /// node (FSpec FR-322), whatever package its subjects belong to.
    pub(crate) package_name: Option<String>,
    /// The full authored declaration region used by the V2 relation-node
    /// occurrence and source map.
    pub(crate) declaration_span: Span,
    /// The `declaration` occurrence of the refinement's V2 node, which keys
    /// its FR-144 requirement record; set when S3 writes the record.
    pub(crate) requirement: Option<filament_semantic_value::provenance::OccurrenceKey>,
    /// FR-146: the populations a model subject's per-step simulation
    /// records range over; `None` when it writes none.
    pub(crate) simulation: Option<SimulationRoots>,
    /// FR-146: the per-step simulation records S3 wrote, `Initial` first and
    /// then one per row in declaration order.
    pub(crate) simulations: Vec<super::step_simulation::StepSimulationEntry>,
}

impl DebugWith for CheckedRefinement {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            name,
            profile,
            abstract_model,
            abstract_model_selection,
            abstract_model_version,
            abstract_side,
            abstract_internal,
            concrete_model,
            concrete_model_selection,
            concrete_model_version,
            populations,
            objects,
            steps,
            step_sources,
            history,
            concrete_fairness,
            abstract_fairness,
            concrete_object_types,
            class_catalog,
            class_catalog_keys,
            row_keys,
            concrete_protocol,
            abstract_protocol,
            abstract_subject_node,
            abstract_external_subject_node,
            concrete_subject_node,
            package_name,
            declaration_span,
            requirement,
            simulation,
            simulations,
        } = self;
        f.debug_struct("CheckedRefinement")
            .field("name", &name)
            .field("profile", &profile)
            .field("abstract_model", &abstract_model)
            .field("abstract_model_selection", &abstract_model_selection)
            .field("abstract_model_version", &abstract_model_version)
            .field("abstract_side", &abstract_side)
            .field("abstract_internal", &abstract_internal)
            .field("concrete_model", &concrete_model)
            .field("concrete_model_selection", &concrete_model_selection)
            .field("concrete_model_version", &concrete_model_version)
            .field("populations", &With(populations, table))
            .field("objects", &objects)
            .field("steps", &steps)
            .field("step_sources", &step_sources)
            .field("history", &history)
            .field("concrete_fairness", &concrete_fairness)
            .field("abstract_fairness", &abstract_fairness)
            .field("concrete_object_types", &concrete_object_types)
            .field("class_catalog", &class_catalog)
            .field("class_catalog_keys", &class_catalog_keys)
            .field("row_keys", &row_keys)
            .field(
                "concrete_protocol",
                &concrete_protocol
                    .as_ref()
                    .map(|key| NodeKeyDebug(key, table)),
            )
            .field(
                "abstract_protocol",
                &abstract_protocol
                    .as_ref()
                    .map(|key| NodeKeyDebug(key, table)),
            )
            .field(
                "abstract_subject_node",
                &abstract_subject_node
                    .as_ref()
                    .map(|key| NodeKeyDebug(key, table)),
            )
            .field(
                "abstract_external_subject_node",
                &abstract_external_subject_node
                    .as_ref()
                    .map(|key| NodeKeyDebug(key, table)),
            )
            .field(
                "concrete_subject_node",
                &concrete_subject_node
                    .as_ref()
                    .map(|key| NodeKeyDebug(key, table)),
            )
            .field("package_name", &package_name)
            .field("declaration_span", &declaration_span)
            .field("requirement", &requirement)
            .field("simulation", &simulation)
            .field("simulations", &simulations)
            .finish()
    }
}

impl std::fmt::Debug for CheckedRefinement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl CheckedRefinement {
    /// FR-144: the occurrence that keys the refinement's requirement record
    /// in [`super::FslCheckedGraph::requirements`], the `declaration`
    /// occurrence of its V2 node. `None` for a refinement S3 wrote no record
    /// for, which a package that emits never holds.
    pub fn requirement_occurrence(
        &self,
    ) -> Option<&filament_semantic_value::provenance::OccurrenceKey> {
        self.requirement.as_ref()
    }

    /// FR-146: the per-step simulation records S3 wrote beside the
    /// refinement record, `Initial` first and then one `Step` per row in
    /// declaration order, each with its ADR-013 O-07 occurrence. Empty for a
    /// refinement with a hidden field, a history field or an `any` row.
    ///
    /// Interim, withdrawn when the spec defines a protocol row's `Step`
    /// record extent (STD-493 comment c699936f): a protocol subject writes
    /// none yet.
    pub fn step_simulations(&self) -> &[super::step_simulation::StepSimulationEntry] {
        &self.simulations
    }

    /// FR-144 (ADR-020 "Negotiation"): the TP-5 property form of the
    /// refinement's record, with a liveness half exactly when `F_A` is
    /// non-empty.
    pub fn property_form(&self) -> filament_semantic_value::fairness::PropertyForm {
        filament_semantic_value::fairness::PropertyForm::Refinement {
            liveness: !self.abstract_fairness.is_empty(),
        }
    }

    /// FR-144 "Requirement record": the requirements of the refinement's one
    /// record, keyed at its V2 node `node`: `temporal-satisfaction` over the
    /// concrete model subject, unbounded over the infinite-trace domain
    /// rooted at the node, with the fairness kinds of `F_C` and `F_A` and the
    /// TP-5 form.
    pub(crate) fn requirements(&self, node: NodeKey) -> crate::family::Requirements {
        let domains = std::collections::BTreeMap::from([(
            filament_semantic_value::bound::DomainKey::Node {
                node,
                path: Vec::new(),
            },
            fsl_foundation::bound::DomainKind::InfiniteTrace,
        )]);
        crate::family::Requirements::new(
            super::Capability::TemporalSatisfaction,
            crate::family::ClaimExtent::from_domains(domains),
        )
        .over_model_subject()
        .with_fairness(
            self.concrete_fairness
                .iter()
                .chain(&self.abstract_fairness)
                .map(RefinementFairness::kind),
        )
        .with_property_form(self.property_form())
    }

    /// The declared name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The infinite-trace profile selection.
    pub fn profile(&self) -> &AuthoredProfileSelection {
        &self.profile
    }

    /// The abstract model's alias.
    pub fn abstract_model(&self) -> &str {
        &self.abstract_model
    }

    /// The selected package identity for the abstract model.
    pub fn abstract_model_selection(&self) -> &DomainPackageRef {
        &self.abstract_model_selection
    }

    /// The selected abstract model package's source version, when admitted.
    pub fn abstract_model_version(&self) -> Option<&str> {
        self.abstract_model_version.as_deref()
    }

    /// The abstract subject: the model, or a protocol clause of it (FR-147).
    pub fn abstract_side(&self) -> &AbstractSide {
        &self.abstract_side
    }

    /// The abstract step classes the refinement's internal list makes
    /// internal, in ascending UTF-8 byte order of their alias-free
    /// spellings; empty for a model subject and for an absent list
    /// (FR-147 "Outputs").
    pub fn abstract_internal(&self) -> &[AbstractStepClass] {
        &self.abstract_internal
    }

    /// The concrete model's alias, the declaring package's.
    pub fn concrete_model(&self) -> &str {
        &self.concrete_model
    }

    /// The selected package identity for the concrete model.
    pub fn concrete_model_selection(&self) -> &DomainPackageRef {
        &self.concrete_model_selection
    }

    /// The selected concrete model package's source version, when admitted.
    pub fn concrete_model_version(&self) -> Option<&str> {
        self.concrete_model_version.as_deref()
    }

    /// The population rows, in source order.
    pub fn populations(&self) -> &[PopulationRow] {
        &self.populations
    }

    /// The object rows, in source order.
    pub fn objects(&self) -> &[ObjectRow] {
        &self.objects
    }

    /// The step rows, in source order.
    pub fn steps(&self) -> &[StepRow] {
        &self.steps
    }

    /// Whether this model refinement's step map is step-for-step. The caller
    /// supplies whether the selected concrete subject declares dense time;
    /// no concrete behavior is explored. Every row must map a concrete
    /// operation to an abstract operation step. Protocol rows, `stutter`, `any`, and dense-time
    /// subjects do not preserve the step positions required by `previous`
    /// and bounded interval operators.
    pub fn is_step_for_step(&self, concrete_time_is_dense: bool) -> bool {
        !concrete_time_is_dense
            && self.steps.iter().all(|row| {
                matches!(&row.class, StepClass::Operation(_))
                    && matches!(&row.target, StepTarget::Abstract { .. })
            })
    }

    /// Every authored step row's source region in source-row order.
    pub fn step_sources(&self) -> &[RefinementStepSource] {
        &self.step_sources
    }

    /// The protocol clause the step rows select (FR-136 "Selecting the
    /// concrete protocol"); `None` for a model subject.
    pub fn concrete_protocol(&self) -> Option<&NodeKey> {
        self.concrete_protocol.as_ref()
    }

    /// The abstract model's `model_root` node (FSpec FR-375).
    pub fn abstract_subject_node(&self) -> Option<&NodeKey> {
        self.abstract_subject_node.as_ref()
    }

    /// The concrete model's `model_root` node (FSpec FR-375).
    pub fn concrete_subject_node(&self) -> Option<&NodeKey> {
        self.concrete_subject_node.as_ref()
    }

    /// The authored refinement declaration span.
    pub fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// The complete checked class catalogs for a refinement whose subjects
    /// contribute protocol or memory step classes. Model-only refinements
    /// have no catalog.
    pub fn class_catalog(&self) -> Option<&RefinementClassCatalog> {
        self.class_catalog.as_ref()
    }

    /// The abstract protocol clause's node of a protocol subject, once it is
    /// minted.
    pub fn abstract_protocol(&self) -> Option<&NodeKey> {
        self.abstract_protocol.as_ref()
    }

    /// The class catalog lowered to node keys, when every class node of it
    /// is in the package graph.
    pub fn class_catalog_keys(&self) -> Option<&KeyedClassCatalog> {
        self.class_catalog_keys.as_ref()
    }

    /// Every row expression of the refinement: each field row, each step
    /// target's receiver and arguments, and each history update.
    pub(crate) fn rows(&self) -> impl Iterator<Item = &CheckedRow> {
        let fields = self
            .objects
            .iter()
            .flat_map(|object| object.fields.iter().map(|field| &field.expression));
        let steps = self.steps.iter().flat_map(|step| match &step.target {
            StepTarget::Abstract {
                receiver,
                arguments,
                ..
            } => std::iter::once(receiver.as_ref())
                .chain(arguments.iter().flatten())
                .collect::<Vec<_>>(),
            StepTarget::Node { arguments, .. } => arguments.iter().flatten().collect(),
            StepTarget::Stutter | StepTarget::Any => Vec::new(),
        });
        let updates = self
            .history
            .iter()
            .flat_map(|history| history.updates.iter().map(|update| &update.expression));
        fields.chain(steps).chain(updates)
    }

    /// The history rows, in source order (FR-138).
    pub fn history(&self) -> &[HistoryRow] {
        &self.history
    }

    /// The concrete fairness set `F_C`, with the origin of each member.
    pub fn concrete_fairness(&self) -> &[RefinementFairness] {
        &self.concrete_fairness
    }

    /// The authored operation constraints of `F_C`.
    ///
    /// Scheduler members of a concrete protocol subject do not name model
    /// operations and are omitted. Model-refinement engines consume this
    /// iterator while protocol consumers retain the complete set through
    /// [`Self::concrete_fairness`].
    pub fn concrete_operation_fairness(&self) -> impl Iterator<Item = &FairnessConstraint> + '_ {
        self.concrete_fairness
            .iter()
            .filter_map(RefinementFairness::operation_constraint)
    }

    /// The abstract fairness set `F_A`, with the origin of each member.
    pub fn abstract_fairness(&self) -> &[RefinementFairness] {
        &self.abstract_fairness
    }

    /// The authored operation constraints of `F_A`.
    pub fn abstract_operation_fairness(&self) -> impl Iterator<Item = &FairnessConstraint> + '_ {
        self.abstract_fairness
            .iter()
            .filter_map(RefinementFairness::operation_constraint)
    }

    /// Every object type of the concrete model, mapped by an object row or
    /// not: the contexts of the invariant clauses the concrete package
    /// holds (FR-146).
    pub fn concrete_object_types(&self) -> &[EffectiveId] {
        &self.concrete_object_types
    }
}

/// One model of the refinement and the alias the unit gives it.
struct Side<'a> {
    alias: &'a str,
    model: &'a AdmittedModel,
}

/// The abstract subject of a checked refinement (FR-135, FR-147).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AbstractSide {
    /// `abstract A`: the abstract model.
    Model,
    /// `abstract A::protocol`: a checked protocol clause of the abstract
    /// model.
    Protocol {
        /// The protocol clause's declared name.
        clause: String,
        /// The imported library identity when the clause comes from a
        /// checked dependency package.
        dependency: Option<crate::library::LibraryName>,
    },
}

/// One population of a model, with the name a row spells it by.
struct Population<'a> {
    name: String,
    record: &'a PopulationRecord,
}

/// The names a row spells the concrete populations of `models` by, whether or
/// not the clause they are written in is a refinement's (FR-139).
pub(crate) fn population_names(models: &[AdmittedModel]) -> Vec<String> {
    models
        .iter()
        .filter_map(|model| {
            let alias = model.alias()?;
            Some(
                model
                    .population_domains()
                    .filter_map(move |(_, record, _)| {
                        let segment = type_identity_segment(&record.key.package, &record.key.node)?;
                        Some(super::source_model::qualified(alias, segment))
                    }),
            )
        })
        .flatten()
        .collect()
}

/// The names of the history fields `declarations` write (FR-138), which no
/// clause but the declaring refinement's rows may read.
pub(crate) fn history_names(declarations: &[RefinementDeclaration]) -> Vec<String> {
    declarations
        .iter()
        .flat_map(|declaration| &declaration.form.rows)
        .filter_map(|row| match row {
            RefinementRowForm::History(row) => Some(row.field.name.clone()),
            _ => None,
        })
        .collect()
}

/// One field-bearing declaration a refinement can map.
struct ObjectType {
    name: String,
    id: EffectiveId,
    key: DeclarationKey,
    kind: RefinementTypeKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RefinementTypeKind {
    ObjectType,
    StateMachine,
}

impl<'a> Side<'a> {
    /// Every population of the model, or the invariant an admitted
    /// population breaks by having no artifact name.
    fn populations(&self) -> Result<Vec<Population<'a>>, &'static str> {
        self.model
            .population_domains()
            .map(|(_, record, _)| {
                let segment = type_identity_segment(&record.key.package, &record.key.node)
                    .ok_or("population-identity-is-an-artifact-name")?;
                Ok(Population {
                    name: format!("{}::{segment}", self.alias),
                    record,
                })
            })
            .collect()
    }

    /// Every object type of the model, or the invariant an admitted object
    /// type breaks by being absent from the type environment.
    fn object_types(&self, types: &TypeEnvironment) -> Result<Vec<ObjectType>, &'static str> {
        self.model
            .object_types()
            .map(|(key, id)| {
                Ok(ObjectType {
                    name: types
                        .object_type(id.clone())
                        .ok_or("admitted-object-type-is-in-the-environment")?
                        .name()
                        .to_owned(),
                    id,
                    key: key.clone(),
                    kind: RefinementTypeKind::ObjectType,
                })
            })
            .collect()
    }

    /// Every object-type or state-machine field set a refinement can map.
    fn refinement_types(&self, types: &TypeEnvironment) -> Result<Vec<ObjectType>, &'static str> {
        let mut found = self.object_types(types)?;
        found.extend(
            self.model
                .state_machine_types()
                .map(|(key, id)| {
                    let name = types
                        .object_type(id.clone())
                        .ok_or("admitted-state-machine-is-in-the-type-environment")?
                        .name()
                        .to_owned();
                    Ok(ObjectType {
                        name,
                        id,
                        key: key.clone(),
                        kind: RefinementTypeKind::StateMachine,
                    })
                })
                .collect::<Result<Vec<_>, &'static str>>()?,
        );
        Ok(found)
    }
}

/// The refusals found in one declaration, in the order they were found.
struct Findings {
    refinement: String,
    refusals: Vec<SemanticCheckRefusal>,
}

impl Findings {
    fn refuse(&mut self, span: Span, cause: RefinementCause) {
        self.refusals.push(SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                refinement: self.refinement.clone(),
                span,
                cause,
            }))),
        });
    }

    /// A defect of the internal list, located inside its value and not by a
    /// source span.
    fn list_defect(&mut self, defect: ListDefect) {
        self.refuse(
            Span { start: 0, end: 0 },
            RefinementCause::InternalList(defect),
        );
    }

    fn unresolved(&mut self, name: &str, span: Span, held_by: Option<&str>) {
        self.refuse(
            span,
            RefinementCause::Unresolved {
                name: name.to_owned(),
                held_by: held_by.map(str::to_owned),
            },
        );
    }

    fn malformed(&mut self, name: &str, span: Span) {
        self.refuse(
            span,
            RefinementCause::Malformed {
                name: name.to_owned(),
            },
        );
    }

    fn fault(&mut self, invariant: &'static str) {
        self.refusals.push(SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                InternalFault::new("check.refinement", invariant),
            )))),
        });
    }
}

/// A qualified name split at its `::` separators, with the span of each
/// segment.
struct NameSegments<'n> {
    parts: Vec<&'n str>,
    span: Span,
    /// Whether the name's span covers exactly its spelling, so that a
    /// segment's span follows from its offset; with trivia between the
    /// tokens a segment is located by the whole name.
    exact: bool,
}

impl<'n> NameSegments<'n> {
    fn of(name: &'n fsl_forms::NameForm) -> Self {
        Self {
            parts: name.name.split("::").collect(),
            span: name.span,
            exact: name.span.end - name.span.start == name.name.len(),
        }
    }

    fn parts(&self) -> &[&'n str] {
        &self.parts
    }

    /// The span of the segment at `index`.
    fn span(&self, index: usize) -> Span {
        if !self.exact {
            return self.span;
        }
        let offset: usize = self.parts[..index].iter().map(|part| part.len() + 2).sum();
        Span {
            start: self.span.start + offset,
            end: self.span.start + offset + self.parts[index].len(),
        }
    }
}

/// The object type name and member of `Alias::Type::member`.
fn split_member(name: &str) -> Option<(&str, &str)> {
    name.rsplit_once("::")
}

/// Whether a value of `actual` fits a slot of `required` (ADR-016 SC-2): the
/// same type, an integer in a containing integer range, an object reference
/// to a subtype, or a record to a record it specializes (FR-359). An `Option`
/// or collection type is invariant in its payload, as FR-359 states: a type's
/// identity includes its element type, so `Option<S>` or `Sequence<S>` is not
/// an `Option<P>` or `Sequence<P>` for a child `S` of `P`.
fn conforms(types: &TypeEnvironment, actual: &ValueType, required: &ValueType) -> bool {
    match (actual, required) {
        (ValueType::Integer | ValueType::Int(_), ValueType::Integer) => true,
        (ValueType::Int(source), ValueType::Int(target)) => {
            target.lower() <= source.lower() && source.upper() <= target.upper()
        }
        (ValueType::Reference(sub), ValueType::Reference(sup)) => {
            types.conforms(sub.clone(), sup.clone())
        }
        (ValueType::Composite(sub), ValueType::Composite(sup)) => {
            types.composite_conforms(sub.clone(), sup.clone())
        }
        _ => actual == required,
    }
}

/// Whether `actual` supplies `required`, a type as the abstract side declares
/// it, after the object rows lift its references.
fn conforms_lifted(
    types: &TypeEnvironment,
    lifting: &BTreeMap<EffectiveId, EffectiveId>,
    actual: &ValueType,
    required: &ValueType,
) -> bool {
    lifted_mismatch(types, lifting, actual, required).is_none()
}

/// The first semantic component, in required-side declaration order, at which
/// `actual` stops supplying `required`. The path is empty when the value
/// itself does not supply it, and `None` means it does.
fn lifted_mismatch(
    types: &TypeEnvironment,
    lifting: &BTreeMap<EffectiveId, EffectiveId>,
    actual: &ValueType,
    required: &ValueType,
) -> Option<String> {
    LiftedPairing {
        types,
        lifting,
        paired: BTreeSet::new(),
    }
    .mismatch(actual, required)
}

/// One walk pairing a concrete type with an abstract one.
struct LiftedPairing<'a> {
    types: &'a TypeEnvironment,
    lifting: &'a BTreeMap<EffectiveId, EffectiveId>,
    /// Composite pairs already entered. A recursive declaration reaches its
    /// own pair again, which holds unless another component of it fails.
    paired: BTreeSet<(NodeKey, NodeKey)>,
}

impl LiftedPairing<'_> {
    /// [`lifted_mismatch`] at one position. A reference supplies an abstract
    /// one only through the object row that maps it, even when both sides
    /// share the object type.
    ///
    /// The walk is a fold (FR-356-AC-9): the native stack does not grow with
    /// the nesting of the types, and the path text is built once, at the
    /// first mismatch, from the components above it.
    fn mismatch(&mut self, actual: &ValueType, required: &ValueType) -> Option<String> {
        let mut walk = PairWalk {
            site: self,
            path: Vec::new(),
        };
        let root = PairNode::Types {
            actual,
            required,
            head: None,
        };
        match fold(&mut walk, root) {
            Ok(found) => found,
            Err(never) => match never {},
        }
    }
}

/// A position of the pairing walk.
enum PairNode<'t> {
    /// A type pair, entered under `head`, the path component above it.
    Types {
        actual: &'t ValueType,
        required: &'t ValueType,
        head: Option<String>,
    },
    /// A required record field: the checks that name no child run on entry.
    Field {
        actual: &'t [FieldDeclaration],
        required: &'t FieldDeclaration,
    },
    /// A required union member: the checks that name no child run on entry.
    Member {
        actual: &'t [UnionMemberDeclaration],
        required: &'t UnionMemberDeclaration,
    },
}

/// What a composite pair checks once every child matched.
enum PairTail<'t> {
    Nothing,
    /// An actual field the required record does not name.
    Record {
        actual: &'t [FieldDeclaration],
        required: &'t [FieldDeclaration],
    },
    /// Differing lengths of tuples (`[min]`) or unions (`variant`).
    Tuple {
        actual: usize,
        required: usize,
    },
    Union {
        actual: usize,
        required: usize,
    },
}

struct PairFrame<'t> {
    /// Whether this node pushed its head on the path.
    pushed: bool,
    tail: PairTail<'t>,
}

/// The state of one [`LiftedPairing::mismatch`] walk: the pairing and the
/// path components above the current node.
struct PairWalk<'s, 'a> {
    site: &'s mut LiftedPairing<'a>,
    path: Vec<String>,
}

impl<'s, 'a: 's> PairWalk<'s, 'a> {
    /// The path text of a mismatch `rest` below the current node.
    fn hit(&self, rest: &str) -> Option<String> {
        Some(joined_path(&self.path, rest))
    }

    fn enter_types(
        &mut self,
        actual: &'s ValueType,
        required: &'s ValueType,
        head: Option<String>,
        kids: &mut Kids<'_, '_, PairNode<'s>>,
    ) -> Entered<PairFrame<'s>, Option<String>> {
        let pushed = head.is_some();
        self.path.extend(head);
        match self.pair(actual, required, kids) {
            Entered::Done(found) => {
                if pushed {
                    self.path.pop();
                }
                Entered::Done(found)
            }
            Entered::Open(tail) => Entered::Open(PairFrame { pushed, tail }),
        }
    }

    fn pair(
        &mut self,
        mut actual: &'s ValueType,
        mut required: &'s ValueType,
        kids: &mut Kids<'_, '_, PairNode<'s>>,
    ) -> Entered<PairTail<'s>, Option<String>> {
        loop {
            match (actual, required) {
                (ValueType::Reference(actual), ValueType::Reference(required)) => {
                    let supplied = self.site.lifting.get(required).is_some_and(|mapped| {
                        self.site.types.conforms(actual.clone(), mapped.clone())
                    });
                    return Entered::Done((!supplied).then(|| self.hit("")).flatten());
                }
                // An option adds no path component.
                (ValueType::Option(inner_actual), ValueType::Option(inner_required)) => {
                    actual = inner_actual;
                    required = inner_required;
                }
                (ValueType::Collection(actual), ValueType::Collection(required)) => {
                    if actual.kind() != required.kind() || actual.bound() != required.bound() {
                        return Entered::Done(self.hit("[0]"));
                    }
                    kids.push(PairNode::Types {
                        actual: actual.element(),
                        required: required.element(),
                        head: Some("[0]".to_owned()),
                    });
                    return Entered::Open(PairTail::Nothing);
                }
                (ValueType::Map(actual), ValueType::Map(required)) => {
                    if actual.bound() != required.bound() {
                        return Entered::Done(self.hit("[key]"));
                    }
                    kids.push(PairNode::Types {
                        actual: actual.key(),
                        required: required.key(),
                        head: Some("[key]".to_owned()),
                    });
                    kids.push(PairNode::Types {
                        actual: actual.values(),
                        required: required.values(),
                        head: Some("[value]".to_owned()),
                    });
                    return Entered::Open(PairTail::Nothing);
                }
                (ValueType::Composite(actual), ValueType::Composite(required)) => {
                    return self.composite(actual, required, kids);
                }
                _ => {
                    let conforming = conforms(self.site.types, actual, required);
                    return Entered::Done((!conforming).then(|| self.hit("")).flatten());
                }
            }
        }
    }

    /// Composite declarations pair by their declared structure, because the
    /// abstract and concrete sides have separate keys. A declaration both
    /// sides share is walked too: its references still need object rows.
    fn composite(
        &mut self,
        actual: &NodeKey,
        required: &NodeKey,
        kids: &mut Kids<'_, '_, PairNode<'s>>,
    ) -> Entered<PairTail<'s>, Option<String>> {
        if !self.site.paired.insert((actual.clone(), required.clone())) {
            return Entered::Done(None);
        }
        let types: &'a TypeEnvironment = self.site.types;
        let (Some(actual), Some(required)) = (
            types.composite(actual.clone()),
            types.composite(required.clone()),
        ) else {
            return Entered::Done(self.hit(""));
        };
        match (actual.shape(), required.shape()) {
            (CompositeShape::Record(actual), CompositeShape::Record(required)) => {
                kids.extend(required.iter().map(|field| PairNode::Field {
                    actual,
                    required: field,
                }));
                Entered::Open(PairTail::Record { actual, required })
            }
            (CompositeShape::Tuple(actual), CompositeShape::Tuple(required)) => {
                kids.extend(actual.iter().zip(required).enumerate().map(
                    |(index, (paired, position))| PairNode::Types {
                        actual: paired,
                        required: position,
                        head: Some(format!("[{index}]")),
                    },
                ));
                Entered::Open(PairTail::Tuple {
                    actual: actual.len(),
                    required: required.len(),
                })
            }
            (CompositeShape::Union(actual), CompositeShape::Union(required)) => {
                kids.extend(required.iter().map(|member| PairNode::Member {
                    actual,
                    required: member,
                }));
                Entered::Open(PairTail::Union {
                    actual: actual.len(),
                    required: required.len(),
                })
            }
            _ => Entered::Done(self.hit("")),
        }
    }
}

impl<'s, 'a: 's> Fold for PairWalk<'s, 'a> {
    type Node = PairNode<'s>;
    type Frame = PairFrame<'s>;
    type Out = Option<String>;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: PairNode<'s>,
        kids: &mut Kids<'_, '_, PairNode<'s>>,
    ) -> Result<Entered<PairFrame<'s>, Option<String>>, Self::Err> {
        Ok(match node {
            PairNode::Types {
                actual,
                required,
                head,
            } => self.enter_types(actual, required, head, kids),
            PairNode::Field { actual, required } => {
                let name = required.name();
                let Some(paired) = actual.iter().find(|paired| paired.name() == name) else {
                    return Ok(Entered::Done(self.hit(name)));
                };
                if paired.presence() != required.presence() {
                    return Ok(Entered::Done(self.hit(name)));
                }
                self.enter_types(
                    paired.value_type(),
                    required.value_type(),
                    Some(name.to_owned()),
                    kids,
                )
            }
            PairNode::Member { actual, required } => {
                let Some(paired) = actual
                    .iter()
                    .find(|paired| paired.identifier() == required.identifier())
                else {
                    return Ok(Entered::Done(self.hit("variant")));
                };
                if paired.positions().len() != required.positions().len() {
                    return Ok(Entered::Done(self.hit("variant")));
                }
                kids.extend(
                    paired
                        .positions()
                        .iter()
                        .zip(required.positions())
                        .enumerate()
                        .map(|(index, (paired, position))| PairNode::Types {
                            actual: paired,
                            required: position,
                            head: Some(format!("variant[{index}]")),
                        }),
                );
                Entered::Open(PairFrame {
                    pushed: false,
                    tail: PairTail::Nothing,
                })
            }
        })
    }

    fn after_child(
        &mut self,
        _frame: &mut PairFrame<'s>,
        child: &Option<String>,
    ) -> Result<Flow, Self::Err> {
        Ok(if child.is_some() {
            Flow::Skip
        } else {
            Flow::Continue
        })
    }

    fn exit(
        &mut self,
        frame: PairFrame<'s>,
        kids: &mut [Option<String>],
    ) -> Result<Option<String>, Self::Err> {
        let found = kids
            .iter_mut()
            .find_map(Option::take)
            .or_else(|| match frame.tail {
                PairTail::Nothing => None,
                PairTail::Record { actual, required } => actual
                    .iter()
                    .find(|field| {
                        !required
                            .iter()
                            .any(|required| required.name() == field.name())
                    })
                    .and_then(|field| self.hit(field.name())),
                PairTail::Tuple { actual, required } => {
                    if actual == required {
                        None
                    } else {
                        self.hit(&format!("[{}]", actual.min(required)))
                    }
                }
                PairTail::Union { actual, required } => {
                    if actual == required {
                        None
                    } else {
                        self.hit("variant")
                    }
                }
            });
        if frame.pushed {
            self.path.pop();
        }
        Ok(found)
    }
}

/// `rest` under the components `heads`, outermost first: the nesting of
/// [`component_path`] over them, built in one pass. A component is followed
/// by nothing when `rest` is empty, directly by an index, and by `.` before
/// a member.
fn joined_path(heads: &[String], rest: &str) -> String {
    // Which separator follows each head, found from the innermost out by
    // tracking whether the text so far is empty or starts with `[`.
    let mut empty = rest.is_empty();
    let mut index = rest.starts_with('[');
    let mut separators = Vec::with_capacity(heads.len());
    for head in heads.iter().rev() {
        let separator = if empty || index { "" } else { "." };
        separators.push(separator);
        if !head.is_empty() {
            empty = false;
            index = head.starts_with('[');
        } else if !separator.is_empty() {
            empty = false;
            index = false;
        }
    }
    let mut path = String::with_capacity(heads.iter().map(String::len).sum::<usize>() + rest.len());
    for (head, separator) in heads.iter().zip(separators.iter().rev()) {
        path.push_str(head);
        path.push_str(separator);
    }
    path.push_str(rest);
    path
}

/// `rest` under the component `head`; an index follows its component directly.
#[ix_trace_rs::string_edge]
fn component_path(head: &str, rest: &str) -> String {
    match rest {
        "" => head.to_owned(),
        index if index.starts_with('[') => format!("{head}{index}"),
        member => format!("{head}.{member}"),
    }
}

fn requires_composite_pairing(value_type: &ValueType) -> bool {
    value_type.fold(|node, kids: &[bool]| match node {
        ValueType::Composite(_) => true,
        ValueType::Option(_) | ValueType::Collection(_) => kids.first().copied().unwrap_or(false),
        // A map key is a leaf: it pairs only when it is a composite.
        ValueType::Map(map) => {
            matches!(map.key(), ValueType::Composite(_)) || kids.first().copied().unwrap_or(false)
        }
        _ => false,
    })
}

/// Whether an object row maps every reference `value_type` holds outside a
/// composite; [`lifted_mismatch`] checks those inside one.
fn references_mapped(lifting: &BTreeMap<EffectiveId, EffectiveId>, value_type: &ValueType) -> bool {
    value_type.fold(|node, kids: &[bool]| match node {
        ValueType::Reference(object) => lifting.contains_key(object),
        ValueType::Option(_) | ValueType::Collection(_) => kids.first().copied().unwrap_or(true),
        // A map key is a leaf: a reference key needs its row.
        ValueType::Map(map) => {
            !matches!(map.key(), ValueType::Reference(object) if !lifting.contains_key(object))
                && kids.first().copied().unwrap_or(true)
        }
        _ => true,
    })
}

/// `value_type` with each reference to an abstract object type that an
/// object row maps replaced by a reference to the concrete type it is mapped
/// from (ADR-020 RM-3 reference lifting).
fn lift(lifting: &BTreeMap<EffectiveId, EffectiveId>, value_type: &ValueType) -> ValueType {
    let lifted_reference =
        |object: &EffectiveId| ValueType::Reference(lifting.get(object).unwrap_or(object).clone());
    value_type.fold(|node, kids: &[ValueType]| match (node, kids.first()) {
        (ValueType::Reference(object), _) => lifted_reference(object),
        (ValueType::Option(_), Some(payload)) => ValueType::option(payload.clone()),
        (ValueType::Collection(collection), Some(element)) => {
            ValueType::collection(filament_exact::CollectionType::new(
                collection.kind(),
                element.clone(),
                collection.bound(),
            ))
        }
        (ValueType::Map(map), Some(values)) => {
            // A map key is a leaf: only a reference key changes.
            let key = match map.key() {
                ValueType::Reference(object) => lifted_reference(object),
                other => other.clone(),
            };
            ValueType::Map(std::sync::Arc::new(
                filament_exact::MapType::new(key, values.clone(), map.bound())
                    .expect("a built map key is a leaf"),
            ))
        }
        (other, _) => other.clone(),
    })
}

/// What the check of one refinement declaration found.
pub(crate) enum RefinementCheck<'f> {
    /// Every part checked.
    Checked(Box<CheckedRefinement>),
    /// The rows select a protocol clause: everything that depends on the
    /// models only is checked, and the rest waits for the checked clause
    /// (FR-136 "Order of the checks").
    Protocol(Box<ProtocolRefinement<'f>>),
    /// Every refusal of the declaration.
    Refused(Vec<SemanticCheckRefusal>),
}

/// Checks the refinement `declaration` against the unit's models and the
/// names of its `protocols`, and returns what it found with the package's
/// running expression-node total after it.
pub(crate) fn check_refinement<'f: 'c, 'a, 'c>(
    declaration: &'f RefinementDeclaration,
    protocols: &'c [ProtocolDeclarationForm],
    declarations: &'c ClauseDeclarations<'a>,
    cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    env: &RefinementEnv<'c>,
) -> (RefinementCheck<'f>, u64) {
    let form = &declaration.form;
    let mut findings = Findings {
        refinement: form.name.name.clone(),
        refusals: Vec::new(),
    };
    let mut nodes = declarations.nodes_used;
    if TemporalProfile::from_identity(&declaration.selection.selection.identity)
        != Some(TemporalProfile::InfiniteTrace)
    {
        findings.refuse(
            form.profile.span,
            RefinementCause::WrongProfile {
                selected: declaration.selection.selection.identity.clone(),
            },
        );
    }
    let abstract_alias = match &form.abstract_side {
        AbstractSideForm::Model(alias) => alias,
        AbstractSideForm::Protocol { alias, clause } => {
            if !env.support.protocol_abstract_side {
                // FR-147: a build that has not built the protocol side
                // refuses it before any check of the side, and still checks
                // the rest of the declaration.
                findings.refuse(
                    clause.span,
                    RefinementCause::Unsupported {
                        feature: UnsupportedFeature::ProtocolAbstractSide,
                        profile: declaration.selection.selection.identity.clone(),
                    },
                );
            }
            alias
        }
    };
    // FR-480 "Selections and imports": each side is the model the
    // refinement's own unit binds its alias to.
    let side = |alias: &'c fsl_forms::DeclaredName| {
        declarations
            .scope
            .declared_model(declarations.models, &form.name.name, &alias.name)
            .map(|model| Side {
                alias: &alias.name,
                model,
            })
    };
    let (Some(abstract_side), Some(concrete_side)) = (side(abstract_alias), side(&form.concrete))
    else {
        for alias in [abstract_alias, &form.concrete] {
            if side(alias).is_none() {
                findings.unresolved(&alias.name, alias.span, None);
            }
        }
        return (RefinementCheck::Refused(findings.refusals), nodes);
    };
    if matches!(form.abstract_side, AbstractSideForm::Model(_))
        && abstract_side
            .model
            .relationship_declarations()
            .next()
            .is_some()
    {
        findings.refuse(
            abstract_alias.span,
            RefinementCause::AbstractRelationships {
                form: "relationship",
                refinement: form.name.name.clone(),
                profile: declaration.selection.selection.identity.clone(),
            },
        );
        return (RefinementCheck::Refused(findings.refusals), nodes);
    }
    let subject = match &form.abstract_side {
        AbstractSideForm::Model(_) => ListSubject::Model,
        AbstractSideForm::Protocol { clause, .. } => resolve_protocol(
            &mut findings,
            env,
            clause,
            &abstract_side,
            declarations.scope.types(),
            declarations.scope,
        ),
    };
    let internal = internal_list(
        &mut findings,
        env,
        form,
        &declaration.selection.selection.identity,
        &subject,
    );
    let clause_refused = matches!(subject, ListSubject::Refused);
    let abstract_dependency = match &subject {
        ListSubject::Protocol { dependency, .. } => dependency.clone(),
        _ => None,
    };
    let mut checker = Checker {
        declarations,
        clock_reading: env.clock_reading,
        protocols,
        abstract_side,
        concrete_side,
        findings,
        nodes: &mut nodes,
        lifting: BTreeMap::new(),
        maps_complete: true,
        baseline: 0,
        populations: None,
        history: Vec::new(),
        protocol_subject: matches!(form.abstract_side, AbstractSideForm::Protocol { .. }),
        protocol: match subject {
            ListSubject::Protocol { classes, .. } => Some(*classes),
            _ => None,
        },
        internal,
    };
    checker.baseline = checker.findings.refusals.len();
    let headers = checker.history_headers(form);
    let populations = checker.populations(form);
    let objects = checker.objects(form, cx);
    let StepRows {
        operations,
        written,
        protocol,
    } = checker.steps(form, cx);
    let history = checker.history_rows(headers, cx);
    let concrete_fairness = checker.fairness(form, FairnessSide::Assume);
    let abstract_fairness = checker.fairness(form, FairnessSide::Ensure);
    let simulation = (protocol.is_none() && history.is_empty())
        .then(|| checker.simulation_roots(&objects, &operations, form.name.span))
        .flatten();
    let concrete_object_types = checker
        .concrete_side
        .model
        .object_types()
        .map(|(_, id)| id)
        .collect();
    let abstract_model_selection = checker.abstract_side.model.selection().clone();
    let concrete_model_selection = checker.concrete_side.model.selection().clone();
    let class_catalog = match catalog::build(catalog::CatalogBuildInput {
        concrete_alias: checker.concrete_side.alias,
        concrete_model: checker.concrete_side.model,
        abstract_alias: checker.abstract_side.alias,
        abstract_model: checker.abstract_side.model,
        abstract_classes: checker.protocol.as_ref(),
        declarations,
        protocols: env.protocols,
        has_abstract_protocol: checker.protocol_subject && checker.protocol.is_some(),
    }) {
        Ok(catalog) => catalog,
        Err(fault) => {
            return (
                RefinementCheck::Refused(vec![SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                        fault,
                    )))),
                }]),
                nodes,
            );
        }
    };
    let Checker {
        findings,
        lifting,
        maps_complete,
        history: scoped_history,
        internal,
        protocol_subject,
        protocol: abstract_classes,
        ..
    } = checker;
    let checked = CheckedRefinement {
        name: form.name.name.clone(),
        profile: declaration.selection.clone(),
        abstract_model: abstract_alias.name.clone(),
        abstract_model_selection,
        abstract_model_version: None,
        abstract_side: match &form.abstract_side {
            AbstractSideForm::Model(_) => AbstractSide::Model,
            AbstractSideForm::Protocol { clause, .. } => AbstractSide::Protocol {
                clause: clause.name.clone(),
                dependency: abstract_dependency,
            },
        },
        abstract_internal: {
            let mut classes: Vec<AbstractStepClass> =
                internal.iter().map(|(class, _)| class.clone()).collect();
            classes.sort();
            classes
        },
        concrete_model: form.concrete.name.clone(),
        concrete_model_selection,
        concrete_model_version: None,
        populations,
        objects,
        steps: Vec::new(),
        step_sources: form
            .rows
            .iter()
            .filter_map(|row| match row {
                RefinementRowForm::Step(row) => Some(row.span),
                RefinementRowForm::Population(_)
                | RefinementRowForm::Object(_)
                | RefinementRowForm::History(_)
                | RefinementRowForm::Fairness(_) => None,
            })
            .enumerate()
            .map(|(ordinal, span)| RefinementStepSource { ordinal, span })
            .collect(),
        history,
        concrete_fairness,
        abstract_fairness,
        concrete_object_types,
        class_catalog,
        class_catalog_keys: None,
        row_keys: None,
        concrete_protocol: None,
        abstract_protocol: None,
        abstract_subject_node: None,
        abstract_external_subject_node: None,
        concrete_subject_node: None,
        package_name: None,
        requirement: None,
        simulation,
        simulations: Vec::new(),
        declaration_span: form.span,
    };
    // A protocol abstract side refused by its own clause checks reported
    // those refusals (FR-147 "Abstract side"); the refinement gives no check.
    let check = match protocol {
        _ if clause_refused => RefinementCheck::Refused(findings.refusals),
        // A protocol subject keeps every refusal found so far beside the
        // clause's, whichever part they come from: the clause check does
        // not wait on them (FR-136 "Order of the checks").
        Some((selection, rows)) => RefinementCheck::Protocol(Box::new(ProtocolRefinement {
            checked,
            operations,
            written,
            selection,
            rows,
            profile: declaration.selection.selection.identity.clone(),
            refusals: findings.refusals,
            name_span: form.name.span,
            typing: protocol::Typing {
                lifting,
                maps_complete,
                history: scoped_history,
                protocol_subject,
                abstract_classes,
                internal: internal.clone(),
            },
        })),
        None if findings.refusals.is_empty() => {
            RefinementCheck::Checked(Box::new(CheckedRefinement {
                steps: operations.into_iter().map(|(_, row)| row).collect(),
                ..checked
            }))
        }
        None => RefinementCheck::Refused(findings.refusals),
    };
    (check, nodes)
}

/// The rows of a declaration after its operation rows are checked.
struct StepRows<'f> {
    /// The operation rows that checked, each with its position among the
    /// declaration's rows.
    operations: Vec<(usize, StepRow)>,
    /// The operation of every operation row written, whether or not its
    /// right side checked: a refused right side is that row's refusal, and
    /// the operation still has its row.
    written: Vec<DeclarationKey>,
    /// The selected protocol and the rows that wait for its checked clause.
    protocol: Option<(protocol::Selection, Vec<(usize, &'f StepRowForm)>)>,
}

/// What the check of a refinement reads beyond the unit's models.
pub(crate) struct RefinementEnv<'e> {
    /// The refinement features this build has built.
    pub(crate) support: RefinementSupport,
    /// The unit's `refinement_internals` value, parsed.
    pub(crate) lists: &'e ParsedLists,
    /// The unit's protocol clauses, which a protocol subject selects among.
    pub(crate) protocols: &'e [ProtocolView<'e>],
    /// Whether an abstract protocol header is intentionally deferred because
    /// another unit refusal stops the check before protocol clauses run.
    pub(crate) defer_abstract_protocol_resolution: bool,
    /// The unit's clock-reading declarations, whose calls read clocks
    /// (FR-230).
    pub(crate) clock_reading: &'e [super::assemble::ClockReadingDeclaration],
}

/// One protocol clause of the unit and its check: `checked` is `None` when
/// the clause was refused by its own checks.
pub(crate) struct ProtocolView<'e> {
    pub(crate) form: &'e fsl_forms::ProtocolDeclarationForm,
    pub(crate) checked: Option<&'e super::protocol_clause::CheckedProtocol>,
    /// The attempts of the clause, as `protocol_clause::check` bound them.
    pub(crate) attempts: &'e [super::protocol_clause::BoundAttempt],
}

/// How a refinement's abstract subject resolved, which decides what its
/// internal list is resolved against.
enum ListSubject {
    /// A model subject: a list is never resolved against a protocol.
    Model,
    /// A protocol subject whose clause resolved.
    Protocol {
        classes: Box<ProtocolClasses>,
        dependency: Option<crate::library::LibraryName>,
    },
    /// A protocol subject whose clause did not resolve, or whose side the
    /// build has not built: it reported what it reports and its entries
    /// resolve against nothing.
    Unresolved,
    /// A protocol subject whose clause was refused by its own checks, which
    /// reported its refusals (FR-147 "Abstract side").
    Refused,
}

/// FR-147 "Abstract side": the checked clause `clause` names, among the
/// unit's protocol clauses whose roles act on the abstract model.
fn resolve_protocol(
    findings: &mut Findings,
    env: &RefinementEnv<'_>,
    clause: &fsl_forms::DeclaredName,
    abstract_side: &Side<'_>,
    types: &TypeEnvironment,
    scope: &super::check::Scope,
) -> ListSubject {
    // A build that has not built the side refused it already and reports
    // nothing else about it.
    let report = env.support.protocol_abstract_side;
    let selected = abstract_side.model.selection().identity.as_str();
    let dependency_models: Vec<_> = scope
        .imported_packages()
        .filter(|import| {
            import
                .graph
                .model_selections()
                .iter()
                .any(|selection| selection.identity.as_str() == selected)
        })
        .collect();
    if !dependency_models.is_empty() {
        let mut named = false;
        let object_types = abstract_side.object_types(types).unwrap_or_default();
        let matches: Vec<_> = dependency_models
            .iter()
            .filter_map(|import| {
                let classes = import.graph.imported_protocol_classes(&clause.name)?;
                named = true;
                (classes.model_selections.contains(selected)
                    || classes
                        .object_types
                        .iter()
                        .any(|context| object_types.iter().any(|object| object.id == *context)))
                .then_some((import.identity.clone(), &classes.classes))
            })
            .collect();
        if let [(dependency, classes)] = matches.as_slice() {
            let mut classes = (*classes).clone();
            classes.node_keys = dependency_models
                .iter()
                .find(|import| import.identity == *dependency)
                .and_then(|import| import.graph.protocol_node_keys(&clause.name))
                .cloned();
            classes.dependency = Some(dependency.as_str().to_owned());
            return ListSubject::Protocol {
                classes: Box::new(classes),
                dependency: Some(dependency.clone()),
            };
        }
        if report && !env.defer_abstract_protocol_resolution {
            if named {
                findings.malformed(&clause.name, clause.span);
            } else {
                findings.unresolved(&clause.name, clause.span, None);
            }
        }
        return ListSubject::Unresolved;
    }
    if let Some(view) = env
        .protocols
        .iter()
        .find(|view| view.form.name.name == clause.name)
    {
        let Some(checked) = view.checked else {
            return ListSubject::Refused;
        };
        let acts_on_abstract_model = {
            let object_types = abstract_side.object_types(types).unwrap_or_default();
            checked.roles.iter().any(|role| {
                role.context
                    .as_ref()
                    .is_some_and(|context| object_types.iter().any(|object| object.id == *context))
                    || role.model_selection.as_deref()
                        == Some(abstract_side.model.selection().identity.as_str())
            })
        };
        if !acts_on_abstract_model {
            if report {
                findings.malformed(&clause.name, clause.span);
            }
            return ListSubject::Unresolved;
        }
        return ListSubject::Protocol {
            classes: Box::new(ProtocolClasses::of(
                view.form,
                checked,
                view.attempts,
                types,
            )),
            dependency: None,
        };
    }
    let selected = abstract_side.model.selection().identity.as_str();
    let object_types = abstract_side.object_types(types).unwrap_or_default();
    let mut named = false;
    let matches: Vec<_> = scope
        .imported_packages()
        .filter_map(|import| {
            let classes = import.graph.imported_protocol_classes(&clause.name)?;
            named = true;
            (classes.model_selections.contains(selected)
                || classes
                    .object_types
                    .iter()
                    .any(|context| object_types.iter().any(|object| object.id == *context)))
            .then_some((import.identity.clone(), &classes.classes))
        })
        .collect();
    if let [(dependency, classes)] = matches.as_slice() {
        let mut classes = (*classes).clone();
        classes.node_keys = scope
            .imported_packages()
            .find(|import| import.identity == *dependency)
            .and_then(|import| import.graph.protocol_node_keys(&clause.name))
            .cloned();
        classes.dependency = Some(dependency.as_str().to_owned());
        return ListSubject::Protocol {
            classes: Box::new(classes),
            dependency: Some(dependency.clone()),
        };
    }
    if report && !env.defer_abstract_protocol_resolution {
        if named {
            findings.malformed(&clause.name, clause.span);
        } else {
            findings.unresolved(&clause.name, clause.span, None);
        }
    }
    ListSubject::Unresolved
}

/// FR-147 "The refinement's internal list": the classes `form`'s list makes
/// internal, each with the pointer of its entry, and the refusals the list
/// gives for this refinement. A defect found while parsing the value has
/// been reported with the value; a refinement with one has no list.
fn internal_list(
    findings: &mut Findings,
    env: &RefinementEnv<'_>,
    form: &RefinementForm,
    profile: &str,
    subject: &ListSubject,
) -> Vec<(AbstractStepClass, String)> {
    let name = &form.name.name;
    let (AbstractSideForm::Model(alias) | AbstractSideForm::Protocol { alias, .. }) =
        &form.abstract_side;
    let Some(object) = env.lists.object_of(name) else {
        return Vec::new();
    };
    if env.lists.is_defective(name) {
        return Vec::new();
    }
    let not_built = |findings: &mut Findings| {
        findings.refuse(
            alias.span,
            RefinementCause::Unsupported {
                feature: UnsupportedFeature::RefinementInternalList,
                profile: profile.to_owned(),
            },
        );
    };
    match subject {
        ListSubject::Protocol { classes, .. } => {
            let (resolved, missing) = classes.resolve_list(&alias.name, object);
            for pointer in &missing {
                findings.list_defect(ListDefect {
                    kind: ListDefectKind::Missing,
                    pointer: pointer.clone(),
                    first: None,
                });
            }
            if !missing.is_empty() {
                return Vec::new();
            }
            if !resolved.is_empty() && !env.support.refinement_internal_list {
                not_built(findings);
            }
            resolved
        }
        ListSubject::Model => {
            // A model subject selects no protocol to resolve an entry
            // against: a well-formed non-empty list is not yet built, or
            // malformed once it is.
            if object.non_empty {
                if env.support.refinement_internal_list {
                    findings.list_defect(ListDefect {
                        kind: ListDefectKind::Malformed,
                        pointer: object.pointer.clone(),
                        first: None,
                    });
                } else {
                    not_built(findings);
                }
            }
            Vec::new()
        }
        ListSubject::Unresolved | ListSubject::Refused => Vec::new(),
    }
}

struct Checker<'c, 'a> {
    declarations: &'c ClauseDeclarations<'a>,
    /// The unit's clock-reading declarations (FR-230).
    clock_reading: &'c [super::assemble::ClockReadingDeclaration],
    /// The unit's protocol declarations, which a step row may select.
    protocols: &'c [ProtocolDeclarationForm],
    abstract_side: Side<'c>,
    concrete_side: Side<'c>,
    findings: Findings,
    nodes: &'c mut u64,
    /// Each abstract object type an object row maps, with the concrete type
    /// it is mapped from.
    lifting: BTreeMap<EffectiveId, EffectiveId>,
    /// Whether the population and object maps checked without a refusal.
    /// Typing a step's receiver and arguments is meaningful only against a
    /// complete map: a type no row maps cannot be lifted.
    maps_complete: bool,
    /// How many refusals the header already holds, which say nothing of the
    /// maps.
    baseline: usize,
    /// The concrete populations a row may name, resolved on first use.
    populations: Option<PopulationScope>,
    /// The history fields a row may read (FR-138), in scope once their rows'
    /// headers check.
    history: Vec<ScopedHistory>,
    /// Whether the abstract side is written `abstract A::protocol`.
    protocol_subject: bool,
    /// The step classes of the selected abstract protocol clause, when the
    /// side is a protocol subject that resolved.
    protocol: Option<ProtocolClasses>,
    /// The classes the internal list makes internal, each with the pointer
    /// of the entry that names it.
    internal: Vec<(AbstractStepClass, String)>,
}

/// The first expression form in a refinement row that the governing
/// infinite-trace profile does not admit, with the token span and the layer
/// that admits it (FSpec FR-375 "Row layers").
fn unsupported_row_form(expression: &ExpressionForm) -> Option<(&'static str, Span)> {
    let required: std::collections::BTreeSet<_> = HeaderLayer::ValueComplete
        .admitted_forms()
        .into_iter()
        .chain(HeaderLayer::ModelComplete.admitted_forms())
        .collect();
    let predicates = std::collections::BTreeSet::new();
    let mut unsupported = None;
    super::layer::visit_located(
        &expression.expression,
        &expression.spans,
        expression
            .spans
            .at(&[])
            .unwrap_or(Span { start: 0, end: 0 }),
        |node, span| {
            let layer = match node {
                fsl_forms::ExprNode::ProtocolReference { .. } => {
                    Some("filament.protocol.complete/v1")
                }
                fsl_forms::ExprNode::StepLabel { .. } | fsl_forms::ExprNode::Stutter => {
                    Some("filament.temporal.complete/v1")
                }
                _ => super::layer::expression_form(node, &predicates).and_then(|form| {
                    if required.contains(&form) {
                        None
                    } else {
                        HeaderLayer::ALL
                            .into_iter()
                            .find(|layer| layer.admits(form))
                            .map(HeaderLayer::identity)
                    }
                }),
            };
            let layer = layer?;
            unsupported = Some((layer, span));
            Some(())
        },
    );
    unsupported
}

impl<'c, 'a> Checker<'c, 'a> {
    /// The concrete populations a row may name (FR-139): the populations of
    /// the concrete model whose members are of one object type, by the name
    /// a row spells them. A population of several member types names no
    /// single `Set<Reference<T>>` and is not offered.
    fn population_scope(&mut self) -> PopulationScope {
        if let Some(scope) = &self.populations {
            return scope.clone();
        }
        let scope = self.resolve_population_scope();
        self.populations = Some(scope.clone());
        scope
    }

    fn resolve_population_scope(&mut self) -> PopulationScope {
        let types = self.types();
        let populations = self.concrete_side.populations();
        let object_types = self.concrete_side.object_types(types);
        let (Ok(populations), Ok(object_types)) = (populations, object_types) else {
            self.fault("concrete-populations-and-object-types-are-admitted");
            return PopulationScope::default();
        };
        PopulationScope {
            populations: populations
                .into_iter()
                .filter_map(|population| {
                    let [member] = &population.record.member_types[..] else {
                        return None;
                    };
                    let member = object_types.iter().find(|object| &object.key == member)?;
                    Some(ScopedPopulation {
                        name: population.name,
                        key: population.record.key.clone(),
                        member: member.id.clone(),
                    })
                })
                .collect(),
        }
    }

    fn types(&self) -> &'a TypeEnvironment {
        self.declarations.scope.types()
    }

    /// FR-135 "Population map".
    fn populations(&mut self, form: &RefinementForm) -> Vec<PopulationRow> {
        let abstract_populations = {
            let found = self.abstract_side.populations();
            self.or_fault(found)
        };
        let concrete_populations = {
            let found = self.concrete_side.populations();
            self.or_fault(found)
        };
        let mut rows: Vec<PopulationRow> = Vec::new();
        // The abstract populations a row names on its left, and the row.
        let mut named: BTreeMap<&DeclarationKey, Span> = BTreeMap::new();
        for row in &form.rows {
            let RefinementRowForm::Population(row) = row else {
                continue;
            };
            let target = abstract_populations
                .iter()
                .find(|population| population.name == row.target.name);
            let source = concrete_populations
                .iter()
                .find(|population| population.name == row.source.name);
            if target.is_none() || source.is_none() {
                // A name that spells a population of the other model is the
                // wrong side of the row; one that spells none is missing.
                let wrong_side = |written: &fsl_forms::NameForm, others: &[Population<'_>]| {
                    others
                        .iter()
                        .any(|population| population.name == written.name)
                };
                let sides = [
                    (target.is_none(), &row.target, &concrete_populations),
                    (source.is_none(), &row.source, &abstract_populations),
                ];
                let mut reported_malformed = false;
                for (unresolved, written, others) in sides {
                    if !unresolved {
                        continue;
                    }
                    if wrong_side(written, others) {
                        // One refusal for a row with its sides swapped.
                        if !reported_malformed {
                            self.findings.malformed(&written.name, row.span);
                            reported_malformed = true;
                        }
                    } else {
                        self.findings.unresolved(&written.name, written.span, None);
                    }
                }
            }
            let Some(target) = target else {
                // A row with its sides swapped still names the abstract
                // population it was written for.
                if let Some(swapped) = abstract_populations
                    .iter()
                    .find(|population| population.name == row.source.name)
                {
                    named.entry(&swapped.record.key).or_insert(row.span);
                }
                continue;
            };
            match named.get(&target.record.key) {
                Some(first) => {
                    self.findings.refuse(
                        row.span,
                        RefinementCause::Conflicting {
                            name: target.name.clone(),
                            first: *first,
                        },
                    );
                    continue;
                }
                None => {
                    named.insert(&target.record.key, row.span);
                }
            }
            if let Some(source) = source {
                let Ok(order_key) = super::lowering::model_declaration_key(
                    &target.record.key.package,
                    super::NodeTag::Relation,
                    "population",
                    &target.record.key.node,
                ) else {
                    self.fault("admitted-abstract-population-has-a-population-node-key");
                    continue;
                };
                rows.push(PopulationRow {
                    abstract_population: target.record.key.clone(),
                    order_key,
                    concrete_population: source.record.key.clone(),
                });
            }
        }
        for population in &abstract_populations {
            if !named.contains_key(&population.record.key) {
                self.findings.refuse(
                    form.name.span,
                    RefinementCause::MissingRow {
                        class: RowClass::Population,
                        name: population.name.clone(),
                    },
                );
            }
        }
        rows
    }

    /// The abstract object types the abstract population `population`
    /// admits: its member types and each object type of the model that
    /// conforms to one.
    fn admitted(&self, population: &Population<'_>, types: &[ObjectType]) -> Vec<EffectiveId> {
        let members: Vec<EffectiveId> = population
            .record
            .member_types
            .iter()
            .filter_map(|key| self.abstract_side.model.effective_id(key))
            .collect();
        types
            .iter()
            .filter(|object| object.kind == RefinementTypeKind::ObjectType)
            .filter(|object| {
                members
                    .iter()
                    .any(|member| self.types().conforms(object.id.clone(), member.clone()))
            })
            .map(|object| object.id.clone())
            .collect()
    }

    /// FR-135 "Object map".
    fn objects(
        &mut self,
        form: &RefinementForm,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Vec<ObjectRow> {
        let abstract_types = {
            let found = self.abstract_side.refinement_types(self.types());
            self.or_fault(found)
        };
        let concrete_types = {
            let found = self.concrete_side.refinement_types(self.types());
            self.or_fault(found)
        };
        let abstract_populations = {
            let found = self.abstract_side.populations();
            self.or_fault(found)
        };
        let concrete_populations = {
            let found = self.concrete_side.populations();
            self.or_fault(found)
        };
        // The population rows that resolved, as (abstract, concrete).
        let mapped: Vec<(&Population<'_>, &Population<'_>)> = form
            .rows
            .iter()
            .filter_map(|row| match row {
                RefinementRowForm::Population(row) => Some((
                    abstract_populations
                        .iter()
                        .find(|population| population.name == row.target.name)?,
                    concrete_populations
                        .iter()
                        .find(|population| population.name == row.source.name)?,
                )),
                _ => None,
            })
            .collect();

        // The abstract populations some population row names on its left.
        let named: Vec<&Population<'_>> = abstract_populations
            .iter()
            .filter(|population| {
                form.rows.iter().any(|row| {
                    matches!(
                        row,
                        RefinementRowForm::Population(row)
                            if row.target.name == population.name
                                || row.source.name == population.name
                    )
                })
            })
            .collect();

        // The abstract types each object row maps, so every field expression
        // is lifted against the whole map.
        let mut first_rows: BTreeMap<EffectiveId, Span> = BTreeMap::new();
        let mut resolved: Vec<(&fsl_forms::ObjectRowForm, &ObjectType, &ObjectType)> = Vec::new();
        for row in &form.rows {
            let RefinementRowForm::Object(row) = row else {
                continue;
            };
            let target = self.type_named(&row.target, &abstract_types, &concrete_types);
            let source = self.type_named(&row.source, &concrete_types, &abstract_types);
            let (Some(target), Some(source)) = (target, source) else {
                continue;
            };
            if target.kind != source.kind {
                self.findings.malformed(&row.source.name, row.source.span);
                continue;
            }
            if target.kind == RefinementTypeKind::ObjectType {
                // An object-type mapping is admitted through the paired
                // populations; a state-machine field set is not population
                // bound (FR-135, FSpec FR-375).
                let admitting: Vec<&Population<'_>> = abstract_populations
                    .iter()
                    .filter(|population| {
                        self.admitted(population, &abstract_types)
                            .contains(&target.id)
                    })
                    .collect();
                if admitting.is_empty() {
                    self.findings.malformed(&row.target.name, row.target.span);
                    continue;
                }
                let sources: Vec<&Population<'_>> = mapped
                    .iter()
                    .filter(|(abstract_population, _)| {
                        admitting
                            .iter()
                            .any(|admitting| admitting.record.key == abstract_population.record.key)
                    })
                    .map(|(_, concrete_population)| *concrete_population)
                    .collect();
                if !sources.is_empty()
                    && !sources.iter().any(|population| {
                        population
                            .record
                            .member_types
                            .iter()
                            .filter_map(|key| self.concrete_side.model.effective_id(key))
                            .any(|member| self.types().conforms(source.id.clone(), member))
                    })
                {
                    self.findings.malformed(&row.source.name, row.source.span);
                    continue;
                }
            }
            if let Some(first) = first_rows.get(&target.id) {
                self.findings.refuse(
                    row.span,
                    RefinementCause::Conflicting {
                        name: target.name.clone(),
                        first: *first,
                    },
                );
                continue;
            }
            first_rows.insert(target.id.clone(), row.span);
            self.lifting.insert(target.id.clone(), source.id.clone());
            resolved.push((row, target, source));
        }
        let mut reported = std::collections::BTreeSet::new();
        for population in &named {
            for id in self.admitted(population, &abstract_types) {
                if !first_rows.contains_key(&id) && reported.insert(id.clone()) {
                    let name = abstract_types
                        .iter()
                        .find(|object| object.id == id)
                        .map_or_else(String::new, |object| object.name.clone());
                    self.findings.refuse(
                        form.name.span,
                        RefinementCause::MissingRow {
                            class: RowClass::Object,
                            name,
                        },
                    );
                }
            }
        }
        for machine in abstract_types
            .iter()
            .filter(|ty| ty.kind == RefinementTypeKind::StateMachine)
        {
            if !first_rows.contains_key(&machine.id) && reported.insert(machine.id.clone()) {
                self.findings.refuse(
                    form.name.span,
                    RefinementCause::MissingRow {
                        class: RowClass::Object,
                        name: machine.name.clone(),
                    },
                );
            }
        }

        self.maps_complete = self.findings.refusals.len() == self.baseline;
        let mut objects = Vec::new();
        for (row, target, source) in resolved {
            if let Some(object) = self.object_row(row, target, source, cx) {
                objects.push(object);
            }
        }
        objects
    }

    /// The refinable declaration of `types` that `name` spells; a name that
    /// spells one of `others` is malformed, and one that spells neither is
    /// missing.
    fn type_named<'t>(
        &mut self,
        name: &fsl_forms::NameForm,
        types: &'t [ObjectType],
        others: &[ObjectType],
    ) -> Option<&'t ObjectType> {
        if let Some(found) = types.iter().find(|object| object.name == name.name) {
            return Some(found);
        }
        if others.iter().any(|object| object.name == name.name) {
            self.findings.malformed(&name.name, name.span);
        } else {
            self.findings.unresolved(&name.name, name.span, None);
        }
        None
    }

    /// One object row's fields, and the abstract fields it leaves hidden.
    #[implements("FSpec-FR-154-AC-31")]
    fn object_row(
        &mut self,
        row: &fsl_forms::ObjectRowForm,
        target: &ObjectType,
        source: &ObjectType,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Option<ObjectRow> {
        let types = self.types();
        let mut defined: BTreeMap<&str, Span> = BTreeMap::new();
        let mut fields = Vec::new();
        let mut complete = true;
        for field in &row.fields {
            let written = field.field.name.as_str();
            // FSpec FR-900: an abstract clock's value is derived from the
            // mapped step row, so a field row cannot assign it. Clock fields
            // are not ordinary attributes, so reject them before resolving
            // the ordinary row field.
            if self
                .abstract_side
                .model
                .clock_field(target.id.clone(), written)
                .is_some()
            {
                self.findings.refuse(
                    field.span,
                    RefinementCause::Malformed {
                        name: written.to_owned(),
                    },
                );
                complete = false;
                continue;
            }
            let Some(attribute) = types.attribute(target.id.clone(), written) else {
                // The protocol's state takes no row (FR-147 "Abstract side").
                if self
                    .protocol
                    .as_ref()
                    .is_some_and(|classes| classes.has_state(written))
                {
                    self.findings.malformed(written, field.field.span);
                    complete = false;
                    continue;
                }
                self.findings.unresolved(
                    &format!("{}.{written}", target.name),
                    field.field.span,
                    None,
                );
                complete = false;
                continue;
            };
            if let Some(first) = defined.get(written) {
                self.findings.refuse(
                    field.span,
                    RefinementCause::Conflicting {
                        name: format!("{}.{written}", target.name),
                        first: *first,
                    },
                );
                complete = false;
                continue;
            }
            defined.insert(written, field.span);
            let declared = attribute.field();
            let required = if declared.presence() == Presence::Optional {
                ValueType::option(declared.value_type().clone())
            } else {
                declared.value_type().clone()
            };
            let key = self.abstract_side.model.field_key(&attribute.identity());
            // FSpec FR-154-AC-31: a constant written to a field typed by a
            // bounded model alias satisfies the alias bounds.
            let bounds = key
                .map(|key| self.declarations.scope.field_bounds(&key.node).to_vec())
                .unwrap_or_default();
            let expression = self.check_row_with(
                &field.value,
                Some(&required),
                &bounds,
                RowContext {
                    parameters: vec![("self".to_owned(), ValueType::Reference(source.id.clone()))],
                    kind: filament_semantic_value::temporal::StateClauseKind::Invariant,
                    operation: None,
                    label: format!("{}.{written}", target.name),
                    range_agnostic: false,
                },
                cx,
            );
            match (expression, key) {
                (Some(expression), Some(key)) => fields.push(FieldRow {
                    field: key.clone(),
                    expression,
                }),
                (_, None) => {
                    self.fault("abstract-field-has-a-declaration-key");
                    complete = false;
                }
                (None, Some(_)) => complete = false,
            }
        }
        let mut hidden = Vec::new();
        let Some(attributes) = types.attributes(target.id.clone()) else {
            self.fault("abstract-object-type-has-attributes");
            return None;
        };
        for attribute in attributes.iter() {
            if defined.contains_key(attribute.field().name()) {
                continue;
            }
            match self.abstract_side.model.field_key(&attribute.identity()) {
                Some(key) => hidden.push(key.clone()),
                None => {
                    self.fault("abstract-field-has-a-declaration-key");
                    complete = false;
                }
            }
        }
        complete.then(|| ObjectRow {
            abstract_type: target.key.clone(),
            concrete_type: source.key.clone(),
            fields,
            hidden,
        })
    }

    /// `found`, or an empty list and the internal fault of the invariant it
    /// reports broken.
    fn or_fault<T>(&mut self, found: Result<Vec<T>, &'static str>) -> Vec<T> {
        found.unwrap_or_else(|invariant| {
            self.fault(invariant);
            Vec::new()
        })
    }

    fn fault(&mut self, invariant: &'static str) {
        self.findings.fault(invariant);
    }

    /// Types `expression` over `context` for a row that defines `required`, a
    /// type as declared before reference lifting, and records its refusal at
    /// the expression's span.
    fn check_row(
        &mut self,
        expression: &ExpressionForm,
        required: &ValueType,
        context: RowContext,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Option<CheckedRow> {
        self.check_row_with(expression, Some(required), &[], context, cx)
    }

    /// [`Self::check_row`] where the type the row defines is `required`, or
    /// any type when there is none.
    fn check_row_as(
        &mut self,
        expression: &ExpressionForm,
        required: Option<&ValueType>,
        context: RowContext,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Option<CheckedRow> {
        self.check_row_with(expression, required, &[], context, cx)
    }

    /// [`Self::check_row_as`] where a constant the row ends in also
    /// satisfies `bounds`, the unit bounds of the position it is written into.
    fn check_row_with(
        &mut self,
        expression: &ExpressionForm,
        required: Option<&ValueType>,
        bounds: &[MemberBound],
        context: RowContext,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Option<CheckedRow> {
        if let Some((layer, span)) = unsupported_row_form(expression) {
            self.findings
                .refuse(span, RefinementCause::UnsupportedRowForm { layer });
            return None;
        }
        // FSpec FR-430: the row reads no clock place of the concrete
        // object, so the mapped state is a function of the discrete state.
        if let Some((_, ValueType::Reference(object))) = context.parameters.first() {
            if let Some(span) = super::timed_model::first_clock_read(
                expression,
                self.concrete_side.model,
                self.declarations.models,
                self.clock_reading,
                self.declarations.scope,
                object,
            ) {
                self.findings.refuse(span, RefinementCause::ClockRead);
                return None;
            }
        }
        let declarations = self.declarations;
        let Some(root_span) = expression.spans.at(&[]) else {
            self.fault("row-expression-has-a-span");
            return None;
        };
        let site = row_site(root_span);
        let location = Location::root(Origin::TypeDeclaration { name: site.clone() });
        let RowContext {
            parameters,
            kind,
            operation,
            label,
            range_agnostic,
        } = context;
        let populations = self.population_scope();
        let typed = (|| {
            let mut typer = Typer::new(
                declarations.scope,
                declarations.signatures,
                declarations.checking_limits,
                &mut *self.nodes,
                match kind {
                    filament_semantic_value::temporal::StateClauseKind::Invariant
                    | filament_semantic_value::temporal::StateClauseKind::Constraint => {
                        fsl_forms::ClauseKind::Invariant
                    }
                    filament_semantic_value::temporal::StateClauseKind::Precondition => {
                        fsl_forms::ClauseKind::Precondition
                    }
                    filament_semantic_value::temporal::StateClauseKind::Postcondition => {
                        fsl_forms::ClauseKind::Postcondition
                    }
                },
            )
            .with_cancel(declarations.cancel)
            .with_context(cx.reborrow(declarations.scope))
            .with_populations(populations.clone())
            .with_history(self.history.clone());
            bind_parameters(&mut typer, &parameters, &location)?;
            typer.enter_state_clause(StateContext {
                parent_projections: BTreeMap::new(),
                kind,
                operation,
                authored_operation: None,
                self_slot: 0,
                result_slot: None,
            });
            // One rule for every row: the expression's own type conforms to
            // the type it defines (ADR-016 SC-2), never a range-checked
            // coercion into it.
            let types = declarations.scope.types();
            // The ordinary typer compares composite declaration identity and
            // cannot see the cross-model component pairing. Infer rows that
            // carry a lifted reference without that expected type, then apply
            // the refinement's recursive lifted conformance rule below.
            let lifted = required.map(|required| lift(&self.lifting, required));
            let type_context = lifted
                .as_ref()
                .filter(|lifted| !requires_composite_pairing(lifted));
            let body =
                typer.infer_bounded(&expression.expression, type_context, bounds, &location)?;
            let uses = match required.zip(lifted.as_ref()) {
                None => Vec::new(),
                Some((required, _)) if requires_composite_pairing(required) => {
                    if let Some(component) =
                        lifted_mismatch(types, &self.lifting, body.root().value_type(), required)
                    {
                        let field = label.rsplit('.').next().unwrap_or(&label);
                        let path = if component.starts_with('[') {
                            component
                        } else {
                            component_path(field, &component)
                        };
                        return Err(SemanticCheckRefusal {
                            location: location.clone(),
                            cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                                refinement: self.findings.refinement.clone(),
                                span: root_span,
                                cause: RefinementCause::CompositeTypeMismatch { path },
                            }))),
                        });
                    }
                    Vec::new()
                }
                // Lifting leaves an unmapped reference as declared, so an
                // expression over a shared object type would conform to it.
                Some((required, _)) if !references_mapped(&self.lifting, required) => {
                    return Err(SemanticCheckRefusal::ill_typed(
                        &location,
                        IllTypedCause::TypeMismatch,
                    ));
                }
                Some((_, lifted))
                    if range_agnostic
                        && relaxed_conforms(types, body.root().value_type(), lifted) =>
                {
                    Vec::new()
                }
                Some((_, lifted)) => population_uses(
                    types,
                    &body,
                    lifted,
                    (&label, &populations),
                    expression
                        .spans
                        .at(&[])
                        .unwrap_or(Span { start: 0, end: 0 }),
                )
                .map_err(|cause| match cause {
                    Some(cause) => refuse_with(&location, cause),
                    None => SemanticCheckRefusal::ill_typed(&location, IllTypedCause::TypeMismatch),
                })?,
            };
            Ok::<_, SemanticCheckRefusal>((body, typer.slots(), typer.slot_names().to_vec(), uses))
        })();
        match typed {
            Ok((body, slots, slot_names, uses)) => {
                let observations =
                    Observations::of(body.root(), observation_of(kind), parameters.len());
                Some(CheckedRow {
                    parameters,
                    body,
                    slots,
                    uses,
                    observations,
                    slot_names,
                    name: label,
                    site,
                    spans: expression.spans.clone(),
                })
            }
            Err(refusal) => {
                match expression
                    .spans
                    .span_at(&refusal.location)
                    .or_else(|| expression.spans.at(&[]))
                {
                    Some(span) => self
                        .findings
                        .refuse(span, RefinementCause::Check(*refusal.cause)),
                    None => self.fault("row-expression-has-a-span"),
                }
                None
            }
        }
    }

    /// FR-146 "Claim extent": the populations a model subject's per-step
    /// simulation records range over, when it writes them (no hidden field
    /// and no `any` row; the caller checks history). An operation row whose
    /// receiver two concrete populations cover, or a state mapping
    /// reachability two cover, is refused `ambiguous_declaration`/
    /// `ambiguous-name` naming them, and no record is written.
    fn simulation_roots(
        &mut self,
        objects: &[ObjectRow],
        operations: &[(usize, StepRow)],
        name_span: Span,
    ) -> Option<SimulationRoots> {
        let writes = objects.iter().all(|object| object.hidden.is_empty())
            && !operations
                .iter()
                .any(|(_, row)| matches!(row.target, StepTarget::Any));
        if !writes {
            return None;
        }
        let scope = self.declarations.scope;
        let concrete = std::slice::from_ref(self.concrete_side.model);
        let mut roots = SimulationRoots::default();
        let mut ambiguous = false;
        for (_, row) in operations {
            if let Some(RowRoots {
                context: Err(keys),
                name_span: row_span,
                ..
            }) = &row.roots
            {
                self.ambiguous_populations(*row_span, row.spelling(), keys);
                ambiguous = true;
            }
        }
        for object in objects {
            let mapped = self
                .concrete_side
                .model
                .object_types()
                .find(|(key, _)| **key == object.concrete_type)
                .map(|(_, id)| id);
            if let Some(id) = mapped {
                match super::state_clause::population_of(concrete, id, scope.types()) {
                    Ok(domain) => roots.initial.extend(domain),
                    // A type with an operation row has refused at that row.
                    Err(keys) if !ambiguous => {
                        self.ambiguous_populations(name_span, &object.concrete_type.node, &keys);
                        ambiguous = true;
                    }
                    Err(_) => {}
                }
            }
            for field in &object.fields {
                match super::state_clause::walked_populations(
                    field.expression.body.root(),
                    concrete,
                    scope,
                ) {
                    Ok(walked) => roots.mapping.extend(walked),
                    Err(keys) => {
                        self.ambiguous_populations(name_span, &object.concrete_type.node, &keys);
                        ambiguous = true;
                    }
                }
            }
        }
        (!ambiguous).then_some(roots)
    }

    /// FR-146 "Claim extent" (FR-104's rule): `name` has no single context
    /// population; `populations` are the ones covering it, ascending.
    fn ambiguous_populations(&mut self, span: Span, name: &str, populations: &[DeclarationKey]) {
        let populations: Vec<&str> = populations.iter().map(|key| key.node.as_str()).collect();
        self.findings.refuse(
            span,
            RefinementCause::Ambiguous {
                name: format!("{name} ({})", populations.join(", ")),
            },
        );
    }

    /// FR-136: the operation rows, each right side checked, and, over a
    /// model subject, one row per concrete operation. The rows that select
    /// a protocol clause are classified here and resolved once the clause is
    /// checked (`ProtocolRefinement::complete`).
    fn steps<'f>(
        &mut self,
        form: &'f RefinementForm,
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> StepRows<'f> {
        let scope = self.declarations.scope;
        let types = self.types();
        let abstract_types = {
            let found = self.abstract_side.object_types(types);
            self.or_fault(found)
        };
        let concrete_types = {
            let found = self.concrete_side.object_types(types);
            self.or_fault(found)
        };
        let protocol::Classified { rows, selection } =
            protocol::classify(form, self.protocols, &concrete_types, &mut self.findings);
        let mut first_rows: BTreeMap<(EffectiveId, String), Span> = BTreeMap::new();
        let mut steps = Vec::new();
        let mut written = Vec::new();
        let mut deferred = Vec::new();
        for (index, row, sort) in rows {
            let source = match (&row.source, sort) {
                (_, protocol::RowSort::Refused) => continue,
                (_, protocol::RowSort::Unresolved) => {
                    self.fault("an-unresolved-row-is-settled-by-classify");
                    continue;
                }
                (_, protocol::RowSort::Protocol) => {
                    deferred.push((index, row));
                    continue;
                }
                // A `memory <kind>` row names a kind of the selected
                // protocol's memory models, and with no protocol selected
                // it names none.
                (StepSourceForm::Memory(_), _) if selection.is_some() => {
                    deferred.push((index, row));
                    continue;
                }
                (StepSourceForm::Memory(kind), _) => {
                    self.findings.unresolved(&kind.name, kind.span, None);
                    continue;
                }
                (StepSourceForm::Named { kind: None, name }, _) => name,
                (StepSourceForm::Named { kind: Some(_), .. }, _) => {
                    self.fault("a-keyworded-row-names-a-protocol");
                    continue;
                }
            };
            let Some((object, declaring, concrete)) =
                self.operation_named(source, &concrete_types, None)
            else {
                continue;
            };
            let display = format!(
                "{}::{}",
                types.object_type(declaring.clone()).map_or(
                    "",
                    filament_semantic_value::declaration::ObjectTypeDeclaration::name
                ),
                concrete.name()
            );
            if let Some(first) = first_rows.get(&(declaring.clone(), concrete.name().to_owned())) {
                self.findings.refuse(
                    row.span,
                    RefinementCause::Conflicting {
                        name: display,
                        first: *first,
                    },
                );
                continue;
            }
            first_rows.insert((declaring.clone(), concrete.name().to_owned()), row.span);
            let clause_operation = ClauseOperation {
                declaring: declaring.clone(),
                declaration: concrete.clone(),
            };
            let Some(key) = self.concrete_side.model.operation_key(&clause_operation) else {
                self.fault("concrete-operation-has-a-declaration-key");
                continue;
            };
            written.push(key.clone());
            let target = match &row.target {
                StepTargetForm::Stutter { .. } => Some((StepTarget::Stutter, Vec::new())),
                StepTargetForm::Any { .. } => Some((StepTarget::Any, Vec::new())),
                StepTargetForm::Node {
                    node, arguments, ..
                } => self
                    .node_target(row.span, node, arguments, (object, concrete), cx)
                    .map(|target| (target, Vec::new())),
                StepTargetForm::Apply {
                    operation,
                    arguments,
                    ..
                } => self.application(
                    row.span,
                    operation,
                    arguments,
                    (object, concrete),
                    &abstract_types,
                    cx,
                ),
            };
            // FSpec FR-375: the class is spelled by the object type the row
            // names, as the catalog spells its owner's operations.
            let Some(owner) = self
                .concrete_side
                .model
                .declaration_key(object.id.clone())
                .and_then(|owner| type_identity_segment(&owner.package, &owner.node))
            else {
                self.fault("concrete-object-has-alias-free-identity-segment");
                continue;
            };
            if let Some((target, open)) = target {
                // FR-146 "Claim extent": the receiver, result and parameter
                // types, each `_` argument's abstract parameter domain, and
                // the context population.
                let mut root_types = vec![ValueType::Reference(object.id.clone())];
                root_types.extend(concrete.result().cloned());
                root_types.extend(
                    concrete
                        .parameters()
                        .iter()
                        .map(|(_, value_type)| value_type.clone()),
                );
                root_types.extend(open);
                let context = super::state_clause::population_of(
                    std::slice::from_ref(self.concrete_side.model),
                    object.id.clone(),
                    types,
                );
                steps.push((
                    index,
                    StepRow {
                        class: StepClass::Operation(key.clone()),
                        target,
                        spelling: format!("{owner}::{}", concrete.name()),
                        roots: Some(RowRoots {
                            operation: (declaring, concrete.name().to_owned()),
                            types: root_types,
                            context,
                            name_span: source.span,
                        }),
                    },
                ));
            }
        }
        // Over a protocol subject an operation needs a row only where an
        // attempt of it has no node row, which coverage decides.
        if selection.is_none() {
            for object in &concrete_types {
                for operation in scope.operations().declared_by(object.id.clone()) {
                    if !first_rows.contains_key(&(object.id.clone(), operation.name().to_owned())) {
                        self.findings.refuse(
                            form.name.span,
                            RefinementCause::MissingRow {
                                class: RowClass::Step,
                                name: format!("{}::{}", object.name, operation.name()),
                            },
                        );
                    }
                }
            }
        }
        StepRows {
            operations: steps,
            written,
            protocol: selection.map(|selection| (selection, deferred)),
        }
    }

    /// The operation `name` (`Alias::Type::operation`) spells among the
    /// object types `types`, recording the refusal when there is none.
    fn operation_named<'t>(
        &mut self,
        name: &fsl_forms::NameForm,
        types: &'t [ObjectType],
        held_by: Option<&str>,
    ) -> Option<(
        &'t ObjectType,
        EffectiveId,
        &'a crate::model::operation::OperationDeclaration,
    )> {
        let scope = self.declarations.scope;
        let lookup = split_member(&name.name).and_then(|(type_name, member)| {
            let object = types.iter().find(|object| object.name == type_name)?;
            Some((
                object,
                scope
                    .operations()
                    .resolve(self.types(), object.id.clone(), member),
            ))
        });
        match lookup {
            Some((
                object,
                OperationLookup::Declared {
                    declaring,
                    operation,
                },
            )) => Some((object, declaring, operation)),
            Some((_, OperationLookup::Ambiguous(_))) => {
                self.findings.refuse(
                    name.span,
                    RefinementCause::Ambiguous {
                        name: name.name.clone(),
                    },
                );
                None
            }
            Some((_, OperationLookup::Missing)) | None => {
                self.findings.unresolved(&name.name, name.span, held_by);
                None
            }
        }
    }

    /// A step row whose right side is `node <A>::<protocol>::<node>(...)`
    /// (FR-147 "Step rows and observations").
    fn node_target(
        &mut self,
        row_span: Span,
        node: &fsl_forms::NameForm,
        arguments: &[ArgumentForm],
        (object, concrete): (&ObjectType, &crate::model::operation::OperationDeclaration),
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Option<StepTarget> {
        if !self.protocol_subject {
            // While the abstract side is a model subject, a right side
            // naming a protocol node is malformed.
            self.findings.malformed(&node.name, node.span);
            return None;
        }
        // A protocol subject that did not resolve reported why.
        let classes = self.protocol.as_ref()?;
        let named = match node.name.split("::").collect::<Vec<_>>()[..] {
            [alias, protocol, member]
                if alias == self.abstract_side.alias
                    && protocol == classes.protocol
                    && matches!(
                        classes.node(member),
                        Some(NodeClass::Bare(
                            ProtocolNodeKind::Attempt
                                | ProtocolNodeKind::Effect
                                | ProtocolNodeKind::Event
                                | ProtocolNodeKind::Commit
                                | ProtocolNodeKind::Send
                                | ProtocolNodeKind::Receive
                                | ProtocolNodeKind::Finish
                        ))
                    ) =>
            {
                AbstractStepClass::node(protocol, member)
            }
            _ => {
                self.findings.unresolved(&node.name, node.span, None);
                return None;
            }
        };
        if let Some((_, entry)) = self.internal.iter().find(|(class, _)| *class == named) {
            let conflict = RefinementCause::ListEntryConflict {
                class: named.spelling().to_owned(),
                entry: entry.clone(),
            };
            self.findings.refuse(row_span, conflict);
            return None;
        }
        let (protocol, member) = named.spelling().split_once("::")?;
        // FSpec FR-432 "The binder record of an abstract node".
        let record: Option<Vec<ValueType>> = classes.record(member).map(<[ValueType]>::to_vec);
        if let Some(record) = &record {
            if !arguments.is_empty() && arguments.len() != record.len() {
                self.findings.refuse(
                    node.span,
                    RefinementCause::NodeArgumentCount {
                        node: node.name.clone(),
                        expected: record.len(),
                        actual: arguments.len(),
                    },
                );
                return None;
            }
        }
        let mut parameters = vec![("self".to_owned(), ValueType::Reference(object.id.clone()))];
        parameters.extend(concrete.parameters().iter().cloned());
        let mut checked = Vec::new();
        let mut complete = true;
        for (position, argument) in arguments.iter().enumerate() {
            match argument {
                ArgumentForm::Open { .. } => checked.push(None),
                ArgumentForm::Expression(expression) => {
                    let context = RowContext {
                        parameters: parameters.clone(),
                        kind: filament_semantic_value::temporal::StateClauseKind::Postcondition,
                        operation: Some(concrete.name().to_owned()),
                        label: format!("step {}", concrete.name()),
                        range_agnostic: false,
                    };
                    let Some(row) = self.check_row_as(expression, None, context, cx) else {
                        complete = false;
                        continue;
                    };
                    let field = record.as_ref().and_then(|record| record.get(position));
                    if let Some(field) = field {
                        let actual = row.body().value_type();
                        if !conforms_lifted(self.types(), &self.lifting, actual, field) {
                            let cause = RefinementCause::NodeArgumentType {
                                node: node.name.clone(),
                                position,
                                expected: Box::new(field.clone()),
                                actual: Box::new(actual.clone()),
                            };
                            match expression.spans.at(&[]) {
                                Some(span) => self.findings.refuse(span, cause),
                                None => self.fault("row-expression-has-a-span"),
                            }
                            complete = false;
                            continue;
                        }
                    }
                    checked.push(Some(row));
                }
            }
        }
        // A list left out leaves every field of the record open.
        if arguments.is_empty() {
            checked.resize_with(record.map_or(0, |record| record.len()), || None);
        }
        complete.then(|| StepTarget::Node {
            protocol: protocol.to_owned(),
            node: member.to_owned(),
            arguments: checked,
        })
    }

    /// A step row whose right side applies an abstract operation.
    fn application(
        &mut self,
        row_span: Span,
        operation: &fsl_forms::NameForm,
        arguments: &[ArgumentForm],
        (object, concrete): (&ObjectType, &crate::model::operation::OperationDeclaration),
        abstract_types: &[ObjectType],
        cx: &mut CheckContext<'a, ClauseDeclarations<'a>>,
    ) -> Option<(StepTarget, Vec<ValueType>)> {
        let types = self.types();
        let (target_type, declaring, abstract_operation) =
            self.operation_named(operation, abstract_types, None)?;
        let parameters = abstract_operation.parameters();
        if arguments.len() != parameters.len() + 1 {
            self.findings.refuse(
                row_span,
                RefinementCause::Check(CheckCause::IllTyped(IllTypedCause::OperatorIneligible)),
            );
            return None;
        }
        if !self.maps_complete {
            return None;
        }
        let key = self.abstract_side.model.operation_key(&ClauseOperation {
            declaring,
            declaration: abstract_operation.clone(),
        });
        let Some(key) = key.cloned() else {
            self.fault("abstract-operation-has-a-declaration-key");
            return None;
        };
        let mut context_parameters =
            vec![("self".to_owned(), ValueType::Reference(object.id.clone()))];
        context_parameters.extend(concrete.parameters().iter().cloned());
        let context = |parameters: &Vec<(String, ValueType)>| RowContext {
            parameters: parameters.clone(),
            kind: filament_semantic_value::temporal::StateClauseKind::Postcondition,
            operation: Some(concrete.name().to_owned()),
            label: format!("step {}", concrete.name()),
            range_agnostic: false,
        };
        let mut complete = true;
        let receiver_type = ValueType::Reference(target_type.id.clone());
        let receiver = match &arguments[0] {
            ArgumentForm::Expression(expression) => {
                self.check_row(expression, &receiver_type, context(&context_parameters), cx)
            }
            ArgumentForm::Open { .. } => None,
        };
        complete &= receiver.is_some();
        let mut checked = Vec::new();
        let mut open = Vec::new();
        for (argument, (name, declared)) in arguments[1..].iter().zip(parameters) {
            match argument {
                ArgumentForm::Open { .. } => {
                    checked.push(None);
                    open.push(lift(&self.lifting, declared));
                }
                ArgumentForm::Expression(expression) => {
                    // FSpec FR-154-AC-31: a constant argument to a parameter
                    // typed by a bounded model alias satisfies its bounds.
                    let bounds = self
                        .declarations
                        .scope
                        .parameter_bounds(&format!("{}/{name}", key.node))
                        .to_vec();
                    match self.check_row_with(
                        expression,
                        Some(declared),
                        &bounds,
                        context(&context_parameters),
                        cx,
                    ) {
                        Some(row) => checked.push(Some(row)),
                        None => complete = false,
                    }
                }
            }
        }
        let binds_result = match (concrete.result(), abstract_operation.result()) {
            (Some(actual), Some(required))
                if conforms_lifted(types, &self.lifting, actual, required) =>
            {
                true
            }
            (Some(_), Some(_)) => {
                self.findings.refuse(
                    row_span,
                    RefinementCause::Check(CheckCause::IllTyped(IllTypedCause::TypeMismatch)),
                );
                complete = false;
                false
            }
            _ => false,
        };
        let receiver = receiver?;
        complete.then_some((
            StepTarget::Abstract {
                operation: key,
                target_type: target_type.key.clone(),
                receiver: Box::new(receiver),
                arguments: checked,
                binds_result,
            },
            open,
        ))
    }

    /// FR-137: the rows of `side`, each constraint once, in source order.
    fn fairness(&mut self, form: &RefinementForm, side: FairnessSide) -> Vec<RefinementFairness> {
        let scope = self.declarations.scope;
        let abstract_types = {
            let found = self.abstract_side.object_types(self.types());
            self.or_fault(found)
        };
        let concrete_types = {
            let found = self.concrete_side.object_types(self.types());
            self.or_fault(found)
        };
        let (own_types, other_types, other_alias) = match side {
            FairnessSide::Assume => (&concrete_types, &abstract_types, self.abstract_side.alias),
            FairnessSide::Ensure => (&abstract_types, &concrete_types, self.concrete_side.alias),
        };
        let mut set: Vec<(RefinementFairness, Span)> = Vec::new();
        for row in &form.rows {
            let RefinementRowForm::Fairness(row) = row else {
                continue;
            };
            if row.side != side {
                continue;
            }
            let written: &FairnessConstraintForm = &row.constraint;
            let resolve = |types: &[ObjectType]| {
                let (type_name, member) = split_member(&written.operation.name)?;
                let object = types.iter().find(|object| object.name == type_name)?;
                match scope
                    .operations()
                    .resolve(self.types(), object.id.clone(), member)
                {
                    OperationLookup::Declared {
                        declaring,
                        operation,
                    } => Some(FairnessOperation::new(
                        declaring,
                        operation.name().to_owned(),
                    )),
                    OperationLookup::Missing | OperationLookup::Ambiguous(_) => None,
                }
            };
            let Some(operation) = resolve(own_types) else {
                let held_by = resolve(other_types).map(|_| other_alias);
                self.findings
                    .unresolved(&written.operation.name, written.operation.span, held_by);
                continue;
            };
            // A refinement row writes its kind (S1 refuses a kindless row,
            // FSpec FR-375); an unwritten granularity reads as `whole`.
            let Some(kind) = written.kind else {
                self.fault("a-refinement-fairness-row-writes-its-kind");
                continue;
            };
            let constraint = FairnessConstraint::new(
                kind,
                operation,
                written.granularity.unwrap_or(FairnessGranularity::Whole),
            );
            // FR-137: two rows of one set with one kind, operation and
            // granularity conflict; neither is dropped.
            let member = RefinementFairness::Authored(constraint);
            if let Some((_, first)) = set.iter().find(|(earlier, _)| *earlier == member) {
                self.findings.refuse(
                    written.span,
                    RefinementCause::Conflicting {
                        name: written.operation.name.clone(),
                        first: *first,
                    },
                );
                continue;
            }
            set.push((member, written.span));
        }
        set.into_iter().map(|(constraint, _)| constraint).collect()
    }
}

/// How a row expression is typed: its parameters, the clause kind it reads
/// as and the concrete operation whose arguments it may name.
struct RowContext {
    parameters: Vec<(String, ValueType)>,
    kind: filament_semantic_value::temporal::StateClauseKind,
    operation: Option<String>,
    /// The row, as a refusal names it: `Type.field` or `step operation`.
    label: String,
    /// Whether the row's type conforms to the type it defines when only the
    /// native types are compared and not the integer ranges, which are left
    /// to run time: a history update (FR-138), whose value is computed and
    /// not a literal.
    range_agnostic: bool,
}

fn refuse_with(location: &Location, cause: CheckCause) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(cause),
    }
}

/// The population-size-dependent bounds of a row `body` used as `required`,
/// a lifted type (FR-139): empty when the row's type already conforms. S3
/// checks every typing rule that does not depend on the universe size `n` and
/// records the bound that does. `Err(None)` is a mismatch that holds whatever
/// `n` is; `Err(Some(_))` is a row whose bound depends on `n` through a form S3
/// does not read yet.
fn population_uses(
    types: &TypeEnvironment,
    body: &CheckedBody,
    required: &ValueType,
    (label, scope): (&str, &PopulationScope),
    span: Span,
) -> Result<Vec<PopulationUse>, Option<CheckCause>> {
    let root = body.root();
    if conforms(types, root.value_type(), required) {
        return Ok(Vec::new());
    }
    let reads_population = root
        .descendants()
        .iter()
        .any(|node| matches!(node.kind(), NodeKind::PopulationObjects { .. }));
    if !reads_population {
        return Err(None);
    }
    let source_population = |node: CheckedNode<'_>| {
        let mut node = node;
        loop {
            match node.kind() {
                NodeKind::PopulationObjects { population } => return Some(population.clone()),
                NodeKind::Query {
                    visit: Visit::Filter,
                    source,
                    ..
                } => node = node.at(*source),
                _ => return None,
            }
        }
    };
    let population_query = |query: CheckedNode<'_>| {
        let (key, value) = match query.kind() {
            NodeKind::Query {
                visit: Visit::Count,
                source,
                ..
            } => (
                source_population(query.at(*source))?,
                PopulationValue::Count,
            ),
            NodeKind::Query {
                visit: Visit::Sum,
                source,
                body: summand,
                ..
            } => {
                let summand = query.at(*summand);
                let range = static_integer_range((summand.kind(), summand.value_type()), &|id| {
                    let found = body.node(id);
                    Some((found.kind(), found.value_type()))
                })
                .and_then(|(lower, upper)| IntegerInterval::new(lower, upper).ok())?;
                (
                    source_population(query.at(*source))?,
                    PopulationValue::Sum { summand: range },
                )
            }
            _ => return None,
        };
        Some((key, value))
    };
    let (key, value) = match root.kind() {
        NodeKind::PopulationObjects { population } => {
            (population.clone(), PopulationValue::Objects)
        }
        NodeKind::Query {
            visit: Visit::Count,
            source,
            ..
        } => match source_population(root.at(*source)) {
            Some(key) => (key, PopulationValue::Count),
            None => return Err(Some(depends_on_size())),
        },
        NodeKind::Query {
            visit: Visit::Sum,
            source,
            body: summand,
            ..
        } => {
            let summand = root.at(*summand);
            let range = static_integer_range((summand.kind(), summand.value_type()), &|id| {
                let found = body.node(id);
                Some((found.kind(), found.value_type()))
            })
            .and_then(|(lower, upper)| IntegerInterval::new(lower, upper).ok());
            match (source_population(root.at(*source)), range) {
                (Some(key), Some(summand)) => (key, PopulationValue::Sum { summand }),
                // An unbounded summand gives an unbounded sum, whatever `n`
                // is.
                (Some(_), None) => return Err(None),
                (None, _) => return Err(Some(depends_on_size())),
            }
        }
        _ => {
            if let NodeKind::Arithmetic(Arithmetic::Add, left, right) = root.kind() {
                let zero = |node: CheckedNode<'_>| {
                    static_integer_range((node.kind(), node.value_type()), &|id| {
                        let found = body.node(id);
                        Some((found.kind(), found.value_type()))
                    }) == Some((Integer::zero(), Integer::zero()))
                };
                let query = if zero(root.at(*right)) {
                    population_query(root.at(*left))
                } else {
                    None
                }
                .or_else(|| {
                    if zero(root.at(*left)) {
                        population_query(root.at(*right))
                    } else {
                        None
                    }
                });
                if let Some((key, value)) = query {
                    (key, value)
                } else {
                    return if relaxed_conforms(types, root.value_type(), required) {
                        Err(Some(depends_on_size()))
                    } else {
                        Err(None)
                    };
                }
            } else {
                return if relaxed_conforms(types, root.value_type(), required) {
                    Err(Some(depends_on_size()))
                } else {
                    Err(None)
                };
            }
        }
    };
    let Some(population) = scope.populations.iter().find(|found| found.key == key) else {
        return Err(None);
    };
    let used = PopulationUse {
        row: label.to_owned(),
        span,
        population: population.name.clone(),
        key,
        member: population.member.clone(),
        value,
        required: required.clone(),
    };
    // The part of the check that does not depend on `n`: the value's kind
    // and its bounds that hold for every `n`.
    let independent = match (&used.value, required) {
        (PopulationValue::Objects, ValueType::Collection(collection)) => {
            collection.kind() == CollectionKind::Set
                && matches!(collection.element(), ValueType::Reference(member) if *member == used.member)
                // `n` may be 0, so a minimum above 0 is never met.
                && collection.bound().is_none_or(|bound| bound.minimum() == 0)
        }
        (PopulationValue::Count | PopulationValue::Sum { .. }, ValueType::Integer) => true,
        (PopulationValue::Count | PopulationValue::Sum { .. }, ValueType::Int(_)) => {
            // The exact interval depends on the admitted universe size. A
            // `where` may select no object, so sums include zero; defer all
            // bounded-integer compatibility to subject admission.
            true
        }
        _ => false,
    };
    if independent {
        Ok(vec![used])
    } else {
        Err(None)
    }
}

fn depends_on_size() -> CheckCause {
    CheckCause::PopulationFormNotChecked {
        what: "a bound that depends on a population's size, through a form other than the row's whole value",
    }
}

/// Whether `actual` would fit `required` if the integer and collection
/// bounds were ignored: the shape of a row that only a universe size can
/// settle.
fn relaxed_conforms(types: &TypeEnvironment, actual: &ValueType, required: &ValueType) -> bool {
    let (mut actual, mut required) = (actual, required);
    loop {
        match (actual, required) {
            (ValueType::Integer | ValueType::Int(_), ValueType::Integer | ValueType::Int(_)) => {
                return true;
            }
            (ValueType::Collection(inner_actual), ValueType::Collection(inner_required)) => {
                if inner_actual.kind() != inner_required.kind() {
                    return false;
                }
                actual = inner_actual.element();
                required = inner_required.element();
            }
            (ValueType::Option(inner_actual), ValueType::Option(inner_required)) => {
                actual = inner_actual;
                required = inner_required;
            }
            _ => return conforms(types, actual, required),
        }
    }
}

/// The refusal for a `refinement` declaration that checks but that no S4
/// emission writes yet (FR-135): refused rather than compiled with an
/// identity equal to the same package without it.
pub(crate) fn not_emitted(name: String, span: Span) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: Location::root(Origin::Expression),
        cause: Box::new(CheckCause::RefinementNotEmitted { name, span }),
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::{
        CollectionKind, CollectionType, Identifier, NodeKey, OriginalDeclarationKey, PathSegment,
        Presence,
    };
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, ObjectTypeDeclaration,
    };
    use ix_trace_rs::trace;

    use super::*;

    fn node(index: u8) -> NodeKey {
        NodeKey::new("test", vec![PathSegment::Text(format!("Node{index}"))], 0)
            .expect("a valid structural key")
    }

    fn effective(index: u8) -> EffectiveId {
        EffectiveId::new(
            None,
            OriginalDeclarationKey::new("test", format!("Node{index}")),
        )
    }

    /// Dependency-reference terms retain the dependency identity in the V2 leaf.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-36")]
    #[test]
    fn dependency_reference_term_preserves_declared_identity() {
        let key = node(7);
        let term = leaf_checked_term(&crate::check::node_key::LeafTerm::DependencyReference {
            node: crate::check::node_key::NodeRef::Admitted(key.clone()),
        })
        .expect("an admitted dependency node has a checked wire term");

        let filament_contract_model::CheckedTerm::DependencyReference { package, node } = term
        else {
            panic!("dependency references must retain their wire variant");
        };
        assert_eq!(package.as_ref(), key.package());
        assert_eq!(
            node,
            crate::check::wire_id::declared_id(&key).expect("declared key")
        );
    }

    /// FR-359: a record conforms to the record it specializes and to no
    /// other; a parent does not conform to its child, and a collection of the
    /// child is not a collection of the parent, and an option of the child is not
    /// an option of the parent (FR-359).
    #[trace("TC-541")]
    #[test]
    fn a_record_conforms_to_its_ancestor_only() {
        let [money, taxed, fee] = [1, 2, 3].map(node);
        let record = |key, name: &str, supertypes: Vec<NodeKey>| {
            CompositeDeclaration::new(
                key,
                name,
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "amount",
                    ValueType::Integer,
                    Presence::Required,
                )]),
            )
            .with_supertypes(supertypes)
        };
        let types = TypeEnvironment::new(
            [
                record(money.clone(), "Money", vec![]),
                record(taxed.clone(), "TaxedMoney", vec![money.clone()]),
                record(fee.clone(), "Fee", vec![]),
            ],
            [],
        )
        .expect("the records admit");
        let record = |key: &NodeKey| ValueType::Composite(key.clone());
        assert!(conforms(&types, &record(&taxed), &record(&money)));
        assert!(conforms(&types, &record(&money), &record(&money)));
        assert!(!conforms(&types, &record(&money), &record(&taxed)));
        assert!(!conforms(&types, &record(&fee), &record(&money)));
        let sequence_of = |element| {
            ValueType::collection(CollectionType::new(CollectionKind::Sequence, element, None))
        };
        assert!(!conforms(
            &types,
            &sequence_of(record(&taxed)),
            &sequence_of(record(&money))
        ));
        assert!(!conforms(
            &types,
            &ValueType::option(record(&taxed)),
            &ValueType::option(record(&money))
        ));
        assert!(conforms(
            &types,
            &ValueType::option(record(&money)),
            &ValueType::option(record(&money))
        ));
    }
    fn reference(byte: u8) -> ValueType {
        ValueType::Reference(effective(byte))
    }

    fn map_of(values: ValueType, bound: Option<filament_exact::CardinalityBound>) -> ValueType {
        ValueType::Map(std::sync::Arc::new(
            filament_exact::MapType::new(ValueType::String, values, bound).expect("a leaf key"),
        ))
    }

    /// ADR-020 RM-3: the object map lifts a reference at any depth in a map's
    /// keys and values, and the map keeps its bound; a bounded quantity is
    /// unchanged.
    #[test]
    fn lifting_reaches_a_reference_inside_a_map_value() {
        let abstract_type = effective(1);
        let concrete = effective(2);
        let lifting = BTreeMap::from([(abstract_type, concrete)]);
        let bound = filament_exact::CardinalityBound::new(1, 3).expect("a bound");
        assert_eq!(
            lift(&lifting, &map_of(reference(1), Some(bound))),
            map_of(reference(2), Some(bound))
        );
        assert_eq!(
            lift(&lifting, &map_of(map_of(reference(1), None), None)),
            map_of(map_of(reference(2), None), None)
        );
        assert_eq!(
            lift(&lifting, &map_of(ValueType::Boolean, None)),
            map_of(ValueType::Boolean, None)
        );
        let keyed = |key, values| {
            ValueType::Map(std::sync::Arc::new(
                filament_exact::MapType::new(key, values, None).expect("a leaf key"),
            ))
        };
        assert_eq!(
            lift(&lifting, &keyed(reference(1), reference(1))),
            keyed(reference(2), reference(2))
        );
    }

    /// FR-135-AC-13..19: structural pairs lift nested references by field
    /// name, tuple position, or active union tag, and reject each mismatch.
    #[trace(
        "TC-540",
        "FR-135-AC-13",
        "FR-135-AC-14",
        "FR-135-AC-15",
        "FR-135-AC-16",
        "FR-135-AC-17",
        "FR-135-AC-18",
        "FR-135-AC-19"
    )]
    #[test]
    fn lifted_composites_pair_components_by_their_declared_structure() {
        let [record_actual, record_required, record_mismatch, tuple_actual, tuple_required, tuple_mismatch, union_actual, union_required, union_mismatch, parcel_actual, parcel_required] =
            (1..=11)
                .map(node)
                .collect::<Vec<_>>()
                .try_into()
                .expect("eleven keys");
        let abstract_type = effective(1);
        let concrete_type = effective(2);
        let lifting = BTreeMap::from([(abstract_type, concrete_type)]);
        let reference = |target| ValueType::Reference(target);
        let record = |key, field: &str, target| {
            CompositeDeclaration::new(
                key,
                "Box",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    field,
                    reference(target),
                    Presence::Required,
                )]),
            )
        };
        let tuple = |key, positions| {
            CompositeDeclaration::new(key, "Pair", CompositeShape::Tuple(positions))
        };
        let union = |key, tag: &str, target| {
            CompositeDeclaration::new(
                key,
                "Holder",
                CompositeShape::Union(vec![
                    filament_semantic_value::declaration::UnionMemberDeclaration::resolved(
                        Identifier::new(tag).expect("a union tag"),
                        vec![reference(target)],
                    ),
                ]),
            )
        };
        let parcel = |key, target| {
            let owners = ValueType::collection(CollectionType::new(
                CollectionKind::Sequence,
                ValueType::option(reference(target)),
                None,
            ));
            CompositeDeclaration::new(
                key,
                "Parcel",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "owners",
                    owners,
                    Presence::Required,
                )]),
            )
        };
        let types = TypeEnvironment::new(
            [
                record(record_actual.clone(), "target", effective(2)),
                record(record_required.clone(), "target", effective(1)),
                record(record_mismatch.clone(), "link", effective(2)),
                tuple(
                    tuple_actual.clone(),
                    vec![reference(effective(2)), ValueType::Boolean],
                ),
                tuple(
                    tuple_required.clone(),
                    vec![reference(effective(1)), ValueType::Boolean],
                ),
                tuple(
                    tuple_mismatch.clone(),
                    vec![
                        reference(effective(2)),
                        ValueType::Boolean,
                        ValueType::Boolean,
                    ],
                ),
                union(union_actual.clone(), "Has", effective(2)),
                union(union_required.clone(), "Has", effective(1)),
                union(union_mismatch.clone(), "Points", effective(2)),
                parcel(parcel_actual.clone(), effective(2)),
                parcel(parcel_required.clone(), effective(1)),
            ],
            [
                ObjectTypeDeclaration::new(effective(1), "Queue", vec![]),
                ObjectTypeDeclaration::new(effective(2), "Ring", vec![]),
            ],
        )
        .expect("the composite declarations admit");
        let composite = |key| ValueType::Composite(key);

        assert!(conforms_lifted(
            &types,
            &lifting,
            &composite(record_actual),
            &composite(record_required.clone()),
        ));
        assert!(!conforms_lifted(
            &types,
            &lifting,
            &composite(record_mismatch),
            &composite(record_required.clone()),
        ));
        assert!(conforms_lifted(
            &types,
            &lifting,
            &composite(tuple_actual),
            &composite(tuple_required.clone()),
        ));
        assert!(!conforms_lifted(
            &types,
            &lifting,
            &composite(tuple_mismatch),
            &composite(tuple_required.clone()),
        ));
        assert!(conforms_lifted(
            &types,
            &lifting,
            &composite(union_actual),
            &composite(union_required.clone()),
        ));
        assert!(!conforms_lifted(
            &types,
            &lifting,
            &composite(union_mismatch),
            &composite(union_required.clone()),
        ));
        assert!(conforms_lifted(
            &types,
            &lifting,
            &composite(parcel_actual),
            &composite(parcel_required),
        ));
    }

    /// A recursive record pairs through its own recursion and still fails at a
    /// component declared after the recursive one.
    #[test]
    fn a_recursive_composite_pairs_through_its_own_cycle() {
        let [actual, required, shared, extra] = [1, 2, 3, 4].map(node);
        let chain = |key: &NodeKey, owner: u8, last: ValueType| {
            CompositeDeclaration::new(
                key.clone(),
                "Chain",
                CompositeShape::Record(vec![
                    FieldDeclaration::new(
                        "next",
                        ValueType::Composite(key.clone()),
                        Presence::Optional,
                    ),
                    FieldDeclaration::new(
                        "owner",
                        ValueType::Reference(effective(owner)),
                        Presence::Required,
                    ),
                    FieldDeclaration::new("last", last, Presence::Required),
                ]),
            )
        };
        let types = TypeEnvironment::new(
            [
                chain(&actual, 2, ValueType::Boolean),
                chain(&required, 1, ValueType::Boolean),
                chain(&shared, 3, ValueType::Boolean),
                chain(&extra, 2, ValueType::Integer),
            ],
            [
                ObjectTypeDeclaration::new(effective(1), "Queue", vec![]),
                ObjectTypeDeclaration::new(effective(2), "Ring", vec![]),
                ObjectTypeDeclaration::new(effective(3), "Ghost", vec![]),
            ],
        )
        .expect("the recursive records admit");
        let lifting = BTreeMap::from([(effective(1), effective(2))]);
        let mismatch = |actual: &NodeKey, required: &NodeKey| {
            lifted_mismatch(
                &types,
                &lifting,
                &ValueType::Composite(actual.clone()),
                &ValueType::Composite(required.clone()),
            )
        };

        assert_eq!(mismatch(&actual, &required), None);
        assert_eq!(mismatch(&extra, &required), Some("last".to_owned()));
        assert_eq!(mismatch(&shared, &shared), Some("owner".to_owned()));
    }
}

/// FR-356-AC-9, FR-356-AC-11, TC-902: the type walks of the refinement check
/// keep the native stack constant. The old recursive bodies stay here as the
/// oracles.
#[cfg(test)]
mod stack_safe {
    use filament_exact::{
        CardinalityBound, CollectionKind, CollectionType, EffectiveId, Identifier, MapType,
        NodeKey, OriginalDeclarationKey, PathSegment, Presence,
    };
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
        UnionMemberDeclaration,
    };
    use ix_trace_rs::trace;
    use std::collections::{BTreeMap, BTreeSet};

    use super::*;
    use crate::small_stack::on_small_stack;

    const DEPTH: usize = 100_000;

    fn node(index: u8) -> NodeKey {
        NodeKey::new("test", vec![PathSegment::Text(format!("Node{index}"))], 0)
            .expect("a valid structural key")
    }

    fn object(index: u8) -> EffectiveId {
        EffectiveId::new(
            None,
            OriginalDeclarationKey::new("test", format!("Object{index}")),
        )
    }

    fn reference(index: u8) -> ValueType {
        ValueType::Reference(object(index))
    }

    fn composite(index: u8) -> ValueType {
        ValueType::Composite(node(index))
    }

    fn field(name: &str, value_type: ValueType, presence: Presence) -> FieldDeclaration {
        FieldDeclaration::new(name, value_type, presence)
    }

    fn sequence(element: ValueType) -> ValueType {
        ValueType::collection(CollectionType::new(CollectionKind::Sequence, element, None))
    }

    fn map(key: ValueType, values: ValueType) -> ValueType {
        ValueType::Map(std::sync::Arc::new(
            MapType::new(key, values, None).expect("a leaf key"),
        ))
    }

    /// `wrapper` around `inner`: an option, a sequence, a set, a bounded
    /// sequence, a text-keyed map, a reference-keyed map, a composite-keyed
    /// map, a bounded map.
    fn wrap(wrapper: usize, inner: ValueType) -> ValueType {
        let bound = Some(CardinalityBound::new(1, 3).expect("a bound"));
        match wrapper {
            0 => ValueType::option(inner),
            1 => sequence(inner),
            2 => ValueType::collection(CollectionType::new(CollectionKind::Set, inner, None)),
            3 => ValueType::collection(CollectionType::new(CollectionKind::Sequence, inner, bound)),
            4 => map(ValueType::String, inner),
            5 => map(reference(1), inner),
            6 => map(composite(1), inner),
            _ => ValueType::Map(std::sync::Arc::new(
                MapType::new(ValueType::String, inner, bound).expect("a leaf key"),
            )),
        }
    }

    /// The declarations the pairing walks over: records that differ by a
    /// field type, a name, a presence or an extra field, tuples, unions, a
    /// record and tuple nesting them, and two recursive records.
    fn environment() -> TypeEnvironment {
        let record = |key: u8, fields: Vec<FieldDeclaration>| {
            CompositeDeclaration::new(node(key), format!("R{key}"), CompositeShape::Record(fields))
        };
        let tuple = |key: u8, positions: Vec<ValueType>| {
            CompositeDeclaration::new(
                node(key),
                format!("T{key}"),
                CompositeShape::Tuple(positions),
            )
        };
        let union = |key: u8, members: Vec<(&str, Vec<ValueType>)>| {
            CompositeDeclaration::new(
                node(key),
                format!("U{key}"),
                CompositeShape::Union(
                    members
                        .into_iter()
                        .map(|(tag, positions)| {
                            UnionMemberDeclaration::resolved(
                                Identifier::new(tag).expect("a tag"),
                                positions,
                            )
                        })
                        .collect(),
                ),
            )
        };
        let required = Presence::Required;
        TypeEnvironment::new(
            [
                record(
                    1,
                    vec![
                        field("x", ValueType::Integer, required),
                        field("y", reference(2), required),
                    ],
                ),
                record(
                    2,
                    vec![
                        field("x", ValueType::Integer, required),
                        field("y", reference(1), required),
                    ],
                ),
                record(
                    3,
                    vec![
                        field("x", ValueType::Integer, required),
                        field("y", reference(2), required),
                        field("z", ValueType::Integer, required),
                    ],
                ),
                record(
                    4,
                    vec![
                        field("x", ValueType::Integer, Presence::Optional),
                        field("y", reference(2), required),
                    ],
                ),
                record(
                    5,
                    vec![
                        field("x", ValueType::String, required),
                        field("y", reference(2), required),
                    ],
                ),
                tuple(6, vec![ValueType::Integer, reference(2)]),
                tuple(7, vec![reference(1), ValueType::Integer]),
                tuple(8, vec![ValueType::Integer]),
                union(9, vec![("a", vec![ValueType::Integer]), ("b", vec![])]),
                union(
                    10,
                    vec![("a", vec![ValueType::Integer, ValueType::Integer])],
                ),
                union(11, vec![("a", vec![ValueType::Integer]), ("c", vec![])]),
                union(12, vec![("a", vec![reference(2)])]),
                union(13, vec![("a", vec![reference(1)])]),
                record(
                    14,
                    vec![
                        field("a", sequence(composite(1)), required),
                        field("b", map(ValueType::String, composite(6)), required),
                    ],
                ),
                record(
                    15,
                    vec![
                        field("a", sequence(composite(2)), required),
                        field("b", map(ValueType::String, composite(7)), required),
                    ],
                ),
                record(
                    16,
                    vec![
                        field("next", ValueType::option(composite(16)), required),
                        field("y", reference(2), required),
                    ],
                ),
                record(
                    17,
                    vec![
                        field("next", ValueType::option(composite(17)), required),
                        field("y", reference(1), required),
                    ],
                ),
            ],
            [
                filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                    object(1),
                    "Queue",
                    vec![],
                ),
                filament_semantic_value::declaration::ObjectTypeDeclaration::new(
                    object(2),
                    "Ring",
                    vec![],
                ),
            ],
        )
        .expect("the declarations admit")
    }

    fn lifting() -> BTreeMap<EffectiveId, EffectiveId> {
        BTreeMap::from([(object(1), object(2))])
    }

    /// Every leaf, and each wrapper around each leaf.
    fn types() -> Vec<ValueType> {
        let mut leaves = vec![
            ValueType::Integer,
            ValueType::String,
            ValueType::Boolean,
            reference(1),
            reference(2),
        ];
        leaves.extend((1..=17).map(composite));
        let wrapped: Vec<ValueType> = leaves
            .iter()
            .flat_map(|leaf| (0..8).map(move |wrapper| wrap(wrapper, leaf.clone())))
            .collect();
        leaves.extend(wrapped);
        leaves
    }

    /// The types and one more wrapper around each of them.
    fn deeper_types() -> Vec<ValueType> {
        let base = types();
        let more: Vec<ValueType> = base
            .iter()
            .flat_map(|inner| (0..8).map(move |wrapper| wrap(wrapper, inner.clone())))
            .collect();
        let mut all = base;
        all.extend(more);
        all
    }

    /// A chain of `levels` wrappers (option, sequence, text-keyed map in
    /// turn) around `base`, and the path text each level adds.
    fn chain(base: ValueType, levels: usize) -> (ValueType, String) {
        let mut deep = base;
        let mut parts = Vec::with_capacity(levels);
        for level in 0..levels {
            let wrapper = [0, 1, 4][level % 3];
            deep = wrap(wrapper, deep);
            parts.push(["", "[0]", "[value]"][level % 3]);
        }
        (deep, parts.iter().rev().copied().collect())
    }

    impl LiftedPairing<'_> {
        /// [`lifted_mismatch`] at one position. A reference supplies an abstract
        /// one only through the object row that maps it, even when both sides
        /// share the object type.
        fn mismatch_recursive(
            &mut self,
            actual: &ValueType,
            required: &ValueType,
        ) -> Option<String> {
            match (actual, required) {
                (ValueType::Reference(actual), ValueType::Reference(required)) => (!self
                    .lifting
                    .get(required)
                    .is_some_and(|mapped| self.types.conforms(actual.clone(), mapped.clone())))
                .then(String::new),
                (ValueType::Option(actual), ValueType::Option(required)) => {
                    self.mismatch_recursive(actual, required)
                }
                (ValueType::Collection(actual), ValueType::Collection(required)) => {
                    if actual.kind() != required.kind() || actual.bound() != required.bound() {
                        return Some("[0]".to_owned());
                    }
                    self.mismatch_recursive(actual.element(), required.element())
                        .map(|rest| component_path("[0]", &rest))
                }
                (ValueType::Map(actual), ValueType::Map(required)) => {
                    if actual.bound() != required.bound() {
                        return Some("[key]".to_owned());
                    }
                    if let Some(rest) = self.mismatch_recursive(actual.key(), required.key()) {
                        return Some(component_path("[key]", &rest));
                    }
                    self.mismatch_recursive(actual.values(), required.values())
                        .map(|rest| component_path("[value]", &rest))
                }
                (ValueType::Composite(actual), ValueType::Composite(required)) => {
                    self.composite_mismatch_recursive(actual, required)
                }
                _ => (!conforms(self.types, actual, required)).then(String::new),
            }
        }

        /// Composite declarations pair by their declared structure, because the
        /// abstract and concrete sides have separate keys. A declaration both
        /// sides share is walked too: its references still need object rows.
        fn composite_mismatch_recursive(
            &mut self,
            actual: &NodeKey,
            required: &NodeKey,
        ) -> Option<String> {
            if !self.paired.insert((actual.clone(), required.clone())) {
                return None;
            }
            let types = self.types;
            let (Some(actual), Some(required)) = (
                types.composite(actual.clone()),
                types.composite(required.clone()),
            ) else {
                return Some(String::new());
            };
            match (actual.shape(), required.shape()) {
                (CompositeShape::Record(actual), CompositeShape::Record(required)) => {
                    for field in required {
                        let Some(paired) =
                            actual.iter().find(|paired| paired.name() == field.name())
                        else {
                            return Some(field.name().to_owned());
                        };
                        if paired.presence() != field.presence() {
                            return Some(field.name().to_owned());
                        }
                        if let Some(rest) =
                            self.mismatch_recursive(paired.value_type(), field.value_type())
                        {
                            return Some(component_path(field.name(), &rest));
                        }
                    }
                    actual
                        .iter()
                        .find(|field| {
                            !required
                                .iter()
                                .any(|required| required.name() == field.name())
                        })
                        .map(|field| field.name().to_owned())
                }
                (CompositeShape::Tuple(actual), CompositeShape::Tuple(required)) => {
                    for (index, (paired, position)) in actual.iter().zip(required).enumerate() {
                        if let Some(rest) = self.mismatch_recursive(paired, position) {
                            return Some(component_path(&format!("[{index}]"), &rest));
                        }
                    }
                    (actual.len() != required.len())
                        .then(|| format!("[{}]", actual.len().min(required.len())))
                }
                (CompositeShape::Union(actual), CompositeShape::Union(required)) => {
                    for member in required {
                        let Some(paired) = actual
                            .iter()
                            .find(|paired| paired.identifier() == member.identifier())
                        else {
                            return Some("variant".to_owned());
                        };
                        if paired.positions().len() != member.positions().len() {
                            return Some("variant".to_owned());
                        }
                        let positions = paired.positions().iter().zip(member.positions());
                        for (index, (paired, position)) in positions.enumerate() {
                            if let Some(rest) = self.mismatch_recursive(paired, position) {
                                return Some(component_path(&format!("variant[{index}]"), &rest));
                            }
                        }
                    }
                    (actual.len() != required.len()).then(|| "variant".to_owned())
                }
                _ => Some(String::new()),
            }
        }
    }

    fn requires_composite_pairing_recursive(value_type: &ValueType) -> bool {
        match value_type {
            ValueType::Composite(_) => true,
            ValueType::Option(payload) => requires_composite_pairing_recursive(payload),
            ValueType::Collection(collection) => {
                requires_composite_pairing_recursive(collection.element())
            }
            ValueType::Map(map) => {
                requires_composite_pairing_recursive(map.key())
                    || requires_composite_pairing_recursive(map.values())
            }
            _ => false,
        }
    }

    /// Whether an object row maps every reference `value_type` holds outside a
    /// composite; [`lifted_mismatch`] checks those inside one.
    fn references_mapped_recursive(
        lifting: &BTreeMap<EffectiveId, EffectiveId>,
        value_type: &ValueType,
    ) -> bool {
        match value_type {
            ValueType::Reference(object) => lifting.contains_key(object),
            ValueType::Option(payload) => references_mapped_recursive(lifting, payload),
            ValueType::Collection(collection) => {
                references_mapped_recursive(lifting, collection.element())
            }
            ValueType::Map(map) => {
                references_mapped_recursive(lifting, map.key())
                    && references_mapped_recursive(lifting, map.values())
            }
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Enum(_)
            | ValueType::Composite(_)
            | ValueType::ClockReference
            | ValueType::Population(_) => true,
        }
    }

    /// `value_type` with each reference to an abstract object type that an
    /// object row maps replaced by a reference to the concrete type it is mapped
    /// from (ADR-020 RM-3 reference lifting).
    fn lift_recursive(
        lifting: &BTreeMap<EffectiveId, EffectiveId>,
        value_type: &ValueType,
    ) -> ValueType {
        match value_type {
            ValueType::Reference(object) => {
                ValueType::Reference(lifting.get(object).unwrap_or(object).clone())
            }
            ValueType::Option(payload) => ValueType::option(lift_recursive(lifting, payload)),
            ValueType::Collection(collection) => {
                ValueType::collection(filament_exact::CollectionType::new(
                    collection.kind(),
                    lift_recursive(lifting, collection.element()),
                    collection.bound(),
                ))
            }
            ValueType::Map(map) => ValueType::Map(std::sync::Arc::new(
                filament_exact::MapType::new(
                    lift_recursive(lifting, map.key()),
                    lift_recursive(lifting, map.values()),
                    map.bound(),
                )
                .expect("a built map key is a leaf"),
            )),
            other @ (ValueType::Boolean
            | ValueType::Integer
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Enum(_)
            | ValueType::Composite(_)
            | ValueType::ClockReference
            | ValueType::Population(_)) => other.clone(),
        }
    }

    fn relaxed_conforms_recursive(
        types: &TypeEnvironment,
        actual: &ValueType,
        required: &ValueType,
    ) -> bool {
        match (actual, required) {
            (ValueType::Integer | ValueType::Int(_), ValueType::Integer | ValueType::Int(_)) => {
                true
            }
            (ValueType::Collection(actual), ValueType::Collection(required)) => {
                actual.kind() == required.kind()
                    && relaxed_conforms_recursive(types, actual.element(), required.element())
            }
            (ValueType::Option(actual), ValueType::Option(required)) => {
                relaxed_conforms_recursive(types, actual, required)
            }
            _ => conforms(types, actual, required),
        }
    }

    /// Every pair of two-level types over the declarations: same first
    /// mismatch text and same pairs entered as the recursive body.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_mismatch_matches_recursive() {
        let types = environment();
        let lifting = lifting();
        let all = types_for_pairs();
        let (mut pairs, mut mismatches) = (0_usize, 0_usize);
        for actual in &all {
            for required in &all {
                let mut new = LiftedPairing {
                    types: &types,
                    lifting: &lifting,
                    paired: BTreeSet::new(),
                };
                let mut old = LiftedPairing {
                    types: &types,
                    lifting: &lifting,
                    paired: BTreeSet::new(),
                };
                let found = new.mismatch(actual, required);
                assert_eq!(
                    found,
                    old.mismatch_recursive(actual, required),
                    "{actual:?} / {required:?}"
                );
                assert_eq!(new.paired, old.paired, "{actual:?} / {required:?}");
                pairs += 1;
                mismatches += usize::from(found.is_some());
            }
        }
        // The enumeration reaches both outcomes and the paths below fields,
        // positions and tags.
        assert!(pairs > 10_000 && mismatches > 1_000 && mismatches < pairs);
        let nested = |actual: u8, required: u8| {
            LiftedPairing {
                types: &types,
                lifting: &lifting,
                paired: BTreeSet::new(),
            }
            .mismatch(&composite(actual), &composite(required))
        };
        // The lifted nested record pairs down to its tuple, whose first
        // position differs; its own reference never lifts.
        assert_eq!(nested(14, 15), Some("b[value][0]".to_owned()));
        assert_eq!(nested(14, 14), Some("a[0].y".to_owned()));
    }

    fn types_for_pairs() -> Vec<ValueType> {
        types()
    }

    /// A mismatch at the bottom of a 100,000-level chain names every level's
    /// component, and the text is built once.
    #[trace("FR-356-AC-9", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_mismatch_deep() {
        on_small_stack(|| {
            let types = environment();
            let lifting = lifting();
            let (actual, path) = chain(ValueType::Integer, DEPTH);
            let (required, _) = chain(ValueType::String, DEPTH);
            let mut pairing = LiftedPairing {
                types: &types,
                lifting: &lifting,
                paired: BTreeSet::new(),
            };
            assert_eq!(pairing.mismatch(&actual, &required), Some(path));
            let (same, _) = chain(ValueType::Integer, DEPTH);
            assert_eq!(pairing.mismatch(&actual, &same), None);
        });
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_lift_matches_recursive() {
        let lifting = lifting();
        let all = deeper_types();
        assert!(all.len() > 1_000);
        for value_type in &all {
            assert!(
                lift(&lifting, value_type) == lift_recursive(&lifting, value_type),
                "{value_type:?}"
            );
        }
    }

    #[trace("FR-356-AC-9", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_lift_deep() {
        on_small_stack(|| {
            let lifting = lifting();
            let (deep, _) = chain(reference(1), DEPTH);
            let (expected, _) = chain(reference(2), DEPTH);
            assert!(lift(&lifting, &deep) == expected);
        });
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_references_mapped_matches_recursive() {
        let lifting = lifting();
        let all = deeper_types();
        let mut unmapped = 0;
        for value_type in &all {
            let found = references_mapped(&lifting, value_type);
            assert_eq!(
                found,
                references_mapped_recursive(&lifting, value_type),
                "{value_type:?}"
            );
            unmapped += usize::from(!found);
        }
        assert!(unmapped > 0 && unmapped < all.len());
    }

    #[trace("FR-356-AC-9", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_references_mapped_deep() {
        on_small_stack(|| {
            let lifting = lifting();
            let (mapped, _) = chain(reference(1), DEPTH);
            let (unmapped, _) = chain(reference(2), DEPTH);
            assert!(references_mapped(&lifting, &mapped));
            assert!(!references_mapped(&lifting, &unmapped));
        });
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_requires_composite_pairing_matches_recursive() {
        let all = deeper_types();
        let mut pairing = 0;
        for value_type in &all {
            let found = requires_composite_pairing(value_type);
            assert_eq!(
                found,
                requires_composite_pairing_recursive(value_type),
                "{value_type:?}"
            );
            pairing += usize::from(found);
        }
        assert!(pairing > 100 && pairing < all.len());
    }

    #[trace("FR-356-AC-9", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_requires_composite_pairing_deep() {
        on_small_stack(|| {
            let (with, _) = chain(composite(1), DEPTH);
            let (without, _) = chain(ValueType::Integer, DEPTH);
            assert!(requires_composite_pairing(&with));
            assert!(!requires_composite_pairing(&without));
        });
    }

    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_relaxed_conforms_matches_recursive() {
        let types = environment();
        let mut ranges = types_for_relaxed();
        ranges.extend(deeper_types().into_iter().take(300));
        let mut agreed = 0;
        for actual in &ranges {
            for required in &ranges {
                let found = relaxed_conforms(&types, actual, required);
                assert_eq!(
                    found,
                    relaxed_conforms_recursive(&types, actual, required),
                    "{actual:?} / {required:?}"
                );
                agreed += usize::from(found);
            }
        }
        assert!(agreed > 100 && agreed < ranges.len() * ranges.len());
    }

    /// Integer and bounded integer under options and collections of both
    /// kinds, where the relaxed pairing differs from plain conformance.
    fn types_for_relaxed() -> Vec<ValueType> {
        let bounded = ValueType::Int(
            filament_exact::IntegerInterval::new(
                filament_exact::Integer::from(0_i64),
                filament_exact::Integer::from(9_i64),
            )
            .expect("an interval"),
        );
        let leaves = [ValueType::Integer, bounded, ValueType::String];
        let mut all: Vec<ValueType> = leaves.to_vec();
        for _ in 0..2 {
            let more: Vec<ValueType> = all
                .iter()
                .flat_map(|inner| (0..4).map(move |wrapper| wrap(wrapper, inner.clone())))
                .collect();
            all.extend(more);
        }
        all
    }

    #[trace("FR-356-AC-9", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_relaxed_conforms_deep() {
        on_small_stack(|| {
            let types = environment();
            let nest = |base: ValueType| {
                let mut deep = base;
                for level in 0..DEPTH {
                    deep = wrap(level % 2, deep);
                }
                deep
            };
            let bounded = ValueType::Int(
                filament_exact::IntegerInterval::new(
                    filament_exact::Integer::from(0_i64),
                    filament_exact::Integer::from(9_i64),
                )
                .expect("an interval"),
            );
            assert!(relaxed_conforms(
                &types,
                &nest(ValueType::Integer),
                &nest(bounded)
            ));
            assert!(!relaxed_conforms(
                &types,
                &nest(ValueType::Integer),
                &nest(ValueType::String)
            ));
        });
    }
}
