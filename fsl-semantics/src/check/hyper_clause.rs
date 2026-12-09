// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-172, FR-173, FR-174, FR-180: the `TemporalTrace` family's S3 check of a
//! `hyper` clause over `behaviours` and of a `relation` over model
//! executions (ADR-023 sections 1, 3, 14 and 16).
//!
//! A `behaviours` clause binds each trace variable to a model alias, each
//! object parameter to a population of a bound alias, types its indexed atoms
//! and step labels, splits its `match` block into the conjuncts that read
//! universal variables only and the rest, checks each variable's fairness set
//! and the `align skip` list, and is classified into one [`HyperForm`]. A
//! clause of the universal forms also carries the [`CopyGroup`] of its
//! swappable universal variables. A `relation` resolves each execution
//! binding to a model operation; when every bound operation has an
//! abstraction-relation binding it also has a second requirement, the code
//! claim.

use crate::check::Edge;
use fsl_foundation::source::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use crate::fault::hyper_clause as fault;
use crate::model::clause_observation::Observation;
use filament_exact::{CollectionKind, EffectiveId, Identifier, NodeKey, ValueType};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessOperation};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::temporal::TemporalOperator;
use fsl_forms::{
    BinaryOperator, ExprId, ExprNode, ExprRef, Expression, ExpressionSpans, HyperBehavioursForm,
    HyperFiniteForm, IntervalUpper, ModelRelationForm, NameForm, OperatorInterval, QuantifierForm,
    QuantifierKind, SpanId, StepLabelForm, TemporalFormulaForm, TemporalNodeForm, TypeFormHead,
};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::diagnostic::{Code, StageFailure, Staged};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::abstraction::{AbstractionKey, CheckedAbstractionRelation, OperationKey};
use super::check::{HyperTyping, Signatures, Typer};
use super::ir::{CheckedBody, CheckedNode};
use super::profile::TemporalProfile;
use super::refusal::{CheckCause, Obligation, SemanticCheckRefusal, TemporalCause};
use super::state_clause::{populations_overlapping, PopulationDomain};
use super::temporal_clause::FormulaNodeId;
use super::temporal_clause::{
    build_formula, checked_constraint, checked_operators, in_safety_fragment, CheckedFormula,
    CheckedOperator, IntervalReading, TemporalClaim, TemporalDeclarations,
};
use super::Scope;
use super::{AdmittedModel, Capability};
use crate::family::requirements::{classify_domains, ClaimExtent, ClassifyFailure, Requirements};
use crate::family::{CheckContext, CheckOutcome, FamilyContract};
use crate::model::operation::OperationLookup;
use crate::model::state::StateModel;

pub(crate) mod emission;
pub(crate) mod lowering;

pub use crate::evaluator::decodable_argument;
pub use lowering::{operation_text, AtomSlot, STUTTER_TEXT};

/// The stage name this module's faults report.
const STAGE: &str = "check.hyper";

pub(super) fn declaration_has_ieee_literal(declaration: &HyperDeclaration) -> bool {
    match declaration {
        HyperDeclaration::Behaviours(form) => {
            form.match_block
                .as_ref()
                .is_some_and(|block| block.expression.contains_ieee_literal())
                || super::temporal_clause::nodes_have_ieee_literal(form.body.nodes())
        }
        HyperDeclaration::Finite(form) => form.body.expression.contains_ieee_literal(),
        HyperDeclaration::Relation(form) => form.body.expression.contains_ieee_literal(),
    }
}

/// A `hyper` clause or `relation` as the assembler hands it to the check.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HyperDeclaration {
    /// A `hyper` clause over `behaviours`.
    Behaviours(HyperBehavioursForm),
    /// A `hyper` clause over a declared finite trace domain.
    Finite(HyperFiniteForm),
    /// A `relation` over named executions.
    Relation(ModelRelationForm),
}

impl HyperDeclaration {
    pub(crate) fn name(&self) -> &str {
        match self {
            Self::Behaviours(form) => &form.name.name,
            Self::Finite(form) => &form.name.name,
            Self::Relation(form) => &form.name.name,
        }
    }

    /// The `using` alias the declaration selects its profile by.
    pub(crate) fn profile(&self) -> &fsl_forms::UsingAlias {
        match self {
            Self::Behaviours(form) => &form.profile,
            Self::Finite(form) => &form.profile,
            Self::Relation(form) => &form.profile,
        }
    }
}

/// What [`HyperTraceFamily::check`] reads of its unit: the type scope, the
/// unit's temporal profile selections, the source its regions resolve in and
/// the admitted models.
pub struct HyperDeclarations<'a> {
    pub(crate) temporal: TemporalDeclarations<'a>,
    pub(crate) models: &'a [AdmittedModel],
    /// The unit's declared functions, which a body's calls resolve against.
    pub(crate) signatures: &'a Signatures,
    /// The unit's dispatch tables, which a condition's definedness reads.
    pub(crate) dispatch_tables: &'a [super::DispatchTable],
    /// The unit's checking limits, which a condition is typed under.
    pub(crate) checking_limits: filament_semantic_value::checking::CheckingLimits,
    /// The caller's cancellation handle, polled at every node charge.
    pub(crate) cancel: Option<&'a filament_exact::Cancel>,
    /// The package's running expression-node total: the total before the
    /// clause checked next, and the total after the clause checked last.
    pub(crate) nodes_used: std::cell::Cell<u64>,
    /// How many `behaviours` clauses have been checked: the index of the one
    /// checked next among the unit's hyper clauses over `behaviours`.
    pub(crate) behaviours_checked: std::cell::Cell<usize>,
    /// The source unit of the clause checked now, whose model aliases its
    /// type names are written under (FR-480 "Selections and imports"); set
    /// for the duration of one clause's check and `None` outside it.
    pub(crate) clause_source:
        std::cell::RefCell<Option<fsl_foundation::source::provenance::RawSourceRef>>,
}

impl<'a> HyperDeclarations<'a> {
    /// The model the clause checked now reads its model alias `alias` as
    /// (FR-480 "Selections and imports").
    fn model_of(&self, alias: &str) -> Option<&'a AdmittedModel> {
        self.temporal.scope.model_spellings().model(
            self.models,
            self.clause_source.borrow().as_ref(),
            alias,
        )
    }

    /// The object type `name`, written in the clause checked now, names.
    fn object_type_named(&self, name: &str) -> Option<EffectiveId> {
        self.temporal
            .scope
            .object_type_named(self.clause_source.borrow().as_ref(), name)
    }
}

/// The `TemporalTrace` family's `hyper` and `relation` productions (ADR-023
/// DS-1).
pub struct HyperTraceFamily;

/// A model alias a `hyper` clause binds a trace variable to.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ModelAlias(String);

impl ModelAlias {
    /// The alias as written.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// One object parameter `v: V::T` of its alias's model (FR-172 "Object
/// parameters").
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectParameter {
    /// The parameter's name.
    pub name: String,
    /// The alias whose model declares the type.
    pub alias: ModelAlias,
    /// The declared object type `T`.
    pub object: EffectiveId,
    /// Every population of the alias's model that overlaps `T`, in
    /// declaration-key order; empty when none does.
    pub populations: Vec<PopulationDomain>,
}

/// One checked quantifier: its kind, variable, model alias and fairness set.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedQuantifier {
    /// Universal or existential.
    pub kind: QuantifierKind,
    /// The trace variable.
    pub variable: String,
    /// The model whose behaviours the variable ranges over.
    pub alias: ModelAlias,
    /// The variable's fairness set, each constraint once, in source order of
    /// first occurrence.
    pub fairness: Vec<FairnessConstraint>,
}

impl CheckedQuantifier {
    /// Whether the quantifier is `forall`.
    pub fn is_universal(&self) -> bool {
        self.kind == QuantifierKind::Forall
    }
}

/// One step label a `match` conjunct reads, typed by its trace's model
/// (FR-172 "Indexed atoms and step labels").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepRead {
    /// `t.step.op`: the operation of the step into the current position, or
    /// the stutter label.
    Operation {
        /// The trace variable.
        trace: String,
    },
    /// `t.step.receiver`: the step's receiver key.
    Receiver {
        /// The trace variable.
        trace: String,
        /// The one object type `T` that declares every operation of the
        /// trace's model that has a receiver: the key is `Reference<T>`.
        object: EffectiveId,
    },
    /// `t.step.O.p`: the argument `p` of operation `O`, of type `Option<T>`
    /// for `p: T`.
    Argument(Box<ArgumentRead>),
    /// `stutter`.
    Stutter,
}

/// The argument of a step a `match` conjunct reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArgumentRead {
    /// The trace variable.
    pub trace: String,
    /// The operation `O`.
    pub operation: OperationKey,
    /// The operation as the label writes it.
    pub written: String,
    /// The parameter `p`.
    pub parameter: String,
    /// The parameter's index among the operation's parameters.
    pub index: usize,
    /// The parameter's type `T`.
    pub parameter_type: ValueType,
}

impl StepRead {
    /// The name the read's slot is bound under in a conjunct's condition;
    /// `None` for `stutter`, which is a literal.
    pub(crate) fn slot_name(&self) -> Option<String> {
        let (trace, label) = match self {
            Self::Operation { trace } => (trace, StepLabelForm::Operation),
            Self::Receiver { trace, .. } => (trace, StepLabelForm::Receiver),
            Self::Argument(argument) => (
                &argument.trace,
                StepLabelForm::Argument {
                    operation: argument.written.clone(),
                    parameter: argument.parameter.clone(),
                },
            ),
            Self::Stutter => return None,
        };
        Some(lowering::step_slot_name(trace, &label))
    }

    /// The type of the read's slot: a `String` for an operation, the
    /// receiver key or the argument `Option<T>` otherwise (FR-487 "Lowered
    /// form").
    pub(crate) fn slot_type(&self) -> Option<ValueType> {
        match self {
            Self::Operation { .. } => Some(ValueType::String),
            Self::Receiver { object, .. } => Some(ValueType::Option(std::sync::Arc::new(
                ValueType::Reference(object.clone()),
            ))),
            Self::Argument(argument) => Some(argument.read_type()),
            Self::Stutter => None,
        }
    }
}

impl ArgumentRead {
    /// The type of the read: `Option<T>`, present exactly when the step is an
    /// `O` step.
    pub fn read_type(&self) -> ValueType {
        ValueType::Option(std::sync::Arc::new(self.parameter_type.clone()))
    }
}

/// One top-level conjunct of a `match` block (ADR-023 HM-3).
#[derive(Clone, Debug, PartialEq)]
pub struct CheckedStepPredicate {
    root: ExprId,
    span: Span,
    variables: Vec<String>,
    reads: Vec<StepRead>,
    slots: Vec<StepRead>,
    condition: lowering::ConjunctCondition,
}

impl CheckedStepPredicate {
    /// The conjunct's root node in [`CheckedHyperClause::match_expression`].
    pub fn root(&self) -> ExprId {
        self.root
    }

    /// The conjunct's span.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The trace variables the conjunct reads, in order of first read.
    pub fn variables(&self) -> &[String] {
        &self.variables
    }

    /// The typed step-label reads of the conjunct, in source order.
    pub fn reads(&self) -> &[StepRead] {
        &self.reads
    }

    /// The conjunct's distinct step-label reads, in order of first read;
    /// slot `k` of its condition is entry `k` (FR-487). `stutter` is not a
    /// read.
    pub fn slots(&self) -> &[StepRead] {
        &self.slots
    }

    /// The conjunct's checked condition and its slot count.
    pub fn condition(&self) -> (CheckedNode<'_>, usize) {
        (self.condition.body.root(), self.condition.slots)
    }

    /// The conjunct's lowered condition with the names of its slots.
    pub(crate) fn lowered(&self) -> &lowering::ConjunctCondition {
        &self.condition
    }
}

/// The form ADR-023 section 3 classifies a clause into.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HyperForm {
    /// HP-1: a `relation` over model executions.
    StepRelation,
    /// HP-2: every quantifier universal, aligned in lockstep.
    Universal,
    /// HP-3: universal quantifiers, then existential ones, over a safety body.
    ForallExistsSafety,
    /// HP-4: a form negotiation settles V-8.
    Other {
        /// The rule that placed the clause here.
        reason: HyperUnsupported,
    },
    /// HP-5: exactly one existential quantifier.
    SingleExistential,
    /// HP-6: every quantifier universal, aligned on a projection.
    ProjectionAligned,
}

impl HyperForm {
    /// The HP-4 classification reason, if this form is unsupported by every
    /// negotiation arm (FR-396, FR-399).
    pub const fn unsupported_reason(&self) -> Option<HyperUnsupported> {
        match self {
            Self::Other { reason } => Some(*reason),
            Self::StepRelation
            | Self::Universal
            | Self::ForallExistsSafety
            | Self::SingleExistential
            | Self::ProjectionAligned => None,
        }
    }

    /// Classify package-read quantifier facts with the same HP-4 rule used by
    /// source checking. Each pair is the quantifier kind and whether that
    /// quantifier has a non-empty fairness set.
    #[implements("FR-173-AC-5")]
    pub fn classify_package_facts(
        quantifiers: &[(QuantifierKind, bool)],
        aligned: bool,
        safety: bool,
    ) -> Self {
        classify_facts(quantifiers, aligned, safety)
    }
}

/// Which rule of ADR-023 section 3 places a clause in HP-4.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum HyperUnsupported {
    /// An `exists` before a `forall`.
    ExistentialBeforeUniversal,
    /// An `exists` beside another quantifier, over a body outside the safety
    /// fragment or with a non-empty fairness set.
    ExistentialOutsideSafety,
    /// `align skip` with an `exists`, or over a body outside the safety
    /// fragment.
    ProjectionOutsideSafety,
}

/// The classes of universal variables that can be swapped without changing the
/// clause (FR-174 "Copy-swap detection"): empty when none can.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CopyGroup {
    /// Each class of two or more swappable variables, in quantifier order.
    pub classes: Vec<Vec<String>>,
    /// One generator for each pair of consecutive variables of a class, which
    /// together generate the symmetric group of the class. EN-1 permutes the
    /// states of the body's automaton with them (FR-174 "Canonicalisation").
    pub generators: Vec<CopyGenerator>,
}

/// The exchange of two universal variables, as it acts on the body's atoms.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CopyGenerator {
    /// The position in quantifier order of the first variable.
    pub first: usize,
    /// The position in quantifier order of the second variable.
    pub second: usize,
    /// For each `holds` atom of the body, in arena order, the atom whose
    /// normal form is its normal form with the two variables exchanged. An
    /// involution.
    pub atoms: Vec<usize>,
}

/// Everything that changes a clause's meaning (ADR-023 HV-7): the subject
/// aliases in order, the object parameters, the quantifier prefix with each
/// variable's kind, alias and fairness set, `match`, `align skip` and the body.
/// Operands of `and`, `or`, `=` and `!=` are in the normal form of FR-174.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperIdentity {
    aliases: Vec<ModelAlias>,
    parameters: Vec<ObjectParameter>,
    prefix: Vec<(QuantifierKind, ModelAlias, Vec<FairnessConstraint>)>,
    mu_universal: Vec<u8>,
    mu_existential: Vec<u8>,
    align_skip: Vec<OperationKey>,
    body: Vec<u8>,
}

/// A hyper clause over `behaviours`, checked (FR-172 "Outputs").
#[derive(Clone, Debug)]
pub struct CheckedHyperClause {
    name: String,
    span: Span,
    profile: TemporalProfile,
    aliases: Vec<ModelAlias>,
    /// Package subject aliases joined to their authenticated model-root identities.
    /// Source clauses resolve their aliases through the source package instead.
    package_subject_models: Option<BTreeMap<String, Arc<str>>>,
    parameters: Vec<ObjectParameter>,
    quantifiers: Vec<CheckedQuantifier>,
    match_expression: Option<Expression>,
    mu_universal: Vec<CheckedStepPredicate>,
    mu_existential: Vec<CheckedStepPredicate>,
    align_skip: Vec<OperationKey>,
    operators: Vec<CheckedOperator>,
    body: CheckedFormula,
    form: Option<HyperForm>,
    copy_group: CopyGroup,
    claim: TemporalClaim,
    identity: HyperIdentity,
    atom_slots: Vec<AtomSlot>,
    atoms: BTreeMap<usize, lowering::AtomCondition>,
    /// Package atom identities, with no source-checked expression body.
    package_atoms: BTreeMap<usize, (NodeKey, usize)>,
    /// Package `match` conjuncts that read universal variables only, with no
    /// source-checked body. Empty for a source-checked clause.
    package_mu_universal: Vec<PackageStep>,
    /// Package `match` conjuncts that read an existential variable.
    package_mu_existential: Vec<PackageStep>,
    /// The `align skip` operation anchors of a package clause.
    package_align_skip: Vec<NodeKey>,
    /// The span of each quantifier's written constraint that resolved to
    /// each member of its fairness set, in fairness-set order.
    fairness_spans: Vec<Vec<Span>>,
    /// The `claim` occurrence of the clause's `hyperproperty` node, set when
    /// the package is assembled (FR-488 "Outputs"); `None` for a clause no
    /// package assembled.
    occurrence: Option<OccurrenceKey>,
}

/// One object parameter of a package hyper form (FR-940).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageHyperParameter {
    /// The authored parameter name.
    pub name: String,
    /// The subject alias that owns its object type.
    pub alias: String,
    /// The parameter's declared object type.
    pub object: EffectiveId,
    /// Every population of the alias's model that overlaps the type. A
    /// package reader leaves it empty; [`PackageHyperForm::bind_populations`]
    /// fills it from the admitted model.
    pub populations: Vec<PopulationDomain>,
}

impl PackageHyperForm {
    /// FR-172 "Object parameters": give each object parameter every
    /// population of `model` that overlaps its type, as S3 does for a source
    /// clause. Every rebuild from a package calls this.
    #[implements("FR-172-AC-10")]
    pub fn bind_populations(&mut self, model: &StateModel) {
        for parameter in &mut self.parameters {
            parameter.populations = model.overlapping_populations(parameter.object.clone());
        }
    }
}

/// A trace quantifier read from a package's ordered quantifier tuple.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageHyperQuantifier {
    /// The trace variable.
    pub variable: String,
    /// Universal or existential.
    pub kind: QuantifierKind,
    /// The selected subject alias.
    pub alias: String,
    /// Its resolved fairness set, in package order.
    pub fairness: Vec<FairnessConstraint>,
}

/// One `match` conjunct of a package hyper form (FR-940, FR-488 "Inputs").
/// The reader derives it from the conjunct's condition node and the slot
/// parameter nodes the condition reaches; no source expression is retained.
#[derive(Clone, Debug)]
pub struct PackageMatchConjunct {
    /// The Boolean condition's package node.
    pub condition: NodeKey,
    /// The condition's slot parameter nodes, in level order.
    pub binders: Vec<NodeKey>,
    /// The distinct step-label reads the condition reads; slot `k` of the
    /// condition is entry `k`. `stutter` is not a read.
    pub slots: Vec<StepRead>,
    /// The condition's package normal form (FR-174).
    pub normal: Vec<u8>,
}

impl PackageMatchConjunct {
    /// The trace variables the conjunct reads, in order of first read.
    pub fn variables(&self) -> Vec<String> {
        let mut variables: Vec<String> = Vec::new();
        for read in &self.slots {
            let trace = match read {
                StepRead::Operation { trace } | StepRead::Receiver { trace, .. } => trace,
                StepRead::Argument(argument) => &argument.trace,
                StepRead::Stutter => continue,
            };
            if !variables.contains(trace) {
                variables.push(trace.clone());
            }
        }
        variables
    }

    /// Whether the conjunct reads an existential variable of `quantifiers`:
    /// it is then part of `mu_E`, and otherwise of `mu_U` (ADR-023 HM-3).
    pub fn reads_existential(&self, quantifiers: &[PackageHyperQuantifier]) -> bool {
        self.variables().iter().any(|variable| {
            quantifiers
                .iter()
                .any(|q| &q.variable == variable && q.kind == QuantifierKind::Exists)
        })
    }
}

/// One operation of a package hyper form's `align skip` list.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageAlignSkip {
    /// The operation the traces skip when they align.
    pub operation: OperationKey,
    /// Its operation anchor node.
    pub anchor: NodeKey,
}

/// A package `match` conjunct of a rebuilt clause.
#[derive(Clone, Debug)]
struct PackageStep {
    variables: Vec<String>,
    slots: Vec<StepRead>,
    condition: NodeKey,
    condition_slots: usize,
}

/// The source-independent facts of a lockstep universal hyper clause.
/// The reader derives every member from the admitted package (FR-940).
#[derive(Clone, Debug)]
pub struct PackageHyperForm {
    /// Its declaration name and region.
    pub name: String,
    /// The complete authored declaration region.
    pub span: Span,
    /// The exact claim occurrence.
    pub occurrence: OccurrenceKey,
    /// The temporal profile of its body wrapper.
    pub profile: TemporalProfile,
    /// Subject aliases, in their package order.
    pub aliases: Vec<String>,
    /// Each subject alias's normalized model identity, from its admitted root.
    /// Aliases of one root share the identity bytes.
    pub subject_models: BTreeMap<String, Arc<str>>,
    /// Object parameters, in declaration order.
    pub parameters: Vec<PackageHyperParameter>,
    /// Trace quantifiers, in declaration order.
    pub quantifiers: Vec<PackageHyperQuantifier>,
    /// Atom slots, in level order.
    pub atom_slots: Vec<AtomSlot>,
    /// The formula in pre-order, as FR-532 reads it. Each `holds` span is
    /// the claim row's declaration region, with no expression provenance.
    pub formula: Vec<super::PackageFormulaNode>,
    /// Formula arena index, expression node and atom slot count.
    pub atoms: Vec<(usize, NodeKey, usize)>,
    /// Copy swaps proved by the package normal form.
    pub copy_group: CopyGroup,
    /// The package-normal-form encoding of the body.
    pub normal_body: Vec<u8>,
    /// The `match` conjuncts, in written order.
    pub match_conjuncts: Vec<PackageMatchConjunct>,
    /// The `align skip` operations, in written order.
    pub align_skip: Vec<PackageAlignSkip>,
}

/// One quantifier over the request-supplied finite trace population
/// (FR-898, FSpec FR-402).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedFiniteTraceQuantifier {
    /// Universal or existential, in source order.
    pub kind: QuantifierKind,
    /// The trace variable.
    pub variable: String,
}

/// A checked hyper clause over a finite population of record traces
/// (FR-898). The population is supplied by the analysis request; this value
/// retains the record shape, bound, quantifier order and checked Boolean body.
#[derive(Clone, Debug)]
pub struct CheckedFiniteHyperClause {
    name: String,
    span: Span,
    profile: TemporalProfile,
    domain_clock: String,
    record: NodeKey,
    bound: u64,
    quantifiers: Vec<CheckedFiniteTraceQuantifier>,
    body: fsl_forms::Expression,
    body_spans: ExpressionSpans,
    typed_body: super::ir::CheckedBody,
    body_slots: usize,
    body_formed_units: filament_semantic_value::quantity::UnitTable,
    body_parameters: Vec<(String, ValueType)>,
    identity: Option<NodeKey>,
    occurrence: Option<OccurrenceKey>,
}

impl CheckedFiniteHyperClause {
    /// The declared clause name.
    pub fn name(&self) -> &str {
        &self.name
    }
    /// The clause's source span.
    pub fn span(&self) -> Span {
        self.span
    }
    /// The finite temporal profile.
    pub fn profile(&self) -> TemporalProfile {
        self.profile
    }
    /// The finite trace domain's clock role.
    pub fn domain_clock(&self) -> &str {
        &self.domain_clock
    }
    /// The record type shared by every trace position.
    pub fn record(&self) -> &NodeKey {
        &self.record
    }
    /// The declared maximum population size.
    pub fn bound(&self) -> u64 {
        self.bound
    }
    /// The prefix in source order.
    pub fn quantifiers(&self) -> &[CheckedFiniteTraceQuantifier] {
        &self.quantifiers
    }
    /// The source Boolean expression.
    pub fn body(&self) -> &fsl_forms::Expression {
        &self.body
    }
    /// Source spans for the Boolean body.
    pub fn body_spans(&self) -> &ExpressionSpans {
        &self.body_spans
    }
    /// The typed Boolean body.
    pub(crate) fn typed_body(&self) -> &super::ir::CheckedBody {
        &self.typed_body
    }
    /// The body parameter names and their checked field types.
    pub(crate) fn body_parameters(&self) -> &[(String, ValueType)] {
        &self.body_parameters
    }
    /// The node key after S4 assembly.
    pub fn identity(&self) -> Option<&NodeKey> {
        self.identity.as_ref()
    }
    /// The claim occurrence after S4 assembly.
    pub fn occurrence(&self) -> Option<&OccurrenceKey> {
        self.occurrence.as_ref()
    }

    pub(crate) fn body_slots(&self) -> usize {
        self.body_slots
    }

    pub(crate) fn take_formed_units(&mut self) -> filament_semantic_value::quantity::UnitTable {
        std::mem::take(&mut self.body_formed_units)
    }

    pub(crate) fn assembled_at(mut self, identity: NodeKey, occurrence: OccurrenceKey) -> Self {
        self.identity = Some(identity);
        self.occurrence = Some(occurrence);
        self
    }
}

impl CheckedHyperClause {
    /// Project evaluator-readable hyper data while retaining source metadata
    /// (regions and component routing) on the FSL checked value.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::hyper::CheckedHyperClause {
        use filament_checked::model::hyper as evaluator;
        use filament_checked::model::operation::OperationKey as EvaluatorOperationKey;

        let operation = |key: &OperationKey| EvaluatorOperationKey {
            declaring: key.declaring.clone(),
            operation: key.operation.clone(),
        };
        let parameters = self
            .parameters
            .iter()
            .map(|parameter| {
                filament_checked::construct::hyper_object_parameter(
                    parameter.name.clone(),
                    parameter.object.clone(),
                )
            })
            .collect::<Vec<_>>();
        let quantifiers = self
            .quantifiers
            .iter()
            .map(|quantifier| {
                filament_checked::construct::checked_quantifier(
                    match quantifier.kind {
                        QuantifierKind::Forall => evaluator::QuantifierKind::Forall,
                        QuantifierKind::Exists => evaluator::QuantifierKind::Exists,
                    },
                    quantifier.variable.clone(),
                    quantifier.alias.as_str().to_owned(),
                    quantifier.fairness.clone(),
                )
            })
            .collect::<Vec<_>>();
        let align_skip = self.align_skip.iter().map(operation).collect();
        let form = self.form.as_ref().map(|form| match form {
            HyperForm::StepRelation => evaluator::HyperForm::StepRelation,
            HyperForm::Universal => evaluator::HyperForm::Universal,
            HyperForm::ForallExistsSafety => evaluator::HyperForm::ForallExistsSafety,
            HyperForm::SingleExistential => evaluator::HyperForm::SingleExistential,
            HyperForm::ProjectionAligned => evaluator::HyperForm::ProjectionAligned,
            HyperForm::Other { reason } => evaluator::HyperForm::Other {
                reason: match reason {
                    HyperUnsupported::ExistentialBeforeUniversal => {
                        evaluator::HyperUnsupported::ExistentialBeforeUniversal
                    }
                    HyperUnsupported::ExistentialOutsideSafety => {
                        evaluator::HyperUnsupported::ExistentialOutsideSafety
                    }
                    HyperUnsupported::ProjectionOutsideSafety => {
                        evaluator::HyperUnsupported::ProjectionOutsideSafety
                    }
                },
            },
        });
        let copy_group = filament_checked::construct::copy_group(
            self.copy_group.classes.clone(),
            self.copy_group
                .generators
                .iter()
                .map(|generator| {
                    filament_checked::construct::copy_generator(
                        generator.first,
                        generator.second,
                        generator.atoms.clone(),
                    )
                })
                .collect(),
        );
        let step_read = |read: &StepRead| match read {
            StepRead::Operation { trace } => evaluator::StepRead::Operation {
                trace: trace.clone(),
            },
            StepRead::Receiver { trace, object } => evaluator::StepRead::Receiver {
                trace: trace.clone(),
                object: object.clone(),
            },
            StepRead::Argument(argument) => {
                evaluator::StepRead::Argument(Box::new(filament_checked::construct::argument_read(
                    argument.trace.clone(),
                    operation(&argument.operation),
                    argument.parameter.clone(),
                    argument.index,
                    argument.parameter_type.clone(),
                )))
            }
            StepRead::Stutter => evaluator::StepRead::Stutter,
        };
        let predicates = |predicates: &[CheckedStepPredicate]| {
            predicates
                .iter()
                .map(|predicate| {
                    let condition = predicate.condition.body.evaluator_view().clone();
                    filament_checked::construct::checked_step_predicate(
                        predicate.variables.clone(),
                        predicate.reads.iter().map(step_read).collect(),
                        predicate.slots.iter().map(step_read).collect(),
                        condition,
                        predicate.condition.slots,
                    )
                })
                .collect::<Vec<_>>()
        };
        let atom_slots = self
            .atom_slots
            .iter()
            .map(|slot| filament_checked::construct::atom_slot(slot.trace, slot.parameter))
            .collect();
        let atoms = self
            .atoms
            .iter()
            .map(|(index, atom)| {
                (
                    *index,
                    filament_checked::construct::checked_atom_condition(
                        atom.body.evaluator_view().clone(),
                        atom.slots,
                        atom.components.clone(),
                    ),
                )
            })
            .collect();
        let prefix = self
            .identity
            .prefix
            .iter()
            .map(|(kind, alias, fairness)| {
                (
                    match kind {
                        QuantifierKind::Forall => evaluator::QuantifierKind::Forall,
                        QuantifierKind::Exists => evaluator::QuantifierKind::Exists,
                    },
                    alias.as_str().to_owned(),
                    fairness.clone(),
                )
            })
            .collect();
        let package_predicates = |steps: &[PackageStep]| {
            steps
                .iter()
                .map(|step| {
                    filament_checked::construct::package_step_predicate(
                        step.variables.clone(),
                        step.slots.iter().map(step_read).collect(),
                        step.slots.iter().map(step_read).collect(),
                        step.condition.clone(),
                        step.condition_slots,
                    )
                })
                .collect::<Vec<_>>()
        };
        let identity = filament_checked::construct::hyper_identity_with_package_steps(
            self.identity
                .aliases
                .iter()
                .map(|alias| alias.as_str().to_owned())
                .collect(),
            parameters.clone(),
            prefix,
            self.identity.align_skip.iter().map(operation).collect(),
            self.identity.body.clone(),
            package_predicates(&self.package_mu_universal),
            package_predicates(&self.package_mu_existential),
            self.package_align_skip.clone(),
        );
        filament_checked::construct::checked_hyper_clause(
            self.name.clone(),
            self.profile.evaluator_view(),
            quantifiers,
            parameters,
            align_skip,
            self.body.evaluator_view(),
            form,
            copy_group,
            predicates(&self.mu_universal),
            predicates(&self.mu_existential),
            atom_slots,
            atoms,
            self.package_atoms.clone(),
            identity,
            None,
            self.occurrence.as_ref().map(|occurrence| {
                filament_semantic_value::provenance::OccurrenceKey::new(
                    occurrence.node().clone(),
                    occurrence.origin().clone(),
                )
            }),
            self.claim.evaluator_view(),
        )
    }

    /// Rebuild a source-free supported hyper clause from its package facts.
    /// Atom conditions retain only their node keys and slot counts.
    ///
    /// # Errors
    /// Refuses an unsupported profile, malformed arena, unknown alias or
    /// inconsistent atom slot; it never constructs a partial checked clause.
    #[implements("FR-173-AC-3", "FR-940-AC-16", "FR-940-AC-17")]
    pub fn of_package_form(
        form: PackageHyperForm,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        position_limit: u64,
    ) -> Result<Self, super::PackageClauseRefusal> {
        use super::PackageClauseRefusal::{Domains, Shape};
        if !matches!(
            form.profile,
            TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension
        ) {
            return Err(super::PackageClauseRefusal::Profile(form.profile));
        }
        if form.subject_models.len() != form.aliases.len()
            || form.aliases.iter().any(|alias| {
                form.subject_models
                    .get(alias)
                    .is_none_or(|identity| identity.is_empty())
            })
        {
            return Err(Shape);
        }
        if form.aliases.is_empty()
            || form.normal_body.is_empty()
            || form.aliases.iter().collect::<BTreeSet<_>>().len() != form.aliases.len()
            || form
                .parameters
                .iter()
                .map(|p| &p.name)
                .collect::<BTreeSet<_>>()
                .len()
                != form.parameters.len()
            || form
                .quantifiers
                .iter()
                .map(|q| &q.variable)
                .collect::<BTreeSet<_>>()
                .len()
                != form.quantifiers.len()
        {
            return Err(Shape);
        }
        let aliases: Vec<ModelAlias> = form.aliases.into_iter().map(ModelAlias).collect();
        let quantifiers: Vec<CheckedQuantifier> = form
            .quantifiers
            .into_iter()
            .map(|q| CheckedQuantifier {
                variable: q.variable,
                kind: q.kind,
                alias: ModelAlias(q.alias),
                fairness: q.fairness,
            })
            .collect();
        if quantifiers.is_empty() || quantifiers.iter().any(|q| !aliases.contains(&q.alias)) {
            return Err(Shape);
        }
        let mut parameters = Vec::with_capacity(form.parameters.len());
        for p in form.parameters {
            let alias = ModelAlias(p.alias);
            if !aliases.contains(&alias) {
                return Err(Shape);
            }
            parameters.push(ObjectParameter {
                name: p.name,
                alias,
                object: p.object,
                populations: p.populations,
            });
        }
        if form.atom_slots.iter().any(|slot| {
            slot.parameter >= parameters.len()
                || slot.trace >= quantifiers.len()
                || parameters[slot.parameter].alias != quantifiers[slot.trace].alias
        }) {
            return Err(Shape);
        }
        let (body, operators) = CheckedFormula::of_package_nodes(&form.formula)?;
        // FR-173 over the package facts, as S3 classifies them: a form with a
        // fairness set has no package form read yet, so only HP-2, HP-3, HP-5
        // and HP-6 are rebuilt.
        if quantifiers.iter().any(|q| !q.fairness.is_empty()) {
            return Err(Shape);
        }
        let safety = form.profile == TemporalProfile::EventPositionFalseExtension
            || in_safety_fragment(&body);
        let hyper_form = classify(&quantifiers, !form.align_skip.is_empty(), safety);
        if matches!(hyper_form, HyperForm::Other { .. }) {
            return Err(Shape);
        }
        let package_quantifiers: Vec<PackageHyperQuantifier> = quantifiers
            .iter()
            .map(|q| PackageHyperQuantifier {
                variable: q.variable.clone(),
                kind: q.kind,
                alias: q.alias.as_str().to_owned(),
                fairness: q.fairness.clone(),
            })
            .collect();
        let mut package_mu_universal = Vec::new();
        let mut package_mu_existential = Vec::new();
        let mut normal_universal = Vec::new();
        let mut normal_existential = Vec::new();
        for conjunct in form.match_conjuncts {
            let variables = conjunct.variables();
            if conjunct.binders.len() != conjunct.slots.len()
                || variables.iter().any(|variable| {
                    !quantifiers
                        .iter()
                        .any(|quantifier| &quantifier.variable == variable)
                })
            {
                return Err(Shape);
            }
            let existential = conjunct.reads_existential(&package_quantifiers);
            let step = PackageStep {
                variables,
                condition_slots: conjunct.slots.len(),
                slots: conjunct.slots,
                condition: conjunct.condition,
            };
            if existential {
                normal_existential.push(conjunct.normal);
                package_mu_existential.push(step);
            } else {
                normal_universal.push(conjunct.normal);
                package_mu_universal.push(step);
            }
        }
        let matched = !package_mu_universal.is_empty() || !package_mu_existential.is_empty();
        let conjunction = |mut operands: Vec<Vec<u8>>| {
            if !matched {
                return Vec::new();
            }
            operands.sort();
            node_bytes(b"conjunction", &operands)
        };
        let mu_universal_bytes = conjunction(normal_universal);
        let mu_existential_bytes = conjunction(normal_existential);
        let align_operations: Vec<OperationKey> = form
            .align_skip
            .iter()
            .map(|skipped| skipped.operation.clone())
            .collect();
        let package_align_skip: Vec<NodeKey> = form
            .align_skip
            .into_iter()
            .map(|skipped| skipped.anchor)
            .collect();
        let mut package_atoms = BTreeMap::new();
        for (index, node, slots) in form.atoms {
            if !matches!(
                body.nodes().get(index),
                Some(super::FormulaNode::Holds { .. })
            ) || slots != form.atom_slots.len()
                || package_atoms.insert(index, (node, slots)).is_some()
            {
                return Err(Shape);
            }
        }
        if body.nodes().iter().enumerate().any(|(index, node)| {
            matches!(node, super::FormulaNode::Holds { .. }) && !package_atoms.contains_key(&index)
        }) {
            return Err(Shape);
        }
        let atom_count = package_atoms.len();
        let mut seen = BTreeSet::new();
        let mut expected = Vec::new();
        let mut previous_class = None;
        for class in &form.copy_group.classes {
            if class.len() < 2 {
                return Err(Shape);
            }
            let mut indices = Vec::with_capacity(class.len());
            for variable in class {
                let index = quantifiers
                    .iter()
                    .position(|q| &q.variable == variable)
                    .ok_or(Shape)?;
                if !seen.insert(index) || indices.last().is_some_and(|last| *last >= index) {
                    return Err(Shape);
                }
                indices.push(index);
            }
            let first = indices[0];
            if previous_class.is_some_and(|previous| previous >= first)
                || indices
                    .iter()
                    .any(|index| quantifiers[*index].alias != quantifiers[first].alias)
            {
                return Err(Shape);
            }
            previous_class = Some(first);
            expected.extend(indices.windows(2).map(|pair| (pair[0], pair[1])));
        }
        expected.sort_unstable_by_key(|pair| pair.1);
        if expected.len() != form.copy_group.generators.len() {
            return Err(Shape);
        }
        for (generator, pair) in form.copy_group.generators.iter().zip(expected) {
            if generator.first >= quantifiers.len()
                || generator.second >= quantifiers.len()
                || generator.first == generator.second
                || (generator.first, generator.second) != pair
                || generator.atoms.len() != atom_count
                || generator
                    .atoms
                    .iter()
                    .enumerate()
                    .any(|(at, other)| generator.atoms.get(*other) != Some(&at))
            {
                return Err(Shape);
            }
        }
        let roots: Vec<ValueType> = parameters
            .iter()
            .map(|parameter| ValueType::Reference(parameter.object.clone()))
            .collect();
        let domains = classify_domains(&roots.iter().collect::<Vec<_>>(), types, position_limit)
            .map_err(Domains)?;
        let identity = HyperIdentity {
            aliases: aliases.clone(),
            parameters: parameters.clone(),
            prefix: quantifiers
                .iter()
                .map(|q| (q.kind, q.alias.clone(), q.fairness.clone()))
                .collect(),
            mu_universal: mu_universal_bytes,
            mu_existential: mu_existential_bytes,
            align_skip: align_operations.clone(),
            body: form.normal_body,
        };
        let fairness_spans = vec![Vec::new(); quantifiers.len()];
        // FR-174 detects swaps among the universal variables of a form with
        // no existential one, as S3 does: any other form has none.
        let copy_group = if matches!(
            hyper_form,
            HyperForm::Universal | HyperForm::ProjectionAligned
        ) {
            form.copy_group
        } else {
            CopyGroup::default()
        };
        Ok(Self {
            name: form.name,
            span: form.span,
            profile: form.profile,
            aliases,
            package_subject_models: Some(form.subject_models),
            parameters,
            quantifiers,
            match_expression: None,
            mu_universal: Vec::new(),
            mu_existential: Vec::new(),
            align_skip: align_operations,
            operators,
            body,
            form: Some(hyper_form),
            copy_group,
            claim: TemporalClaim::new(
                domains,
                form.profile == TemporalProfile::InfiniteTrace,
                true,
            ),
            identity,
            atom_slots: form.atom_slots,
            atoms: BTreeMap::new(),
            package_atoms,
            package_mu_universal,
            package_mu_existential,
            package_align_skip,
            fairness_spans,
            occurrence: Some(form.occurrence),
        })
    }

    /// A package atom's node key and slot count, with no source body.
    pub fn package_atom(&self, atom: FormulaNodeId) -> Option<(&NodeKey, usize)> {
        self.package_atoms
            .get(&atom.index())
            .map(|(node, slots)| (node, *slots))
    }

    /// The clause with every object parameter bound to the model alias
    /// `alias` after S3 (test-support only): a clause no well-formed request
    /// carries when `alias` is no alias of the clause.
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn with_parameter_alias_after_s3(mut self, alias: &str) -> Self {
        for parameter in &mut self.parameters {
            parameter.alias = ModelAlias(alias.to_owned());
        }
        self
    }
}

impl CheckedHyperClause {
    /// The checked temporal-satisfaction claim over this clause's behaviours.
    pub fn claim(&self) -> &TemporalClaim {
        &self.claim
    }

    /// The declared clause name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The span of the clause's declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// The one temporal profile the clause was checked under. A clause under
    /// any profile but infinite-trace records it and no form (ADR-023 HS-7).
    pub fn profile(&self) -> TemporalProfile {
        self.profile
    }

    /// The distinct subject aliases, in order of first use: the request
    /// supplies one model subject for each (ADR-023 HM-6).
    pub fn aliases(&self) -> &[ModelAlias] {
        &self.aliases
    }

    /// Authenticated model identities of a package form's subject aliases.
    /// Source clauses retain no package mapping and resolve through their graph.
    pub fn package_subject_models(&self) -> Option<&BTreeMap<String, Arc<str>>> {
        self.package_subject_models.as_ref()
    }

    /// The object parameters, in source order.
    pub fn parameters(&self) -> &[ObjectParameter] {
        &self.parameters
    }

    /// The declared object type of parameter `index`.
    pub fn parameter_object_type(&self, index: usize) -> Option<&EffectiveId> {
        self.parameters
            .get(index)
            .map(|parameter| &parameter.object)
    }

    /// The quantifier prefix, in source order.
    pub fn quantifiers(&self) -> &[CheckedQuantifier] {
        &self.quantifiers
    }

    /// How many of the quantifier prefix's leading variables are universal.
    /// Every existential variable follows them: an `exists` before a
    /// `forall` is HP-4 (FR-173).
    pub fn universals(&self) -> usize {
        self.quantifiers
            .iter()
            .take_while(|quantifier| quantifier.kind == QuantifierKind::Forall)
            .count()
    }

    /// The `match` block's expression; `None` when there is no block.
    pub fn match_expression(&self) -> Option<&Expression> {
        self.match_expression.as_ref()
    }

    /// The `match` conjuncts that read universal variables only (`mu_U`).
    pub fn mu_universal(&self) -> &[CheckedStepPredicate] {
        &self.mu_universal
    }

    /// The `match` conjuncts that read an existential variable (`mu_E`).
    pub fn mu_existential(&self) -> &[CheckedStepPredicate] {
        &self.mu_existential
    }

    /// Whether the clause has a `match` conjunct that reads universal
    /// variables only: a source-checked one or one read from a package.
    pub fn has_universal_match(&self) -> bool {
        !self.mu_universal.is_empty() || !self.package_mu_universal.is_empty()
    }

    /// Whether the clause has a `match` conjunct that reads an existential
    /// variable: a source-checked one or one read from a package.
    pub fn has_existential_match(&self) -> bool {
        !self.mu_existential.is_empty() || !self.package_mu_existential.is_empty()
    }

    /// The operations whose steps the traces skip when they align; empty for
    /// lockstep.
    pub fn align_skip(&self) -> &[OperationKey] {
        &self.align_skip
    }

    /// Every operator node of the body, connectives included, in arena order.
    pub fn operators(&self) -> &[CheckedOperator] {
        &self.operators
    }

    /// The checked body, over indexed atoms.
    pub fn body(&self) -> &CheckedFormula {
        &self.body
    }

    /// The clause's form (FR-173); `None` under a profile other than
    /// infinite-trace and event-position false-extension.
    pub fn form(&self) -> Option<&HyperForm> {
        self.form.as_ref()
    }

    /// The swappable classes of universal variables (FR-174); empty unless
    /// the clause is HP-2 or HP-6 and has a symmetry.
    pub fn copy_group(&self) -> &CopyGroup {
        &self.copy_group
    }

    /// The clause's identity members (ADR-023 HV-7).
    pub fn identity(&self) -> &HyperIdentity {
        &self.identity
    }

    /// One entry per atom slot, in slot order (FR-487 "Atom slots"): every
    /// atom of the clause has the same slot list.
    pub fn atom_slots(&self) -> &[AtomSlot] {
        &self.atom_slots
    }

    /// The checked condition of the `holds` atom `atom` and its slot count;
    /// `None` for a node that is not a `holds` atom of the body.
    pub fn condition(&self, atom: FormulaNodeId) -> Option<(CheckedNode<'_>, usize)> {
        let condition = self.atoms.get(&atom.index())?;
        Some((condition.root(), condition.slots))
    }

    /// The component (trace variable index, quantifier order) selected by each
    /// model read or indexed reference literal in the `holds` atom `atom`,
    /// keyed by the checked node's location. Reference literals use this
    /// mapping for subject-specific created-object lookup (W38).
    pub fn component_reads(&self, atom: FormulaNodeId) -> Option<&BTreeMap<Location, usize>> {
        self.atoms.get(&atom.index()).map(|atom| &atom.components)
    }

    /// Both parts' `match` conjuncts in source order, as `(part, index in
    /// that part)`, ordered by [`CheckedStepPredicate::span`] start (FR-488
    /// "Inputs"). The package keeps no part or index, so the split between
    /// `mu_U` and `mu_E` is recomputed from the checked clause.
    pub fn conjuncts(&self) -> Vec<(MatchPart, usize)> {
        let mut ordered: Vec<(usize, MatchPart, usize)> = self
            .mu_universal
            .iter()
            .enumerate()
            .map(|(index, conjunct)| (conjunct.span.start, MatchPart::Universal, index))
            .chain(
                self.mu_existential
                    .iter()
                    .enumerate()
                    .map(|(index, conjunct)| (conjunct.span.start, MatchPart::Existential, index)),
            )
            .collect();
        ordered.sort_by_key(|(start, _, _)| *start);
        ordered
            .into_iter()
            .map(|(_, part, index)| (part, index))
            .collect()
    }

    /// The `claim` occurrence `[node, "claim", ordinal]` (ADR-013 O-07) of
    /// the clause's `hyperproperty` node: the `clause` member of FR-315's
    /// `HyperProductIdentity`. The emitter assigns it when the package is
    /// assembled, so a clause that was checked and not assembled has none.
    /// A consumer reads clauses from `FslCheckedGraph::hyper_clauses()`, which
    /// are all assembled, never from `HyperTraceFamily::check`.
    pub fn assembled_occurrence(&self) -> Option<&OccurrenceKey> {
        self.occurrence.as_ref()
    }

    /// The same clause, assembled into a package at `occurrence`.
    pub(crate) fn assembled_at(mut self, occurrence: OccurrenceKey) -> Self {
        self.occurrence = Some(occurrence);
        self
    }

    /// The span of each quantifier's written fairness constraints, one per
    /// member of its fairness set.
    pub(crate) fn fairness_spans(&self) -> &[Vec<Span>] {
        &self.fairness_spans
    }

    /// The checked condition of each `holds` atom, by arena index.
    pub(crate) fn atom_conditions(&self) -> &BTreeMap<usize, lowering::AtomCondition> {
        &self.atoms
    }

    /// Hand the compound units typing formed to lowering, which keys them.
    pub(crate) fn take_formed_units(
        &mut self,
    ) -> Vec<filament_semantic_value::quantity::UnitTable> {
        let mut units = Vec::new();
        for atom in self.atoms.values_mut() {
            units.push(std::mem::take(&mut atom.formed_units));
        }
        for conjunct in self.mu_universal.iter_mut().chain(&mut self.mu_existential) {
            units.push(std::mem::take(&mut conjunct.condition.formed_units));
        }
        units
    }
}

/// Which part of a `match` block a conjunct belongs to (FR-172, ADR-023
/// HM-3).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum MatchPart {
    /// `mu_U`: the conjuncts that read universal variables only.
    Universal,
    /// `mu_E`: the conjuncts that read an existential variable.
    Existential,
}

/// A `relation` over model executions, checked (FR-172 "Outputs").
#[derive(Clone)]
pub struct CheckedModelRelation {
    name: String,
    span: Span,
    executions: Vec<(String, OperationKey)>,
    /// The selected model alias for each execution, aligned with
    /// `executions`.
    execution_aliases: Vec<String>,
    /// The used model aliases in this source unit's declaration order.
    aliases: Vec<String>,
    /// The source body, retained for diagnostics and source maps.
    body: Expression,
    /// The body expression's source spans for S4 source-map entries.
    body_spans: ExpressionSpans,
    /// The typed value body that S4 lowers, with one local slot for every
    /// execution's self, result (when present) and parameters.
    typed_body: CheckedBody,
    /// The body binder names and types in the slot order above.
    body_parameters: Vec<(String, ValueType)>,
    /// The execution and state observation selected by each model read.
    component_reads: BTreeMap<Location, (usize, Observation)>,
    claim: TemporalClaim,
    code_domains: BTreeMap<(usize, Vec<u32>), DomainKind>,
    /// The S4 step-relation node key, once assembled.
    identity: Option<filament_exact::NodeKey>,
    /// Its `claim` occurrence, once assembled.
    occurrence: Option<OccurrenceKey>,
}

impl DebugWith for CheckedModelRelation {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            name,
            span,
            executions,
            execution_aliases,
            aliases,
            body,
            body_spans,
            typed_body,
            body_parameters,
            component_reads,
            claim,
            code_domains,
            identity,
            occurrence,
        } = self;
        f.debug_struct("CheckedModelRelation")
            .field("name", &name)
            .field("span", &span)
            .field("executions", &executions)
            .field("execution_aliases", &execution_aliases)
            .field("aliases", &aliases)
            .field("body", &body)
            .field("body_spans", &body_spans)
            .field("typed_body", &typed_body)
            .field("body_parameters", &body_parameters)
            .field("component_reads", &component_reads)
            .field("claim", &claim)
            .field("code_domains", &code_domains)
            .field(
                "identity",
                &identity.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("occurrence", &occurrence)
            .finish()
    }
}

impl std::fmt::Debug for CheckedModelRelation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The `operation-contract` requirement of a step relation's code claim
/// (FR-180 "Hand-over"), before the checked nodes it is keyed by exist.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationContractClaim {
    domains: BTreeMap<(usize, Vec<u32>), DomainKind>,
}

impl OperationContractClaim {
    /// The capability kind the claim requests.
    pub fn kind(&self) -> Capability {
        Capability::OperationContract
    }

    /// The claim's requirement record, keyed by one node per root: for each
    /// execution in order, the receiver's pre-state, then each parameter.
    ///
    /// # Errors
    ///
    /// An internal fault when `roots` has fewer nodes than the claim has
    /// roots.
    pub fn requirements(&self, roots: &[NodeKey]) -> Result<Requirements, InternalFault> {
        let mut domains = BTreeMap::new();
        for ((index, path), kind) in &self.domains {
            let node = roots
                .get(*index)
                .ok_or_else(|| InternalFault::new(STAGE, "root-node-keyed"))?;
            domains.insert(
                DomainKey::Node {
                    node: node.clone(),
                    path: path.clone(),
                },
                *kind,
            );
        }
        Ok(Requirements::new(
            Capability::OperationContract,
            ClaimExtent::from_domains(domains),
        ))
    }
}

impl CheckedModelRelation {
    /// Project the relation's source-free body and identity for evaluators.
    #[implements("FR-400-AC-2")]
    pub fn evaluator_view(&self) -> filament_checked::model::hyper::CheckedModelRelation {
        let executions = self
            .executions
            .iter()
            .map(|(alias, operation)| {
                filament_checked::construct::relation_execution(
                    alias.clone(),
                    filament_checked::model::operation::OperationKey {
                        declaring: operation.declaring.clone(),
                        operation: operation.operation.clone(),
                    },
                )
            })
            .collect();
        filament_checked::construct::checked_model_relation(
            self.name.clone(),
            executions,
            self.aliases.clone(),
            self.typed_body.evaluator_view().clone(),
            self.body_parameters.clone(),
            self.claim.evaluator_view(),
            self.identity.clone(),
            self.occurrence.as_ref().map(|occurrence| {
                filament_semantic_value::provenance::OccurrenceKey::new(
                    occurrence.node().clone(),
                    occurrence.origin().clone(),
                )
            }),
        )
    }

    /// The declared relation name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The span of the relation's declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Each execution variable and the model operation it ranges over, in
    /// order.
    pub fn executions(&self) -> &[(String, OperationKey)] {
        &self.executions
    }

    /// The selected model alias for each execution, in source order.
    pub fn execution_aliases(&self) -> &[String] {
        &self.execution_aliases
    }

    /// The distinct used model aliases, in model declaration order.
    pub fn aliases(&self) -> &[String] {
        &self.aliases
    }

    /// The relation's body, every read of which was typed under the value
    /// profile: a Boolean over each execution's arguments, result and
    /// receiver's pre-state and post-state. S4 lowers it to FR-322 terms.
    pub fn body(&self) -> &Expression {
        &self.body
    }

    /// The source spans of the checked relation body.
    pub(crate) fn body_spans(&self) -> &ExpressionSpans {
        &self.body_spans
    }

    /// The typed S3 body whose nodes S4 lowers.
    pub fn typed_body(&self) -> &CheckedBody {
        &self.typed_body
    }

    /// The typed body binders, in the order their local slots name them.
    pub fn body_parameters(&self) -> &[(String, ValueType)] {
        &self.body_parameters
    }

    /// Execution index and pre/post observation for each model read.
    pub fn component_reads(&self) -> &BTreeMap<Location, (usize, Observation)> {
        &self.component_reads
    }

    /// The relation's form: always HP-1 (FR-173).
    pub fn form(&self) -> HyperForm {
        HyperForm::StepRelation
    }

    /// The model claim: `temporal-satisfaction` over the model's behaviours.
    pub fn model_claim(&self) -> &TemporalClaim {
        &self.claim
    }

    /// The code claim (ADR-023 XC-1), present only when every execution's
    /// operation is bound to an implementation by `abstraction`.
    pub fn code_claim(
        &self,
        abstraction: &CheckedAbstractionRelation,
    ) -> Option<OperationContractClaim> {
        self.executions
            .iter()
            .all(|(_, operation)| {
                abstraction
                    .get(&AbstractionKey::Frame(operation.clone()))
                    .is_some()
            })
            .then(|| OperationContractClaim {
                domains: self.code_domains.clone(),
            })
    }

    /// The step-relation node key after S4 assembly.
    pub fn identity(&self) -> Option<filament_exact::NodeKey> {
        self.identity.clone()
    }

    /// The node's `claim` occurrence after S4 assembly.
    pub fn occurrence(&self) -> Option<&OccurrenceKey> {
        self.occurrence.as_ref()
    }

    pub(crate) fn assembled_at(
        mut self,
        identity: filament_exact::NodeKey,
        occurrence: OccurrenceKey,
    ) -> Self {
        self.identity = Some(identity);
        self.occurrence = Some(occurrence);
        self
    }
}

/// A clause checked by [`HyperTraceFamily::check`].
#[derive(Clone, Debug)]
pub enum CheckedHyper {
    /// A hyper clause over `behaviours`.
    Behaviours(Box<CheckedHyperClause>),
    /// A hyper clause over a request-supplied finite trace population.
    Finite(Box<CheckedFiniteHyperClause>),
    /// A relation over model executions.
    Relation(Box<CheckedModelRelation>),
}

impl FamilyContract for HyperTraceFamily {
    type Form = HyperDeclaration;
    type Checked = CheckedHyper;
    type Cause = SemanticCheckRefusal;
    type Declarations<'a> = HyperDeclarations<'a>;
    type Claim = TemporalClaim;

    fn check<'a>(
        form: &HyperDeclaration,
        cx: &mut CheckContext<'a, HyperDeclarations<'a>>,
    ) -> CheckOutcome<CheckedHyper, SemanticCheckRefusal> {
        check_declaration(form, cx).map(Staged::new)
    }

    fn requirements(checked: &CheckedHyper) -> Vec<TemporalClaim> {
        match checked {
            CheckedHyper::Behaviours(clause) => vec![clause.claim.clone()],
            CheckedHyper::Finite(_) => vec![TemporalClaim::new(BTreeMap::new(), false, false)],
            CheckedHyper::Relation(relation) => vec![relation.claim.clone()],
        }
    }
}

/// Why a `hyper` clause or `relation` refused.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum HyperCause {
    /// A quantifier of a `behaviours` clause names no model alias with `of`.
    /// `unsupported_construct`/`expression-form`, at the quantifier.
    QuantifierWithoutAlias {
        /// The quantifier's span.
        span: Span,
    },
    /// A quantifier of a finite trace domain clause names a model alias.
    /// `unsupported_construct`/`expression-form`, at the quantifier.
    QuantifierWithAlias {
        /// The quantifier's span.
        span: Span,
    },
    /// A clause over a finite trace domain, whose quantifiers are
    /// well-formed, has no S3 check here. `unsupported_construct`/
    /// `expression-form`, at the clause.
    FiniteDomain {
        /// The clause's span.
        span: Span,
    },
    /// A finite trace domain's bound is zero.
    FiniteBoundZero {
        /// The written zero bound.
        span: Span,
    },
    /// A finite trace domain requires an event-position, fixed-sample or
    /// timestamped-event profile.
    FiniteProfileRequired {
        /// The selected profile alias.
        span: Span,
    },
    /// The finite trace domain names no record declaration.
    FiniteRecordMissing {
        /// The unresolved record type name.
        name: String,
        /// The record type's source span.
        span: Span,
    },
    /// The finite trace domain names a type that is not a record value type.
    FiniteRecordWrongKind {
        /// The type name that is not a record.
        name: String,
        /// The record type's source span.
        span: Span,
    },
    /// More than one type binds the finite population's name.
    FiniteRecordAmbiguous {
        /// The ambiguous record type name.
        name: String,
        /// The record type's source span.
        span: Span,
    },
    /// A finite trace variable is repeated in the quantifier prefix.
    FiniteVariableRepeated {
        /// The repeated trace variable.
        name: String,
        /// The repeated variable's source span.
        span: Span,
    },
    /// An `of` alias, or an object parameter's alias, names no model of the
    /// unit. `missing_declaration`/`missing-name`, at the alias.
    UnresolvedAlias {
        /// The alias as written.
        alias: String,
        /// The alias's span.
        span: Span,
    },
    /// An object parameter names a population of an alias the clause does not
    /// bind. `ill_typed`/`type-mismatch`, at the parameter.
    UnboundParameterAlias {
        /// The parameter's name.
        parameter: String,
        /// The parameter's span.
        span: Span,
    },
    /// An object parameter's type is not an object type of a model.
    /// `ill_typed`/`type-mismatch`, at the parameter.
    ParameterNotAnObject {
        /// The parameter's name.
        parameter: String,
        /// The parameter's span.
        span: Span,
    },
    /// A model member read in the body carries no trace variable.
    /// `ill_typed`/`type-mismatch`, at the read.
    UnindexedRead {
        /// The read's span.
        span: Span,
    },
    /// An indexed read names a trace bound to a model other than its member's,
    /// or reads no member of an object parameter. `ill_typed`/`type-mismatch`,
    /// at the read.
    MismatchedTrace {
        /// The indexed read's span.
        span: Span,
    },
    /// A read or label names a trace variable the clause does not quantify.
    /// `missing_declaration`/`missing-name`, at the read.
    UnknownTrace {
        /// The trace variable as written.
        name: String,
        /// The read's span.
        span: Span,
    },
    /// A step label names no operation, or no parameter of it, in its trace's
    /// model. `missing_declaration`/`missing-name`, at the label.
    UnresolvedStepLabel {
        /// The label's operation as written.
        operation: String,
        /// The label's span.
        span: Span,
    },
    /// A step label in the body. `unsupported_construct`/`expression-form`,
    /// at the label.
    StepLabelInBody {
        /// The label's span.
        span: Span,
    },
    /// A `match` conjunct reads state or a form `match` does not admit.
    /// `unsupported_construct`/`expression-form`, at the read.
    MatchReadsState {
        /// The offending node's span.
        span: Span,
    },
    /// An `align skip` list with no entry. `unsupported_construct`/
    /// `expression-form`, at the list.
    AlignSkipEmpty {
        /// The list's span.
        span: Span,
    },
    /// An `align skip` entry naming no operation of a bound alias.
    /// `unsupported_construct`/`expression-form`, at the entry.
    AlignSkipUnbound {
        /// The entry's span.
        span: Span,
    },
    /// An operation named twice in an `align skip` list.
    /// `unsupported_construct`/`expression-form`, at the second entry.
    AlignSkipRepeated {
        /// The second entry's span.
        span: Span,
    },
    /// A fairness constraint on a variable of an `align skip` clause.
    /// `unsupported_construct`/`expression-form`, at the constraint.
    AlignSkipFairness {
        /// The constraint's span.
        span: Span,
    },
    /// A single-existential clause with a `match` block.
    /// `unsupported_construct`/`expression-form`, at the block.
    SingleExistentialMatch {
        /// The block's span.
        span: Span,
    },
    /// An execution binding names no operation of a model alias.
    /// `unsupported_construct`/`expression-form`, at the binding.
    ExecutionNotAnOperation {
        /// The binding's qualified name as written.
        name: String,
        /// The name's span.
        span: Span,
    },
    /// A name used twice among a clause's trace variables, object parameters
    /// or execution variables. `conflicting_declaration`/`duplicate-declaration`,
    /// at the second name.
    DuplicateName {
        /// The name as written.
        name: String,
        /// The second name's span.
        span: Span,
    },
    /// A body names a variable or member that is declared nowhere.
    /// `missing_declaration`/`missing-name`, at the read.
    BodyMissing {
        /// The name as written.
        name: String,
        /// The read's span.
        span: Span,
    },
    /// A body operand of the wrong type, or a body that is not Boolean.
    /// `ill_typed`/`type-mismatch`, at the operand.
    BodyIllTyped {
        /// The operand's span.
        span: Span,
    },
    /// A body reads a member its model declares with no checked type
    /// (FR-056-AC-43). `ill_typed`/`operator-ineligible`, at the read.
    BodyUntypedMember {
        /// The declaring object type's name.
        owner: String,
        /// The member.
        member: String,
        /// Where its type reference is written.
        locus: String,
        /// The read's span.
        span: Span,
    },
    /// A contextual rational literal has no expected type.
    BodyAmbiguousLiteral {
        /// The literal's span.
        span: Span,
    },
    /// A value expression has an obligation the checker cannot prove.
    BodyUnproved {
        /// The failed obligation.
        obligation: Obligation,
        /// The obligation's expression span.
        span: Span,
    },
    /// A `let` binder that names a binder in scope or a variable of the
    /// clause, as the value typer refuses it. `ambiguous_declaration`/
    /// `ambiguous-name`, at the `let`.
    BodyShadows {
        /// The binder as written.
        name: String,
        /// The `let`'s span.
        span: Span,
    },
    /// A body form that atoms and relation bodies do not admit.
    /// `unsupported_construct`/`expression-form`, at the form.
    BodyUnsupported {
        /// The form's span.
        span: Span,
    },
    /// An indexed read or step label outside a `hyper` clause over
    /// `behaviours`. `unsupported_construct`/`expression-form`.
    OutsideHyperClause,
}

impl HyperCause {
    /// The refusal's own span; `None` for a cause located by the refusal's
    /// `Location`.
    pub fn span(&self) -> Option<Span> {
        match self {
            Self::QuantifierWithoutAlias { span }
            | Self::QuantifierWithAlias { span }
            | Self::FiniteDomain { span }
            | Self::FiniteBoundZero { span }
            | Self::FiniteProfileRequired { span }
            | Self::FiniteRecordMissing { span, .. }
            | Self::FiniteRecordWrongKind { span, .. }
            | Self::FiniteRecordAmbiguous { span, .. }
            | Self::FiniteVariableRepeated { span, .. }
            | Self::UnresolvedAlias { span, .. }
            | Self::UnboundParameterAlias { span, .. }
            | Self::ParameterNotAnObject { span, .. }
            | Self::UnindexedRead { span }
            | Self::MismatchedTrace { span }
            | Self::UnknownTrace { span, .. }
            | Self::UnresolvedStepLabel { span, .. }
            | Self::StepLabelInBody { span }
            | Self::MatchReadsState { span }
            | Self::AlignSkipEmpty { span }
            | Self::AlignSkipUnbound { span }
            | Self::AlignSkipRepeated { span }
            | Self::AlignSkipFairness { span }
            | Self::SingleExistentialMatch { span }
            | Self::ExecutionNotAnOperation { span, .. }
            | Self::DuplicateName { span, .. }
            | Self::BodyMissing { span, .. }
            | Self::BodyIllTyped { span }
            | Self::BodyUntypedMember { span, .. }
            | Self::BodyAmbiguousLiteral { span }
            | Self::BodyUnproved { span, .. }
            | Self::BodyShadows { span, .. }
            | Self::BodyUnsupported { span } => Some(*span),
            Self::OutsideHyperClause => None,
        }
    }

    /// This cause's catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::QuantifierWithoutAlias { .. }
            | Self::QuantifierWithAlias { .. }
            | Self::FiniteDomain { .. }
            | Self::StepLabelInBody { .. }
            | Self::MatchReadsState { .. }
            | Self::AlignSkipEmpty { .. }
            | Self::AlignSkipUnbound { .. }
            | Self::AlignSkipRepeated { .. }
            | Self::AlignSkipFairness { .. }
            | Self::SingleExistentialMatch { .. }
            | Self::ExecutionNotAnOperation { .. }
            | Self::BodyUnsupported { .. }
            | Self::OutsideHyperClause => Code::UnsupportedConstruct,
            Self::FiniteBoundZero { .. } => Code::InvalidPackage,
            Self::FiniteRecordWrongKind { .. } => Code::InvalidModelBinding,
            Self::FiniteRecordAmbiguous { .. } | Self::FiniteVariableRepeated { .. } => {
                Code::AmbiguousDeclaration
            }
            Self::DuplicateName { .. } => Code::ConflictingDeclaration,
            Self::UnresolvedAlias { .. }
            | Self::FiniteRecordMissing { .. }
            | Self::UnknownTrace { .. }
            | Self::BodyMissing { .. }
            | Self::UnresolvedStepLabel { .. } => Code::MissingDeclaration,
            Self::BodyShadows { .. } => Code::AmbiguousDeclaration,
            Self::BodyUnproved { .. } => Code::UndefinedExpression,
            Self::UnboundParameterAlias { .. }
            | Self::ParameterNotAnObject { .. }
            | Self::UnindexedRead { .. }
            | Self::BodyIllTyped { .. }
            | Self::BodyUntypedMember { .. }
            | Self::BodyAmbiguousLiteral { .. }
            | Self::MismatchedTrace { .. }
            | Self::FiniteProfileRequired { .. } => Code::IllTyped,
        }
    }

    /// This cause's catalog tag.
    pub fn tag(&self) -> &'static str {
        match self {
            Self::QuantifierWithoutAlias { .. }
            | Self::QuantifierWithAlias { .. }
            | Self::FiniteDomain { .. }
            | Self::StepLabelInBody { .. }
            | Self::MatchReadsState { .. }
            | Self::AlignSkipEmpty { .. }
            | Self::AlignSkipUnbound { .. }
            | Self::AlignSkipRepeated { .. }
            | Self::AlignSkipFairness { .. }
            | Self::SingleExistentialMatch { .. }
            | Self::ExecutionNotAnOperation { .. }
            | Self::BodyUnsupported { .. }
            | Self::OutsideHyperClause => "expression-form",
            Self::FiniteBoundZero { .. } => "invalid-value",
            Self::FiniteRecordWrongKind { .. } => "wrong-export",
            Self::FiniteRecordAmbiguous { .. } | Self::FiniteVariableRepeated { .. } => {
                "ambiguous-name"
            }
            Self::DuplicateName { .. } => "duplicate-declaration",
            Self::UnresolvedAlias { .. }
            | Self::UnknownTrace { .. }
            | Self::BodyMissing { .. }
            | Self::UnresolvedStepLabel { .. }
            | Self::FiniteRecordMissing { .. } => "missing-name",
            Self::BodyShadows { .. } => "ambiguous-name",
            Self::UnboundParameterAlias { .. }
            | Self::ParameterNotAnObject { .. }
            | Self::UnindexedRead { .. }
            | Self::BodyIllTyped { .. }
            | Self::MismatchedTrace { .. }
            | Self::FiniteProfileRequired { .. } => "type-mismatch",
            Self::BodyUntypedMember { .. } => "operator-ineligible",
            Self::BodyAmbiguousLiteral { .. } => "ambiguous-literal",
            Self::BodyUnproved { obligation, .. } => match obligation {
                Obligation::Nonzero => "unproved-nonzero",
                Obligation::Presence => "unproved-presence",
                Obligation::Range { .. }
                | Obligation::RationalRange
                | Obligation::NonemptyReduction { .. } => "unproved-range",
            },
        }
    }
}

/// A refusal found while checking one clause, before the clause's earliest is
/// reported.
enum Found {
    Hyper(HyperCause),
    Temporal(TemporalCause),
    /// A value-typer refusal with its original declaration location.
    Typed(HyperCause, Location),
    /// A non-hyper refusal, such as a resource limit, retained as reported.
    Raw(SemanticCheckRefusal, Span),
}

impl Found {
    fn start(&self) -> usize {
        match self {
            Self::Hyper(cause) => cause.span().map_or(0, |span| span.start),
            Self::Temporal(cause) => cause.span().start,
            Self::Typed(cause, _) => cause.span().map_or(0, |span| span.start),
            Self::Raw(_, span) => span.start,
        }
    }

    fn into_failure(self) -> StageFailure<SemanticCheckRefusal> {
        let (cause, location) = match self {
            Self::Hyper(cause) => (
                CheckCause::Hyper(Box::new(cause)),
                Location::root(Origin::Expression),
            ),
            Self::Temporal(cause) => (
                CheckCause::Temporal(Edge::new(cause)),
                Location::root(Origin::Expression),
            ),
            Self::Typed(cause, location) => (CheckCause::Hyper(Box::new(cause)), location),
            Self::Raw(refusal, _) => return StageFailure::Refused(refusal),
        };
        StageFailure::Refused(SemanticCheckRefusal {
            // Synthesized clause diagnostics carry their source span in the
            // cause; value-typer refusals retain their original declaration
            // location so package region lookup can resolve the source node.
            location,
            cause: Box::new(cause),
        })
    }
}

/// The earliest refusal of `found`, as a failure; `Ok` when there is none.
fn earliest(found: Vec<Found>) -> Result<(), StageFailure<SemanticCheckRefusal>> {
    match found.into_iter().min_by_key(Found::start) {
        Some(first) => Err(first.into_failure()),
        None => Ok(()),
    }
}

fn check_declaration<'a>(
    declaration: &HyperDeclaration,
    cx: &mut CheckContext<'a, HyperDeclarations<'a>>,
) -> Result<CheckedHyper, StageFailure<SemanticCheckRefusal>> {
    let declarations = cx.declarations();
    *declarations.clause_source.borrow_mut() = declarations
        .temporal
        .scope
        .source_of(declaration.name())
        .cloned();
    let checked = match declaration {
        HyperDeclaration::Behaviours(form) => check_behaviours(form, declarations, cx)
            .map(|clause| CheckedHyper::Behaviours(Box::new(clause))),
        HyperDeclaration::Finite(form) => check_finite(form, declarations, cx)
            .map(|clause| CheckedHyper::Finite(Box::new(clause))),
        HyperDeclaration::Relation(form) => check_relation(form, declarations, cx)
            .map(|relation| CheckedHyper::Relation(Box::new(relation))),
    };
    // The source is this clause's alone: a lookup outside a clause check
    // reads no clause's unit.
    *declarations.clause_source.borrow_mut() = None;
    checked
}

/// A clause over a finite trace domain, checked against its finite profile,
/// record shape, quantifier prefix and Boolean body (FR-898).
fn check_finite(
    form: &HyperFiniteForm,
    declarations: &HyperDeclarations<'_>,
    cx: &mut CheckContext<'_, HyperDeclarations<'_>>,
) -> Result<CheckedFiniteHyperClause, StageFailure<SemanticCheckRefusal>> {
    // A model alias on a finite trace quantifier is refused before checking
    // the selected profile, matching the hyper-clause refusal precedence.
    earliest(
        form.quantifiers
            .iter()
            .filter(|quantifier| quantifier.alias.is_some())
            .map(|quantifier| {
                Found::Hyper(HyperCause::QuantifierWithAlias {
                    span: quantifier.span,
                })
            })
            .collect(),
    )?;

    let temporal = &declarations.temporal;
    let scope = temporal.scope;
    let profile =
        super::temporal_clause::clause_profile(temporal.selections, &form.profile, form.span)
            .map_err(|cause| Found::Temporal(cause).into_failure())?;
    if !matches!(
        profile,
        TemporalProfile::EventPositionFalseExtension
            | TemporalProfile::FixedSampleFalseExtension
            | TemporalProfile::TimestampedEventFiniteWindow
    ) {
        return Err(Found::Hyper(HyperCause::FiniteProfileRequired {
            span: form.profile.span,
        })
        .into_failure());
    }
    if form.domain.bound == 0 {
        return Err(Found::Hyper(HyperCause::FiniteBoundZero {
            span: form.domain.bound_span,
        })
        .into_failure());
    }

    let source = declarations.clause_source.borrow();
    let candidates = scope.named_types(source.as_ref(), &form.domain.population.name);
    if candidates.len() > 1 {
        return Err(Found::Hyper(HyperCause::FiniteRecordAmbiguous {
            name: form.domain.population.name.clone(),
            span: form.domain.population.span,
        })
        .into_failure());
    }
    let Some(value_type) = candidates.first() else {
        // An object type is declared, but it is no record.
        if scope
            .object_type_named(source.as_ref(), &form.domain.population.name)
            .is_some()
        {
            return Err(Found::Hyper(HyperCause::FiniteRecordWrongKind {
                name: form.domain.population.name.clone(),
                span: form.domain.population.span,
            })
            .into_failure());
        }
        return Err(Found::Hyper(HyperCause::FiniteRecordMissing {
            name: form.domain.population.name.clone(),
            span: form.domain.population.span,
        })
        .into_failure());
    };
    let ValueType::Composite(record) = value_type else {
        return Err(Found::Hyper(HyperCause::FiniteRecordWrongKind {
            name: form.domain.population.name.clone(),
            span: form.domain.population.span,
        })
        .into_failure());
    };
    let Some(record_declaration) = scope.types().composite(record.clone()) else {
        return Err(fault("finite-trace-record-is-admitted"));
    };
    let filament_semantic_value::declaration::CompositeShape::Record(record_fields) =
        record_declaration.shape()
    else {
        return Err(Found::Hyper(HyperCause::FiniteRecordWrongKind {
            name: form.domain.population.name.clone(),
            span: form.domain.population.span,
        })
        .into_failure());
    };

    let mut found = Vec::new();
    let mut names = BTreeSet::new();
    let mut quantifiers = Vec::with_capacity(form.quantifiers.len());
    let mut finite_traces = BTreeMap::new();
    let mut body_parameters = Vec::new();
    for quantifier in &form.quantifiers {
        if !names.insert(quantifier.variable.name.clone()) {
            found.push(Found::Hyper(HyperCause::FiniteVariableRepeated {
                name: quantifier.variable.name.clone(),
                span: quantifier.variable.span,
            }));
            continue;
        }
        let mut fields = BTreeMap::new();
        for field in record_fields {
            let slot = body_parameters.len();
            let field_name = field.name().to_owned();
            let value_type = field.value_type().clone();
            fields.insert(field_name.clone(), (slot, value_type.clone()));
            body_parameters.push((
                format!("{}.{}", quantifier.variable.name, field_name),
                value_type,
            ));
        }
        finite_traces.insert(quantifier.variable.name.clone(), fields);
        quantifiers.push(CheckedFiniteTraceQuantifier {
            kind: quantifier.kind,
            variable: quantifier.variable.name.clone(),
        });
    }
    earliest(found)?;

    let hyper_typing = HyperTyping {
        reserved_roots: names,
        finite_traces,
        ..HyperTyping::default()
    };
    let mut nodes_used = declarations.nodes_used.get();
    let body_location = Location::root(Origin::TypeDeclaration {
        name: format!("finite hyper {} body", form.name.name),
    });
    let mut typer = Typer::new(
        scope,
        declarations.signatures,
        declarations.checking_limits,
        &mut nodes_used,
        fsl_forms::ClauseKind::Invariant,
    )
    .with_cancel(declarations.cancel)
    .with_context(cx.reborrow(scope))
    .with_hyper(hyper_typing);
    let typed_body = typer
        .check_as(&form.body.expression, &ValueType::Boolean, &body_location)
        .map_err(|refusal| {
            body_refusal(
                refusal,
                &form.body.expression,
                &form.body.spans,
                &BTreeMap::new(),
                &BTreeMap::new(),
                scope,
            )
            .into_failure()
        })?;
    let body_slots = typer.slots();
    let body_formed_units = typer.into_formed_units();
    declarations.nodes_used.set(nodes_used);
    Ok(CheckedFiniteHyperClause {
        name: form.name.name.clone(),
        span: form.span,
        profile,
        domain_clock: form.domain.variable.name.clone(),
        record: record.clone(),
        bound: form.domain.bound,
        quantifiers,
        body: form.body.expression.clone(),
        body_spans: form.body.spans.clone(),
        typed_body,
        body_slots,
        body_formed_units,
        body_parameters,
        identity: None,
        occurrence: None,
    })
}

/// The trace variables of a clause, by name.
struct Variables<'f> {
    by_name: BTreeMap<&'f str, &'f CheckedQuantifier>,
}

impl Variables<'_> {
    fn alias_of(&self, name: &str) -> Option<&ModelAlias> {
        self.by_name.get(name).map(|quantifier| &quantifier.alias)
    }

    fn kind_of(&self, name: &str) -> Option<QuantifierKind> {
        self.by_name.get(name).map(|quantifier| quantifier.kind)
    }
}

fn check_behaviours<'a>(
    form: &HyperBehavioursForm,
    declarations: &HyperDeclarations<'a>,
    cx: &mut CheckContext<'a, HyperDeclarations<'a>>,
) -> Result<CheckedHyperClause, StageFailure<SemanticCheckRefusal>> {
    let temporal = &declarations.temporal;
    let scope = temporal.scope;
    let clause_index = declarations.behaviours_checked.get();
    declarations.behaviours_checked.set(clause_index + 1);
    let profile =
        super::temporal_clause::clause_profile(temporal.selections, &form.profile, form.span)
            .map_err(|cause| Found::Temporal(cause).into_failure())?;
    let mut found: Vec<Found> = Vec::new();

    let (quantifiers, fairness_spans) = checked_quantifiers(form, declarations, &mut found)?;
    let aliases = distinct_aliases(&quantifiers);
    let variables = Variables {
        by_name: quantifiers
            .iter()
            .map(|quantifier| (quantifier.variable.as_str(), quantifier))
            .collect(),
    };
    let parameters = checked_parameters(form, declarations, &aliases, &mut found);

    // The body: operators and intervals as the clause's profile checks them. A
    // clause under the event-position profile is bounded (FR-326): every
    // operator needs a closed interval. A fixed-sample or timestamped-event
    // clause records its profile and no form, and the infinite-trace profile
    // admits an unbounded operator.
    let mut temporal_causes: Vec<TemporalCause> = Vec::new();
    let reading = if profile == TemporalProfile::Timed {
        IntervalReading::TimedUnread
    } else {
        IntervalReading::Steps {
            bounded: profile == TemporalProfile::EventPositionFalseExtension,
        }
    };
    let (operators, _) = checked_operators(&form.body, &reading, &mut temporal_causes)?;
    found.extend(temporal_causes.into_iter().map(Found::Temporal));
    // A condition is lowered only when the clause's quantifiers and object
    // parameters resolved, and it checked clean before.
    let resolved = found.is_empty();
    let typing = lowering::Typing {
        scope,
        signatures: declarations.signatures,
        dispatch_tables: declarations.dispatch_tables,
        models: declarations.models,
        limits: declarations.checking_limits,
        cancel: declarations.cancel,
        unit: cx.source_owner().cloned(),
    };
    let trace_names: Vec<&str> = quantifiers
        .iter()
        .map(|quantifier| quantifier.variable.as_str())
        .collect();
    let parameter_names: Vec<&str> = parameters
        .iter()
        .map(|parameter| parameter.name.as_str())
        .collect();
    let slots = lowering::AtomSlots::of(
        &quantifiers
            .iter()
            .map(|quantifier| (quantifier.variable.as_str(), quantifier.alias.as_str()))
            .collect::<Vec<_>>(),
        &parameters
            .iter()
            .map(|parameter| {
                (
                    parameter.name.as_str(),
                    parameter.alias.as_str(),
                    parameter.object.clone(),
                )
            })
            .collect::<Vec<_>>(),
    );
    let first_trace = |parameter: &str| {
        let alias = parameters
            .iter()
            .find(|candidate| candidate.name == parameter)
            .map(|candidate| &candidate.alias)?;
        quantifiers
            .iter()
            .position(|quantifier| &quantifier.alias == alias)
    };
    let mut nodes = declarations.nodes_used.get();
    let mut atoms: BTreeMap<usize, lowering::AtomCondition> = BTreeMap::new();
    for (id, node) in form.body.iter() {
        if let TemporalNodeForm::Holds { condition, .. } = node {
            let mark = found.len();
            check_atom(
                &condition.expression,
                &condition.spans,
                &parameters,
                &variables,
                &mut found,
            );
            if resolved && found.len() == mark {
                let location =
                    lowering::hyper_location(clause_index, lowering::Site::Atom(id.index()));
                let locate = |at: &Location| lowering::span_at(&condition.spans, at);
                match lowering::lower_atom(
                    &typing,
                    &mut cx.reborrow(scope),
                    &mut nodes,
                    &location,
                    &slots,
                    (&parameter_names, &trace_names),
                    &first_trace,
                    (&condition.expression, &locate),
                ) {
                    Ok(lowered) => {
                        atoms.insert(id.index(), lowered);
                    }
                    Err(refused) => found.push(body_refusal_at(
                        *refused.refusal,
                        refused.span,
                        &condition.expression,
                        &condition.spans,
                        &parameters
                            .iter()
                            .map(|parameter| (parameter.name.clone(), parameter.object.clone()))
                            .collect(),
                        &BTreeMap::new(),
                        scope,
                    )),
                }
            }
        }
    }

    let match_mark = found.len();
    let (match_expression, drafts) = match &form.match_block {
        Some(block) => {
            let split = check_match(block, &variables, declarations, &mut found)?;
            (Some(block.expression.clone()), split)
        }
        None => (None, (Vec::new(), Vec::new())),
    };
    let (universal_drafts, existential_drafts) = drafts;
    let mut lowered_universal = Vec::new();
    let mut lowered_existential = Vec::new();
    if let (true, true, Some(block)) = (resolved, found.len() == match_mark, &form.match_block) {
        for (existential, drafts, lowered) in [
            (false, &universal_drafts, &mut lowered_universal),
            (true, &existential_drafts, &mut lowered_existential),
        ] {
            for (index, draft) in drafts.iter().enumerate() {
                let site = if existential {
                    lowering::Site::Existential(index)
                } else {
                    lowering::Site::Universal(index)
                };
                let location = lowering::hyper_location(clause_index, site);
                // A conjunct refuses at its own span, the span the first
                // typing pass names.
                let locate = |at: &Location| {
                    lowering::span_at_subtree(&block.expression, &block.spans, draft.root, at)
                };
                match lowering::lower_conjunct(
                    &typing,
                    &mut cx.reborrow(scope),
                    &mut nodes,
                    &location,
                    draft.root,
                    (&draft.slots, draft.labels.clone()),
                    (&block.expression, &locate),
                ) {
                    Ok(condition) => lowered.push(condition),
                    Err(refused) => found.push(body_refusal_at(
                        *refused.refusal,
                        refused.span,
                        &block.expression,
                        &block.spans,
                        &BTreeMap::new(),
                        &BTreeMap::new(),
                        scope,
                    )),
                }
            }
        }
    }
    declarations.nodes_used.set(nodes);

    let align_skip = checked_align_skip(form, &quantifiers, &aliases, declarations, &mut found);
    earliest(std::mem::take(&mut found))?;
    let predicates = |drafts: Vec<ConjunctDraft>,
                      lowered: Vec<lowering::ConjunctCondition>|
     -> Result<Vec<CheckedStepPredicate>, StageFailure<SemanticCheckRefusal>> {
        if drafts.len() != lowered.len() {
            return Err(fault("conjuncts-lowered"));
        }
        Ok(drafts
            .into_iter()
            .zip(lowered)
            .map(|(draft, condition)| CheckedStepPredicate {
                root: draft.root,
                span: draft.span,
                variables: draft.variables,
                reads: draft.reads,
                slots: draft.slots,
                condition,
            })
            .collect())
    };
    let mu_universal = predicates(universal_drafts, lowered_universal)?;
    let mu_existential = predicates(existential_drafts, lowered_existential)?;

    let intervals: BTreeMap<_, _> = operators
        .iter()
        .map(|operator| (operator.node, operator.interval.clone()))
        .collect();
    let body = build_formula(&form.body, &intervals)?;

    // FR-173: a body under the event-position profile meets every rule that
    // requires the safety fragment, because a closed finite trace decides its
    // truth (ADR-018 TP-2, CX-1); any other profile records no form.
    let form_class = match profile {
        TemporalProfile::InfiniteTrace => Some(classify(
            &quantifiers,
            form.align_skip.is_some(),
            in_safety_fragment(&body),
        )),
        TemporalProfile::EventPositionFalseExtension => {
            Some(classify(&quantifiers, form.align_skip.is_some(), true))
        }
        _ => None,
    };
    if let (Some(HyperForm::SingleExistential), Some(block)) = (&form_class, &form.match_block) {
        let span = form.match_span.unwrap_or(root_span(&block.spans));
        return Err(Found::Hyper(HyperCause::SingleExistentialMatch { span }).into_failure());
    }

    let copy_group = match form_class {
        Some(HyperForm::Universal | HyperForm::ProjectionAligned) => copy_group(
            &quantifiers,
            &form.body,
            match_expression.as_ref(),
            &mu_universal,
        ),
        _ => CopyGroup::default(),
    };

    let roots: Vec<ValueType> = parameters
        .iter()
        .map(|parameter| ValueType::Reference(parameter.object.clone()))
        .collect();
    let root_refs: Vec<&ValueType> = roots.iter().collect();
    let parameter_domains = classify_domains(&root_refs, scope.types(), temporal.position_limit)
        .map_err(|failure| match failure {
            ClassifyFailure::Limit(limit) => {
                super::temporal_clause::located(limit, temporal, form.span)
            }
            ClassifyFailure::Fault(fault) => StageFailure::Fault(fault),
        })?;
    let identity = identity(
        &aliases,
        &parameters,
        &quantifiers,
        &form.body,
        match_expression.as_ref(),
        (&mu_universal, &mu_existential),
        &align_skip,
    );
    Ok(CheckedHyperClause {
        name: form.name.name.clone(),
        span: form.span,
        profile,
        aliases,
        package_subject_models: None,
        parameters,
        quantifiers,
        match_expression,
        mu_universal,
        mu_existential,
        align_skip,
        operators,
        body,
        form: form_class,
        copy_group,
        claim: TemporalClaim::new(
            parameter_domains,
            profile == TemporalProfile::InfiniteTrace,
            true,
        ),
        identity,
        atom_slots: slots.slots().to_vec(),
        atoms,
        package_atoms: BTreeMap::new(),
        package_mu_universal: Vec::new(),
        package_mu_existential: Vec::new(),
        package_align_skip: Vec::new(),
        fairness_spans,
        occurrence: None,
    })
}

/// The quantifiers, each bound to its alias and its fairness set. A quantifier
/// with no alias, one naming no model and a constraint naming an operation of
/// another model push their refusals onto `found`.
/// The checked quantifiers and, per quantifier, the span of each written
/// fairness constraint that resolved.
type QuantifiersWithSpans = (Vec<CheckedQuantifier>, Vec<Vec<Span>>);

fn checked_quantifiers(
    form: &HyperBehavioursForm,
    declarations: &HyperDeclarations<'_>,
    found: &mut Vec<Found>,
) -> Result<QuantifiersWithSpans, StageFailure<SemanticCheckRefusal>> {
    let mut checked = Vec::with_capacity(form.quantifiers.len());
    let mut spans = Vec::with_capacity(form.quantifiers.len());
    let mut seen: Vec<&str> = Vec::new();
    for quantifier in &form.quantifiers {
        if seen.contains(&quantifier.variable.name.as_str()) {
            found.push(Found::Hyper(HyperCause::DuplicateName {
                name: quantifier.variable.name.clone(),
                span: quantifier.variable.span,
            }));
            continue;
        }
        seen.push(&quantifier.variable.name);
        let Some(alias) = &quantifier.alias else {
            found.push(Found::Hyper(HyperCause::QuantifierWithoutAlias {
                span: quantifier.span,
            }));
            continue;
        };
        if declarations.model_of(&alias.name).is_none() {
            found.push(Found::Hyper(HyperCause::UnresolvedAlias {
                alias: alias.name.clone(),
                span: alias.span,
            }));
            continue;
        }
        let (fairness, fairness_spans) =
            checked_fairness(quantifier, &alias.name, declarations, found);
        checked.push(CheckedQuantifier {
            kind: quantifier.kind,
            variable: quantifier.variable.name.clone(),
            alias: ModelAlias(alias.name.clone()),
            fairness,
        });
        spans.push(fairness_spans);
    }
    Ok((checked, spans))
}

/// A quantifier's fairness set (FR-172 "Fairness and profile"): each
/// constraint names an operation of the quantifier's own model.
fn checked_fairness(
    quantifier: &QuantifierForm,
    alias: &str,
    declarations: &HyperDeclarations<'_>,
    found: &mut Vec<Found>,
) -> (Vec<FairnessConstraint>, Vec<Span>) {
    let mut set: Vec<FairnessConstraint> = Vec::new();
    let mut spans: Vec<Span> = Vec::new();
    for written in &quantifier.fairness {
        match resolve_operation(declarations, alias, &written.operation) {
            Ok((operation, _)) => {
                let constraint = checked_constraint(written, operation);
                if !set.contains(&constraint) {
                    set.push(constraint);
                    spans.push(written.span);
                }
            }
            Err(cause) => found.push(Found::Temporal(cause)),
        }
    }
    (set, spans)
}

/// The operation `name` (`Alias::Type::operation`) names in the model of
/// `alias`, with its declaration. A name whose alias is another model's
/// resolves nothing.
fn resolve_operation<'s>(
    declarations: &HyperDeclarations<'s>,
    alias: &str,
    name: &NameForm,
) -> Result<
    (
        FairnessOperation,
        &'s crate::model::operation::OperationDeclaration,
    ),
    TemporalCause,
> {
    let scope = declarations.temporal.scope;
    let unresolved = || TemporalCause::UnresolvedFairnessOperation {
        name: name.name.clone(),
        span: name.span,
    };
    let segments: Vec<&str> = name.name.split("::").collect();
    let [written_alias, object, operation] = segments[..] else {
        return Err(unresolved());
    };
    if written_alias != alias {
        return Err(unresolved());
    }
    let object = declarations
        .object_type_named(&format!("{written_alias}::{object}"))
        .ok_or_else(unresolved)?;
    match scope.operations().resolve(scope.types(), object, operation) {
        OperationLookup::Declared {
            declaring,
            operation,
        } => Ok((
            FairnessOperation::new(declaring, operation.name().to_owned()),
            operation,
        )),
        OperationLookup::Missing => Err(unresolved()),
        OperationLookup::Ambiguous(_) => Err(TemporalCause::AmbiguousFairnessOperation {
            name: name.name.clone(),
            span: name.span,
        }),
    }
}

/// The distinct aliases of `quantifiers`, in order of first use.
fn distinct_aliases(quantifiers: &[CheckedQuantifier]) -> Vec<ModelAlias> {
    let mut aliases: Vec<ModelAlias> = Vec::new();
    for quantifier in quantifiers {
        if !aliases.contains(&quantifier.alias) {
            aliases.push(quantifier.alias.clone());
        }
    }
    aliases
}

/// The operation key of `operation` in the model of `alias`.
fn operation_key(
    declarations: &HyperDeclarations<'_>,
    alias: &str,
    operation: &FairnessOperation,
) -> Option<OperationKey> {
    let model = declarations.model_of(alias)?;
    Some(OperationKey {
        declaring: model.declaration_key(operation.declaring_type())?.clone(),
        operation: Identifier::new(operation.name()).ok()?,
    })
}

/// Each object parameter of a bound alias, with every population that
/// overlaps its type (FR-172 "Object parameters"). A type no population
/// overlaps is not refused.
#[implements("FR-172-AC-10", "FR-172-AC-11")]
fn checked_parameters(
    form: &HyperBehavioursForm,
    declarations: &HyperDeclarations<'_>,
    aliases: &[ModelAlias],
    found: &mut Vec<Found>,
) -> Vec<ObjectParameter> {
    let scope = declarations.temporal.scope;
    let mut checked = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    for parameter in &form.parameters {
        let name = parameter.name.name.clone();
        if seen.contains(&name.as_str()) {
            found.push(Found::Hyper(HyperCause::DuplicateName {
                name,
                span: parameter.name.span,
            }));
            continue;
        }
        seen.push(&parameter.name.name);
        let span = Span {
            start: parameter.name.span.start,
            end: parameter.value_type.span.end,
        };
        let TypeFormHead::Name(written) = &parameter.value_type.head else {
            found.push(Found::Hyper(HyperCause::ParameterNotAnObject {
                parameter: name,
                span,
            }));
            continue;
        };
        let alias = written
            .segments
            .first()
            .map(String::as_str)
            .unwrap_or_default();
        if !aliases.iter().any(|bound| bound.as_str() == alias) {
            found.push(Found::Hyper(HyperCause::UnboundParameterAlias {
                parameter: name,
                span,
            }));
            continue;
        }
        let Some(object) = declarations.object_type_named(&written.name) else {
            found.push(Found::Hyper(HyperCause::ParameterNotAnObject {
                parameter: name,
                span,
            }));
            continue;
        };
        checked.push(ObjectParameter {
            name,
            alias: ModelAlias(alias.to_owned()),
            populations: populations_overlapping(
                declarations.models,
                object.clone(),
                scope.types(),
            ),
            object,
        });
    }
    checked
}

/// One node of an expression with the span of its CST node and its parent.
pub(crate) struct Visit<'e> {
    pub(crate) node: ExprRef<'e>,
    pub(crate) span: Option<Span>,
    pub(crate) parent: Option<ExprRef<'e>>,
}

/// The span of the whole expression `spans` locates.
fn root_span(spans: &ExpressionSpans) -> Span {
    spans
        .span(spans.root())
        .unwrap_or(Span { start: 0, end: 0 })
}

/// Map a value-typer refusal to the source span it identifies and preserve
/// the hyper clause's public refusal categories.
fn body_refusal(
    refusal: SemanticCheckRefusal,
    expression: &Expression,
    spans: &ExpressionSpans,
    roots: &BTreeMap<String, EffectiveId>,
    execution_fields: &BTreeMap<String, BTreeSet<String>>,
    scope: &Scope,
) -> Found {
    let span = spans
        .span_at(&refusal.location)
        .or_else(|| spans.span(spans.root()))
        .unwrap_or(Span { start: 0, end: 0 });
    body_refusal_at(
        refusal,
        span,
        expression,
        spans,
        roots,
        execution_fields,
        scope,
    )
}

fn body_refusal_at(
    refusal: SemanticCheckRefusal,
    mut span: Span,
    expression: &Expression,
    spans: &ExpressionSpans,
    roots: &BTreeMap<String, EffectiveId>,
    execution_fields: &BTreeMap<String, BTreeSet<String>>,
    scope: &Scope,
) -> Found {
    if matches!(refusal.cause.as_ref(), CheckCause::ResourceExhausted(_)) {
        return Found::Raw(refusal, span);
    }
    let location = refusal.location.clone();
    let path = location.path();
    if matches!(
        refusal.cause.as_ref(),
        CheckCause::Unproved(Obligation::Nonzero)
    ) {
        if let Some(divisor_span) = unproved_nonzero_divisor_span(expression, spans, span) {
            span = divisor_span;
        }
    }
    let node_spans = spans.of_nodes(expression);
    let mut field = None;
    for depth in (0..=path.len()).rev() {
        let Some(id) = lowering::node_at(expression, &path[..depth]) else {
            continue;
        };
        if let ExprNode::Field {
            operand,
            field: name,
            ..
        } = expression.at(id).node()
        {
            field = Some((id, *operand, name.as_str()));
            break;
        }
    }
    let missing_member = field.and_then(|(id, operand, name)| {
        let mut operand = expression.at(operand);
        while let ExprNode::Field { operand: inner, .. } = operand.node() {
            operand = expression.at(*inner);
        }
        let ExprNode::Name(receiver) = operand.node() else {
            return None;
        };
        let object = roots.get(&receiver.name)?;
        if execution_fields
            .get(&receiver.name)
            .is_some_and(|fields| fields.contains(name))
        {
            return None;
        }
        let exists = scope.types().attribute(object.clone(), name).is_some();
        let legacy_execution_root = matches!(refusal.cause.as_ref(), CheckCause::MissingName(_));
        (!exists || legacy_execution_root).then(|| {
            span = node_spans
                .as_ref()
                .and_then(|spans| spans.get(id.index()))
                .copied()
                .unwrap_or(span);
            name.to_owned()
        })
    });
    let untyped = match refusal.cause.as_ref() {
        CheckCause::StateModel(state) => match &state.cause {
            CheckCause::UntypedMember(untyped) => Some((**untyped).clone()),
            _ => None,
        },
        CheckCause::UntypedMember(untyped) => Some((**untyped).clone()),
        _ => None,
    };
    if let Some(untyped) = untyped {
        return Found::Typed(
            HyperCause::BodyUntypedMember {
                owner: untyped.owner,
                member: untyped.member,
                locus: untyped.locus,
                span,
            },
            location,
        );
    }
    let missing_body = match (missing_member, &*refusal.cause) {
        (
            Some(name),
            CheckCause::MissingName(_) | CheckCause::IllTyped(_) | CheckCause::StateModel(_),
        ) => Some(HyperCause::BodyMissing { name, span }),
        _ => None,
    };
    let cause = match missing_body {
        Some(cause) => cause,
        None => match *refusal.cause {
            CheckCause::MissingName(name) => HyperCause::BodyMissing { name, span },
            CheckCause::MissingQualifiedName(name) => HyperCause::BodyMissing {
                name: name.name,
                span,
            },
            CheckCause::MissingSegment { name, .. } => HyperCause::BodyMissing { name, span },
            CheckCause::AmbiguousName { name, .. } => HyperCause::BodyShadows { name, span },
            CheckCause::IllTyped(filament_exact::IllTypedCause::AmbiguousLiteral) => {
                HyperCause::BodyAmbiguousLiteral { span }
            }
            CheckCause::Unproved(obligation) => HyperCause::BodyUnproved { obligation, span },
            CheckCause::Hyper(_) => HyperCause::BodyUnsupported { span },
            CheckCause::UnsupportedNavigation(_)
            | CheckCause::ObjectReadInValueInvariant
            | CheckCause::PopulationFormOutsideRefinement
            | CheckCause::PopulationFormNotChecked { .. } => HyperCause::BodyUnsupported { span },
            CheckCause::ProfileProhibitedOperator(_) => HyperCause::BodyIllTyped { span },
            _ => HyperCause::BodyIllTyped { span },
        },
    };
    Found::Typed(cause, location)
}

/// The divisor expression for the division at the exact failed occurrence.
fn unproved_nonzero_divisor_span(
    expression: &Expression,
    spans: &ExpressionSpans,
    occurrence: Span,
) -> Option<Span> {
    let node_spans = spans.of_nodes(expression)?;
    let mut pending = vec![expression.root_id()];
    while let Some(id) = pending.pop() {
        if node_spans.get(id.index()).copied() != Some(occurrence) {
            pending.extend(expression.at(id).node().children());
            continue;
        }
        let node = expression.at(id).node();
        if let ExprNode::Binary {
            operator:
                BinaryOperator::Divide
                | BinaryOperator::IntegerDiv
                | BinaryOperator::IntegerRem
                | BinaryOperator::IntegerMod,
            right,
            ..
        } = node
        {
            return node_spans.get(right.index()).copied();
        }
        pending.extend(node.children());
    }
    None
}

/// A body fault as the cause it is reported as.
/// Visit every node of `expression` in source order, on an explicit stack.
pub(crate) fn walk<'e>(
    expression: &'e Expression,
    spans: &ExpressionSpans,
    mut visit: impl FnMut(&Visit<'e>),
) {
    let mut pending: Vec<(ExprRef<'e>, Option<SpanId>, Option<ExprRef<'e>>)> =
        vec![(expression.root(), Some(spans.root()), None)];
    while let Some((node, located, parent)) = pending.pop() {
        visit(&Visit {
            node,
            span: located.and_then(|id| spans.span(id)),
            parent,
        });
        for (index, child) in node.children().into_iter().enumerate().rev() {
            pending.push((
                child,
                located.and_then(|id| spans.child(id, index)),
                Some(node),
            ));
        }
    }
}

/// The operand a member-read link continues the chain through.
fn chain_operand(node: &ExprNode) -> Option<ExprId> {
    match node {
        ExprNode::Field { operand, .. } | ExprNode::Deref(operand) => Some(*operand),
        ExprNode::Dispatch { receiver, .. } => Some(*receiver),
        _ => None,
    }
}

/// The name a member-read chain starts at, when it is one.
fn read_root<'e>(mut node: ExprRef<'e>) -> Option<&'e str> {
    loop {
        match node.node() {
            ExprNode::Name(name) => return Some(name.name.as_str()),
            other => node = node.at(chain_operand(other)?),
        }
    }
}

/// FR-172 "Indexed atoms and step labels": every model member read in a body
/// atom is enclosed by exactly one trace variable, `e @ t`, and `@ t` scopes
/// over every read of `e` that no inner `@` encloses. A member read is the
/// field selection of a chain whose root is an object parameter, and a field
/// selection on a `deref`, whatever its root. The trace variable is bound to
/// the model that declares the parameter the read is rooted at.
fn check_atom(
    expression: &Expression,
    spans: &ExpressionSpans,
    parameters: &[ObjectParameter],
    variables: &Variables<'_>,
    found: &mut Vec<Found>,
) {
    let parameter = |name: &str| parameters.iter().find(|parameter| parameter.name == name);
    let enclosing = lowering::enclosing_reads(expression);
    let mut located: Vec<Option<Span>> = vec![None; expression.len()];
    walk(expression, spans, |visit| {
        if let Some(slot) = located.get_mut(visit.node.id().index()) {
            *slot = visit.span;
        }
    });
    let mut indexed: Vec<ExprId> = Vec::new();
    let mut touched: Vec<ExprId> = Vec::new();
    walk(expression, spans, |visit| {
        let Some(span) = visit.span else {
            return;
        };
        let id = visit.node.id();
        let around = enclosing.get(id.index()).copied().flatten();
        match visit.node.node() {
            ExprNode::StepLabel { .. } | ExprNode::Stutter => {
                found.push(Found::Hyper(HyperCause::StepLabelInBody { span }));
            }
            ExprNode::Indexed { trace, .. } => {
                if variables.alias_of(trace).is_none() {
                    found.push(Found::Hyper(HyperCause::UnknownTrace {
                        name: trace.clone(),
                        span,
                    }));
                    return;
                }
                indexed.push(id);
            }
            ExprNode::Name(name) if parameter(&name.name).is_some() => {
                touched.extend(around);
            }
            ExprNode::ReferenceLiteral { .. } => {
                // W38: an indexed reference literal is a component-bound
                // constant or created-object lookup, not a model-member read.
                // It still supplies the enclosing `@ trace` component.
                touched.extend(around);
            }
            other => {
                let root_parameter = read_root(visit.node).and_then(parameter);
                let reads_member = match other {
                    ExprNode::Field { operand, .. } => {
                        root_parameter.is_some()
                            || matches!(visit.node.at(*operand).node(), ExprNode::Deref(_))
                    }
                    ExprNode::Deref(_) => true,
                    _ => false,
                };
                let continues = visit.parent.is_some_and(|parent| {
                    chain_operand(parent.node()) == Some(id)
                        || matches!(parent.node(), ExprNode::Indexed { read, .. } if *read == id)
                });
                if !reads_member {
                    return;
                }
                match around {
                    None if !continues => {
                        found.push(Found::Hyper(HyperCause::UnindexedRead { span }));
                    }
                    None => {}
                    Some(read) => {
                        touched.push(read);
                        let trace_alias = match expression.at(read).node() {
                            ExprNode::Indexed { trace, .. } => variables.alias_of(trace),
                            _ => None,
                        };
                        if let (Some(owner), Some(alias)) = (root_parameter, trace_alias) {
                            if &owner.alias != alias {
                                let at = located.get(read.index()).copied().flatten();
                                found.push(Found::Hyper(HyperCause::MismatchedTrace {
                                    span: at.unwrap_or(span),
                                }));
                            }
                        }
                    }
                }
            }
        }
    });
    for read in indexed {
        if !touched.contains(&read) {
            if let Some(span) = located.get(read.index()).copied().flatten() {
                found.push(Found::Hyper(HyperCause::MismatchedTrace { span }));
            }
        }
    }
}

/// One top-level conjunct of a `match` block, checked for its reads and not
/// yet lowered.
struct ConjunctDraft {
    root: ExprId,
    span: Span,
    variables: Vec<String>,
    reads: Vec<StepRead>,
    slots: Vec<StepRead>,
    /// The operation text of each label constant the conjunct writes.
    labels: BTreeMap<String, String>,
}

/// What a qualified name in a `match` conjunct resolves to.
enum Qualified {
    /// An operation of the model of the alias written in the name.
    Operation(String, OperationKey),
    /// A member of an object type of a model: a state read.
    Member,
    /// A name of a bound model that names neither.
    Nothing,
    /// Not a name of that form.
    Other,
}

/// What `name` (`Alias::Type::member`) resolves to (FR-172 "Match").
fn qualify(declarations: &HyperDeclarations<'_>, name: &NameForm) -> Qualified {
    let scope = declarations.temporal.scope;
    let segments: Vec<&str> = name.name.split("::").collect();
    let [alias, object, member] = segments[..] else {
        return Qualified::Other;
    };
    if declarations.model_of(alias).is_none() {
        return Qualified::Other;
    }
    if let Ok((operation, _)) = resolve_operation(declarations, alias, name) {
        return match operation_key(declarations, alias, &operation) {
            Some(key) => Qualified::Operation(alias.to_owned(), key),
            None => Qualified::Nothing,
        };
    }
    let is_member = declarations
        .object_type_named(&format!("{alias}::{object}"))
        .is_some_and(|object| scope.types().attribute(object, member).is_some());
    if is_member {
        Qualified::Member
    } else {
        Qualified::Nothing
    }
}

/// The top-level conjuncts of a `match` block, left to right, each with the
/// span node that locates it: the one split `check_match` and
/// [`conjunct_spans`] share.
fn split_conjuncts(block: &fsl_forms::ExpressionForm) -> Vec<(ExprRef<'_>, Option<SpanId>)> {
    let mut conjuncts = Vec::new();
    let mut pending = vec![(block.expression.root(), Some(block.spans.root()))];
    while let Some((node, located)) = pending.pop() {
        match node.node() {
            ExprNode::Binary {
                operator: BinaryOperator::And,
                left,
                right,
            } => {
                pending.push((
                    node.at(*right),
                    located.and_then(|id| block.spans.child(id, 1)),
                ));
                pending.push((
                    node.at(*left),
                    located.and_then(|id| block.spans.child(id, 0)),
                ));
            }
            _ => conjuncts.push((node, located)),
        }
    }
    conjuncts
}

/// Whether the conjunct rooted at `node` reads the step of a trace variable
/// for which `existential` holds (ADR-023 HM-3): the one classification that
/// splits `mu` into `mu_U` and `mu_E`.
fn reads_existential(node: ExprRef<'_>, existential: impl Fn(&str) -> bool) -> bool {
    let mut subtree = vec![node];
    while let Some(current) = subtree.pop() {
        if let ExprNode::StepLabel { trace, .. } = current.node() {
            if existential(trace) {
                return true;
            }
        }
        subtree.extend(current.children());
    }
    false
}

/// The spans of the `match` conjuncts of `form`: the universal ones and the
/// existential ones, each in source order, split and classified as
/// [`check_match`] does.
pub(crate) fn conjunct_spans(form: &fsl_forms::HyperBehavioursForm) -> (Vec<Span>, Vec<Span>) {
    let Some(block) = &form.match_block else {
        return (Vec::new(), Vec::new());
    };
    let (mut universal, mut existential) = (Vec::new(), Vec::new());
    for (node, located) in split_conjuncts(block) {
        let Some(span) = located.and_then(|id| block.spans.span(id)) else {
            continue;
        };
        let exists = reads_existential(node, |name| {
            form.quantifiers.iter().any(|quantifier| {
                quantifier.kind == QuantifierKind::Exists && quantifier.variable.name == name
            })
        });
        if exists {
            existential.push(span);
        } else {
            universal.push(span);
        }
    }
    (universal, existential)
}

/// The expression span trees of the `match` conjuncts of `form`, rooted at
/// each conjunct and classified as [`conjunct_spans`] does: the universal
/// ones and the existential ones, each in source order.
pub(crate) fn conjunct_trees(
    form: &fsl_forms::HyperBehavioursForm,
) -> (
    Vec<fsl_forms::ExpressionSpans>,
    Vec<fsl_forms::ExpressionSpans>,
) {
    let Some(block) = &form.match_block else {
        return (Vec::new(), Vec::new());
    };
    let (mut universal, mut existential) = (Vec::new(), Vec::new());
    for (node, located) in split_conjuncts(block) {
        let Some(tree) = located.and_then(|id| block.spans.subtree(id)) else {
            continue;
        };
        let exists = reads_existential(node, |name| {
            form.quantifiers.iter().any(|quantifier| {
                quantifier.kind == QuantifierKind::Exists && quantifier.variable.name == name
            })
        });
        if exists {
            existential.push(tree);
        } else {
            universal.push(tree);
        }
    }
    (universal, existential)
}

/// FR-172 "Match": `mu` reads step labels only, and splits into its top-level
/// conjuncts (ADR-023 HM-3): the ones that read universal variables only, and
/// the ones that read an existential variable.
#[allow(clippy::type_complexity)]
fn check_match(
    block: &fsl_forms::ExpressionForm,
    variables: &Variables<'_>,
    declarations: &HyperDeclarations<'_>,
    found: &mut Vec<Found>,
) -> Result<(Vec<ConjunctDraft>, Vec<ConjunctDraft>), StageFailure<SemanticCheckRefusal>> {
    let expression = &block.expression;
    let conjuncts = split_conjuncts(block);
    let mut parents: Vec<Option<ExprId>> = vec![None; expression.len()];
    for node in expression.iter() {
        for child in node.node().children() {
            if let Some(slot) = parents.get_mut(child.index()) {
                *slot = Some(node.id());
            }
        }
    }
    let mut universal = Vec::new();
    let mut existential = Vec::new();
    for (conjunct, located) in conjuncts {
        let span = located
            .and_then(|id| block.spans.span(id))
            .ok_or_else(|| fault("conjunct-has-span"))?;
        let mut reads = Vec::new();
        let mut variable_names: Vec<String> = Vec::new();
        let mut labels: BTreeMap<String, String> = BTreeMap::new();
        let mut subtree = vec![(conjunct, located)];
        let found_before = found.len();
        while let Some((node, located)) = subtree.pop() {
            let at = located.and_then(|id| block.spans.span(id)).unwrap_or(span);
            match node.node() {
                ExprNode::StepLabel { trace, label } => {
                    note_variable(&mut variable_names, trace);
                    match step_read(trace, label, variables, declarations, at) {
                        Ok(read) => reads.push(read),
                        Err(cause) => found.push(Found::Hyper(cause)),
                    }
                    if matches!(label, StepLabelForm::Operation)
                        && !label_compared(node, trace, &parents, variables, declarations)
                    {
                        // The operation is misused by the comparison it
                        // sits in, so the conjunct is the refused span.
                        found.push(Found::Hyper(HyperCause::BodyIllTyped { span }));
                    }
                }
                ExprNode::Stutter => reads.push(StepRead::Stutter),
                ExprNode::Name(name) => match qualify(declarations, name) {
                    Qualified::Operation(alias, key) => {
                        if label_constant_of(node, &alias, &parents, variables) {
                            let operation_text = operation_text(&key).map_err(|_| {
                                StageFailure::Fault(crate::fault::internal(
                                    "S3",
                                    "canonical-declaration-identity-encoding-failed",
                                ))
                            })?;
                            labels.insert(name.name.clone(), operation_text);
                        } else {
                            found.push(Found::Hyper(HyperCause::BodyIllTyped { span: at }));
                        }
                    }
                    Qualified::Nothing => found.push(Found::Hyper(HyperCause::BodyMissing {
                        name: name.name.clone(),
                        span: at,
                    })),
                    Qualified::Member | Qualified::Other => {
                        found.push(Found::Hyper(HyperCause::MatchReadsState { span: at }));
                    }
                },
                ExprNode::Boolean(_)
                | ExprNode::Absent
                | ExprNode::Null
                | ExprNode::Integer(_)
                | ExprNode::Float32(_)
                | ExprNode::Float64(_)
                | ExprNode::Rational(..)
                | ExprNode::DecimalValue { .. }
                | ExprNode::Quantity(_)
                | ExprNode::String(_)
                | ExprNode::ReferenceLiteral { .. }
                | ExprNode::Binary { .. }
                | ExprNode::Not(_)
                | ExprNode::Negate(_)
                | ExprNode::Power { .. }
                | ExprNode::If { .. }
                | ExprNode::Present(_)
                | ExprNode::Value(_)
                | ExprNode::Call { .. } => {}
                ExprNode::Case(_)
                | ExprNode::Let { .. }
                | ExprNode::Field { .. }
                | ExprNode::Deref(_)
                | ExprNode::Ref(_)
                | ExprNode::Select { .. }
                | ExprNode::Index { .. }
                | ExprNode::Record { .. }
                | ExprNode::Collection { .. }
                | ExprNode::Map { .. }
                | ExprNode::Convert { .. }
                | ExprNode::Query { .. }
                | ExprNode::Flatten(_)
                | ExprNode::Accumulate { .. }
                | ExprNode::Count { .. }
                | ExprNode::Sum { .. }
                | ExprNode::Population { .. }
                | ExprNode::Seq { .. }
                | ExprNode::Size { .. }
                | ExprNode::Contains { .. }
                | ExprNode::DropFirst(_)
                | ExprNode::RemoveOne { .. }
                | ExprNode::AllInstances { .. }
                | ExprNode::Lookup { .. }
                | ExprNode::Dispatch { .. }
                | ExprNode::Pre(_)
                | ExprNode::SelfRef
                | ExprNode::Result
                | ExprNode::Reaches { .. }
                | ExprNode::Indexed { .. }
                | ExprNode::ProtocolReference { .. } => {
                    found.push(Found::Hyper(HyperCause::MatchReadsState { span: at }));
                }
                #[cfg(seam_probe)]
                ExprNode::__SeamProbe => {}
            }
            for (index, child) in node.children().into_iter().enumerate().rev() {
                subtree.push((child, located.and_then(|id| block.spans.child(id, index))));
            }
        }
        // A label misused by the form around it is `ill_typed`; the state
        // reads of that same form are not reported beside it.
        if found[found_before..]
            .iter()
            .any(|f| matches!(f, Found::Hyper(HyperCause::BodyIllTyped { .. })))
        {
            let mut index = 0;
            found.retain(|f| {
                let keep = index < found_before
                    || !matches!(f, Found::Hyper(HyperCause::MatchReadsState { .. }));
                index += 1;
                keep
            });
        }
        let existential_conjunct = reads_existential(conjunct, |name| {
            variables.kind_of(name) == Some(QuantifierKind::Exists)
        });
        let mut slots: Vec<StepRead> = Vec::new();
        for read in &reads {
            if !matches!(read, StepRead::Stutter) && !slots.contains(read) {
                slots.push(read.clone());
            }
        }
        let draft = ConjunctDraft {
            root: conjunct.id(),
            span,
            variables: variable_names,
            reads,
            slots,
            labels,
        };
        if existential_conjunct {
            existential.push(draft);
        } else {
            universal.push(draft);
        }
    }
    Ok((universal, existential))
}

/// Whether the operation label `node` of `trace` is compared as FR-172
/// "Match" admits: by `=` or `!=` with the label of a trace variable over the
/// same model, `stutter`, or a label constant of that model.
fn label_compared(
    node: ExprRef<'_>,
    trace: &str,
    parents: &[Option<ExprId>],
    variables: &Variables<'_>,
    declarations: &HyperDeclarations<'_>,
) -> bool {
    let Some(alias) = variables.alias_of(trace) else {
        return true;
    };
    let Some(parent) = parents.get(node.id().index()).copied().flatten() else {
        return false;
    };
    let ExprNode::Binary {
        operator: BinaryOperator::Equal | BinaryOperator::NotEqual,
        left,
        right,
    } = node.tree().at(parent).node()
    else {
        return false;
    };
    let other = if *left == node.id() { *right } else { *left };
    match node.tree().at(other).node() {
        ExprNode::Stutter => true,
        ExprNode::StepLabel {
            trace: other,
            label: StepLabelForm::Operation,
        } => variables.alias_of(other) == Some(alias),
        // A name that is no operation is refused as the state read or the
        // missing name it is, not as a misused label.
        ExprNode::Name(name) => match qualify(declarations, name) {
            Qualified::Operation(written, _) => written == alias.as_str(),
            Qualified::Nothing | Qualified::Member | Qualified::Other => true,
        },
        _ => false,
    }
}

/// Whether the label constant `node` of the model `alias` is written as
/// FR-172 "Match" admits: an operand of `=` or `!=` whose other operand is
/// the operation label of a trace variable bound to that alias.
fn label_constant_of(
    node: ExprRef<'_>,
    alias: &str,
    parents: &[Option<ExprId>],
    variables: &Variables<'_>,
) -> bool {
    let Some(parent) = parents.get(node.id().index()).copied().flatten() else {
        return false;
    };
    let ExprNode::Binary {
        operator: BinaryOperator::Equal | BinaryOperator::NotEqual,
        left,
        right,
    } = node.tree().at(parent).node()
    else {
        return false;
    };
    let other = if *left == node.id() { *right } else { *left };
    matches!(
        node.tree().at(other).node(),
        ExprNode::StepLabel { trace, label: StepLabelForm::Operation }
            if variables.alias_of(trace).is_some_and(|bound| bound.as_str() == alias)
    )
}

fn note_variable(names: &mut Vec<String>, name: &str) {
    if !names.iter().any(|known| known == name) {
        names.push(name.to_owned());
    }
}

/// The typed read of a step label (FR-172 "Indexed atoms and step labels").
fn step_read(
    trace: &str,
    label: &StepLabelForm,
    variables: &Variables<'_>,
    declarations: &HyperDeclarations<'_>,
    span: Span,
) -> Result<StepRead, HyperCause> {
    let alias = variables
        .alias_of(trace)
        .ok_or_else(|| HyperCause::UnknownTrace {
            name: trace.to_owned(),
            span,
        })?;
    match label {
        StepLabelForm::Operation => Ok(StepRead::Operation {
            trace: trace.to_owned(),
        }),
        StepLabelForm::Receiver => Ok(StepRead::Receiver {
            trace: trace.to_owned(),
            object: receiver_object(declarations, alias.as_str())
                .ok_or(HyperCause::MatchReadsState { span })?,
        }),
        StepLabelForm::Argument {
            operation,
            parameter,
        } => {
            let unresolved = || HyperCause::UnresolvedStepLabel {
                operation: operation.clone(),
                span,
            };
            let name = NameForm {
                name: format!("{}::{operation}", alias.as_str()),
                segments: vec![alias.as_str().to_owned(), operation.clone()].into(),
                span,
            };
            let (resolved, declaration) =
                resolve_operation(declarations, alias.as_str(), &name).map_err(|_| unresolved())?;
            let index = declaration
                .parameters()
                .iter()
                .position(|(declared, _)| declared == parameter)
                .ok_or_else(unresolved)?;
            let (_, value_type) = &declaration.parameters()[index];
            if !decodable_argument(value_type) {
                return Err(HyperCause::BodyUnsupported { span });
            }
            Ok(StepRead::Argument(Box::new(ArgumentRead {
                trace: trace.to_owned(),
                operation: operation_key(declarations, alias.as_str(), &resolved)
                    .ok_or_else(unresolved)?,
                written: operation.clone(),
                parameter: parameter.clone(),
                index,
                parameter_type: value_type.clone(),
            })))
        }
    }
}

/// The one object type that declares every operation of the model of `alias`
/// that has a receiver (FSpec FR-395 "Step labels"); `None` when those
/// operations are declared by more than one type, or by none.
fn receiver_object(declarations: &HyperDeclarations<'_>, alias: &str) -> Option<EffectiveId> {
    let model = declarations.model_of(alias)?;
    let objects: Vec<&filament_checked::key::DeclarationKey> =
        model.object_types().map(|(key, _)| key).collect();
    let mut declaring: Vec<EffectiveId> = Vec::new();
    for operation in model.model_index().operations() {
        if !objects.contains(&&operation.owner) {
            continue;
        }
        let owner = model.effective_id(&operation.owner)?;
        if !declaring.contains(&owner) {
            declaring.push(owner);
        }
    }
    match declaring.as_slice() {
        [only] => Some(only.clone()),
        _ => None,
    }
}

/// FR-172 "Align skip": each entry names an operation of a bound alias's
/// model, once; the list is not empty; and no variable of the clause has a
/// fairness constraint (ADR-023 PA-1, PA-3). The parser admits an empty list
/// so this stage can return the specified located refusal.
fn checked_align_skip(
    form: &HyperBehavioursForm,
    quantifiers: &[CheckedQuantifier],
    aliases: &[ModelAlias],
    declarations: &HyperDeclarations<'_>,
    found: &mut Vec<Found>,
) -> Vec<OperationKey> {
    let Some(skip) = &form.align_skip else {
        return Vec::new();
    };
    if skip.operations.is_empty() {
        found.push(Found::Hyper(HyperCause::AlignSkipEmpty { span: skip.span }));
    }
    let mut keys: Vec<OperationKey> = Vec::new();
    for entry in &skip.operations {
        let alias = entry.name.split("::").next().unwrap_or_default();
        if !aliases.iter().any(|bound| bound.as_str() == alias) {
            found.push(Found::Hyper(HyperCause::AlignSkipUnbound {
                span: entry.span,
            }));
            continue;
        }
        let key = resolve_operation(declarations, alias, entry)
            .ok()
            .and_then(|(operation, _)| operation_key(declarations, alias, &operation));
        match key {
            None => found.push(Found::Hyper(HyperCause::AlignSkipUnbound {
                span: entry.span,
            })),
            Some(key) if keys.contains(&key) => {
                found.push(Found::Hyper(HyperCause::AlignSkipRepeated {
                    span: entry.span,
                }));
            }
            Some(key) => keys.push(key),
        }
    }
    if quantifiers
        .iter()
        .any(|quantifier| !quantifier.fairness.is_empty())
    {
        for written in form
            .quantifiers
            .iter()
            .flat_map(|quantifier| &quantifier.fairness)
        {
            found.push(Found::Hyper(HyperCause::AlignSkipFairness {
                span: written.span,
            }));
        }
    }
    keys
}

/// The form of a clause over `behaviours` under infinite-trace (ADR-023 section
/// 3, in the order FR-173 states).
fn classify(quantifiers: &[CheckedQuantifier], aligned: bool, safety: bool) -> HyperForm {
    classify_facts(quantifiers, aligned, safety)
}

trait QuantifierFacts {
    fn kind(&self) -> QuantifierKind;
    fn has_fairness(&self) -> bool;
}

impl QuantifierFacts for CheckedQuantifier {
    fn kind(&self) -> QuantifierKind {
        self.kind
    }

    fn has_fairness(&self) -> bool {
        !self.fairness.is_empty()
    }
}

impl QuantifierFacts for (QuantifierKind, bool) {
    fn kind(&self) -> QuantifierKind {
        self.0
    }

    fn has_fairness(&self) -> bool {
        self.1
    }
}

fn classify_facts<Q: QuantifierFacts>(quantifiers: &[Q], aligned: bool, safety: bool) -> HyperForm {
    let any_exists = quantifiers
        .iter()
        .any(|quantifier| quantifier.kind() == QuantifierKind::Exists);
    if quantifiers.len() == 1 && quantifiers[0].kind() == QuantifierKind::Exists && !aligned {
        return HyperForm::SingleExistential;
    }
    let first_exists = quantifiers
        .iter()
        .position(|quantifier| quantifier.kind() == QuantifierKind::Exists);
    let last_forall = quantifiers
        .iter()
        .rposition(|quantifier| quantifier.kind() == QuantifierKind::Forall);
    if first_exists
        .zip(last_forall)
        .is_some_and(|(exists, forall)| exists < forall)
    {
        return HyperForm::Other {
            reason: HyperUnsupported::ExistentialBeforeUniversal,
        };
    }
    let existential_fairness = quantifiers
        .iter()
        .any(|quantifier| quantifier.kind() == QuantifierKind::Exists && quantifier.has_fairness());
    if any_exists && quantifiers.len() >= 2 && (!safety || existential_fairness) {
        return HyperForm::Other {
            reason: HyperUnsupported::ExistentialOutsideSafety,
        };
    }
    if aligned && (any_exists || !safety) {
        return HyperForm::Other {
            reason: HyperUnsupported::ProjectionOutsideSafety,
        };
    }
    match (any_exists, aligned) {
        (false, true) => HyperForm::ProjectionAligned,
        (false, false) => HyperForm::Universal,
        (true, _) => HyperForm::ForallExistsSafety,
    }
}

// ---------------------------------------------------------------------------
// Normal form, copy-swap and identity (FR-174, ADR-023 HV-7)
// ---------------------------------------------------------------------------

/// The encoding of one subtree in the normal form of FR-174: the operands of
/// `and`, `or`, `=` and `!=` sorted by their encodings, nested `and` and `or`
/// flattened, and every other node in place. `Associative` keeps its operands
/// apart so a parent of the same operator can flatten them.
#[derive(Clone)]
enum Encoded {
    Plain(Vec<u8>),
    Associative(u8, Vec<Vec<u8>>),
}

impl Encoded {
    fn into_bytes(self) -> Vec<u8> {
        match self {
            Self::Plain(bytes) => bytes,
            Self::Associative(tag, operands) => node_bytes(&[tag], &operands),
        }
    }
}

/// `tag`, then each of `parts` length-prefixed.
pub(super) fn node_bytes(tag: &[u8], parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    push_segment(&mut out, tag);
    out.extend_from_slice(&u64::try_from(parts.len()).unwrap_or(u64::MAX).to_be_bytes());
    for part in parts {
        push_segment(&mut out, part);
    }
    out
}

fn push_segment(out: &mut Vec<u8>, segment: &[u8]) {
    out.extend_from_slice(
        &u64::try_from(segment.len())
            .unwrap_or(u64::MAX)
            .to_be_bytes(),
    );
    out.extend_from_slice(segment);
}

fn text_segment(text: &str) -> Vec<u8> {
    text.as_bytes().to_vec()
}

/// The trace variables `a` and `b` exchanged, or none.
#[derive(Clone, Copy)]
struct Swap<'s>(Option<(&'s str, &'s str)>, Option<&'s str>);

impl Swap<'_> {
    fn apply(&self, trace: &str) -> String {
        match self.0 {
            Some((first, second)) if trace == first => second.to_owned(),
            Some((first, second)) if trace == second => first.to_owned(),
            _ => trace.to_owned(),
        }
    }
}

/// The nodes whose encoding cannot be compared under a swap: they bind names or
/// carry a payload this normal form leaves in place, so a trace variable
/// inside one makes the clause not provably symmetric.
fn is_opaque(node: &ExprNode) -> bool {
    match node {
        ExprNode::Case(_)
        | ExprNode::Let { .. }
        | ExprNode::Record { .. }
        | ExprNode::Collection { .. }
        | ExprNode::Map { .. }
        | ExprNode::Convert { .. }
        | ExprNode::Query { .. }
        | ExprNode::Flatten(_)
        | ExprNode::Accumulate { .. }
        | ExprNode::Count { .. }
        | ExprNode::Sum { .. }
        | ExprNode::Population { .. }
        | ExprNode::Seq { .. }
        | ExprNode::AllInstances { .. }
        | ExprNode::Lookup { .. }
        | ExprNode::Dispatch { .. }
        | ExprNode::Quantity(_)
        | ExprNode::ReferenceLiteral { .. }
        | ExprNode::Power { .. }
        | ExprNode::Reaches { .. }
        | ExprNode::ProtocolReference { .. } => true,
        ExprNode::Boolean(_)
        | ExprNode::Absent
        | ExprNode::Null
        | ExprNode::Integer(_)
        | ExprNode::Float32(_)
        | ExprNode::Float64(_)
        | ExprNode::Rational(..)
        | ExprNode::DecimalValue { .. }
        | ExprNode::String(_)
        | ExprNode::Name(_)
        | ExprNode::If { .. }
        | ExprNode::Binary { .. }
        | ExprNode::Negate(_)
        | ExprNode::Not(_)
        | ExprNode::Field { .. }
        | ExprNode::Present(_)
        | ExprNode::Value(_)
        | ExprNode::Deref(_)
        | ExprNode::Ref(_)
        | ExprNode::Select { .. }
        | ExprNode::Index { .. }
        | ExprNode::Call { .. }
        | ExprNode::Size { .. }
        | ExprNode::Contains { .. }
        | ExprNode::DropFirst(_)
        | ExprNode::RemoveOne { .. }
        | ExprNode::Pre(_)
        | ExprNode::SelfRef
        | ExprNode::Result
        | ExprNode::Indexed { .. }
        | ExprNode::StepLabel { .. }
        | ExprNode::Stutter => false,
        #[cfg(seam_probe)]
        ExprNode::__SeamProbe => false,
    }
}

/// The normal form of `expression` under `swap`: the encoding of its root and
/// of each node in `keep`, and whether an opaque node reads a trace variable.
/// Each node's children precede it in the arena, so one forward pass
/// encodes every node from its children's encodings.
struct Encodings {
    root: Vec<u8>,
    kept: Vec<Vec<u8>>,
    opaque_mention: bool,
}

fn encode_expression(expression: &Expression, swap: Swap<'_>, keep: &[ExprId]) -> Encodings {
    let mut encoded: Vec<Option<Encoded>> = Vec::with_capacity(expression.len());
    let mut mentions: Vec<bool> = Vec::with_capacity(expression.len());
    let mut kept: Vec<Vec<u8>> = vec![Vec::new(); keep.len()];
    let mut opaque_mention = false;
    for node in expression.iter() {
        let children = node.node().children();
        let operands: Vec<Encoded> = children
            .iter()
            .filter_map(|child| {
                let slot = encoded.get_mut(child.index())?;
                if keep.contains(child) {
                    slot.clone()
                } else {
                    slot.take()
                }
            })
            .collect();
        let child_mentions = children
            .iter()
            .any(|child| mentions.get(child.index()).copied().unwrap_or(false));
        if is_opaque(node.node()) && child_mentions {
            opaque_mention = true;
        }
        let value = match node.node() {
            ExprNode::Binary { operator, .. } if operands.len() == 2 => {
                let (tag, commutes) = binary_tag(*operator);
                match commutes {
                    Commutes::Associative => Encoded::Associative(tag, flatten(tag, operands)),
                    Commutes::Symmetric => {
                        let mut operands: Vec<Vec<u8>> =
                            operands.into_iter().map(Encoded::into_bytes).collect();
                        operands.sort();
                        Encoded::Plain(node_bytes(&[tag], &operands))
                    }
                    Commutes::No => Encoded::Plain(node_bytes(
                        &[tag],
                        &operands
                            .into_iter()
                            .map(Encoded::into_bytes)
                            .collect::<Vec<_>>(),
                    )),
                }
            }
            other => {
                let (tag, payload) = leaf_payload(other, swap);
                let mut parts = vec![payload];
                parts.extend(operands.into_iter().map(Encoded::into_bytes));
                Encoded::Plain(node_bytes(&tag, &parts))
            }
        };
        if let Some(position) = keep.iter().position(|id| *id == node.id()) {
            if let Some(slot) = kept.get_mut(position) {
                *slot = value.clone().into_bytes();
            }
        }
        mentions.push(
            child_mentions
                || matches!(
                    node.node(),
                    ExprNode::Indexed { .. } | ExprNode::StepLabel { .. }
                ),
        );
        encoded.push(Some(value));
    }
    let root = encoded
        .pop()
        .flatten()
        .map(Encoded::into_bytes)
        .unwrap_or_default();
    Encodings {
        root,
        kept,
        opaque_mention,
    }
}

/// The operands of an associative node of `tag`, flattening operands of the
/// same tag, sorted.
fn flatten(tag: u8, operands: Vec<Encoded>) -> Vec<Vec<u8>> {
    let mut flattened: Vec<Vec<u8>> = Vec::new();
    for operand in operands {
        match operand {
            Encoded::Associative(inner, inner_operands) if inner == tag => {
                flattened.extend(inner_operands);
            }
            other => flattened.push(other.into_bytes()),
        }
    }
    flattened.sort();
    flattened
}

/// How a binary operator's operands may be reordered.
enum Commutes {
    Associative,
    Symmetric,
    No,
}

fn binary_tag(operator: BinaryOperator) -> (u8, Commutes) {
    match operator {
        BinaryOperator::And => (1, Commutes::Associative),
        BinaryOperator::Or => (2, Commutes::Associative),
        BinaryOperator::Equal => (3, Commutes::Symmetric),
        BinaryOperator::NotEqual => (4, Commutes::Symmetric),
        BinaryOperator::Implies => (5, Commutes::No),
        BinaryOperator::Less => (6, Commutes::No),
        BinaryOperator::LessOrEqual => (7, Commutes::No),
        BinaryOperator::Greater => (8, Commutes::No),
        BinaryOperator::GreaterOrEqual => (9, Commutes::No),
        BinaryOperator::Add => (10, Commutes::No),
        BinaryOperator::Subtract => (11, Commutes::No),
        BinaryOperator::Multiply => (12, Commutes::No),
        BinaryOperator::Divide => (13, Commutes::No),
        BinaryOperator::IntegerDiv => (14, Commutes::No),
        BinaryOperator::IntegerRem => (15, Commutes::No),
        BinaryOperator::IntegerMod => (16, Commutes::No),
    }
}

/// A node's tag and its own payload, without its operands. A node outside the
/// normal form's reach is kept in place by its debug rendering, which names
/// its operands by arena position: equal for equal clauses.
fn leaf_payload(node: &ExprNode, swap: Swap<'_>) -> (Vec<u8>, Vec<u8>) {
    match node {
        // A claim's `over` binder is not content: it encodes as a binder.
        ExprNode::Name(name) if swap.1 == Some(name.name.as_str()) => {
            (b"binder".to_vec(), Vec::new())
        }
        ExprNode::Name(name) => (b"name".to_vec(), text_segment(&name.name)),
        ExprNode::Boolean(value) => (b"bool".to_vec(), vec![u8::from(*value)]),
        ExprNode::Absent => (b"absent".to_vec(), Vec::new()),
        ExprNode::Null => (b"null".to_vec(), Vec::new()),
        ExprNode::Integer(value) => (b"int".to_vec(), text_segment(&value.to_string())),
        ExprNode::Float32(bits) => (b"float32".to_vec(), text_segment(&format!("{bits:08x}"))),
        ExprNode::Float64(bits) => (b"float64".to_vec(), text_segment(&format!("{bits:016x}"))),
        ExprNode::String(text) => (b"str".to_vec(), text_segment(text.text())),
        ExprNode::Field { field, .. } => (b"field".to_vec(), text_segment(field)),
        ExprNode::Indexed { trace, .. } => (b"indexed".to_vec(), text_segment(&swap.apply(trace))),
        ExprNode::StepLabel { trace, label } => {
            let mut payload = text_segment(&swap.apply(trace));
            match label {
                StepLabelForm::Operation => payload.extend_from_slice(b"|op"),
                StepLabelForm::Receiver => payload.extend_from_slice(b"|receiver"),
                StepLabelForm::Argument {
                    operation,
                    parameter,
                } => {
                    payload.extend_from_slice(b"|arg|");
                    payload.extend_from_slice(operation.as_bytes());
                    payload.push(b'|');
                    payload.extend_from_slice(parameter.as_bytes());
                }
            }
            (b"step".to_vec(), payload)
        }
        ExprNode::Stutter => (b"stutter".to_vec(), Vec::new()),
        ExprNode::Not(_) => (b"not".to_vec(), Vec::new()),
        ExprNode::Negate(_) => (b"neg".to_vec(), Vec::new()),
        ExprNode::Present(_) => (b"present".to_vec(), Vec::new()),
        ExprNode::Value(_) => (b"value".to_vec(), Vec::new()),
        ExprNode::Deref(_) => (b"deref".to_vec(), Vec::new()),
        ExprNode::Ref(_) => (b"ref".to_vec(), Vec::new()),
        ExprNode::Select { .. } => (b"select".to_vec(), Vec::new()),
        ExprNode::Index { .. } => (b"index".to_vec(), Vec::new()),
        ExprNode::Pre(_) => (b"pre".to_vec(), Vec::new()),
        ExprNode::Size { type_argument, .. } => (
            b"size".to_vec(),
            type_argument
                .as_ref()
                .map_or_else(|| b"untyped".to_vec(), encode_type_form),
        ),
        ExprNode::Contains { .. } => (b"contains".to_vec(), Vec::new()),
        ExprNode::DropFirst(_) => (b"drop-first".to_vec(), Vec::new()),
        ExprNode::RemoveOne { .. } => (b"remove-one".to_vec(), Vec::new()),
        ExprNode::If { .. } => (b"if".to_vec(), Vec::new()),
        ExprNode::SelfRef => (b"self".to_vec(), Vec::new()),
        ExprNode::Result => (b"result".to_vec(), Vec::new()),
        ExprNode::Call { name, .. } => (b"call".to_vec(), text_segment(&name.name)),
        ExprNode::Rational(numerator, denominator) => (
            b"rational".to_vec(),
            text_segment(&format!("{numerator}/{denominator}")),
        ),
        ExprNode::DecimalValue {
            coefficient, scale, ..
        } => (
            b"decimal".to_vec(),
            text_segment(&format!("{coefficient}e-{scale}")),
        ),
        ExprNode::Binary { .. }
        | ExprNode::ReferenceLiteral { .. }
        | ExprNode::Quantity(_)
        | ExprNode::Power { .. }
        | ExprNode::Case(_)
        | ExprNode::Let { .. }
        | ExprNode::Record { .. }
        | ExprNode::Collection { .. }
        | ExprNode::Map { .. }
        | ExprNode::Convert { .. }
        | ExprNode::Query { .. }
        | ExprNode::Flatten(_)
        | ExprNode::Accumulate { .. }
        | ExprNode::Count { .. }
        | ExprNode::Sum { .. }
        | ExprNode::Population { .. }
        | ExprNode::Seq { .. }
        | ExprNode::AllInstances { .. }
        | ExprNode::Lookup { .. }
        | ExprNode::Dispatch { .. }
        | ExprNode::Reaches { .. }
        | ExprNode::ProtocolReference { .. } => {
            (b"opaque".to_vec(), text_segment(&format!("{node:?}")))
        }
        #[cfg(seam_probe)]
        ExprNode::__SeamProbe => (b"probe".to_vec(), Vec::new()),
    }
}

/// The normal form of a temporal formula under `swap`: its operands after it,
/// so the arena is encoded from the last node to the first. Returns the root's
/// bytes and whether an opaque node reads a trace variable.
fn encode_type_form(root: &fsl_forms::TypeForm) -> Vec<u8> {
    let mut pending = vec![(root, false)];
    let mut encoded = Vec::new();
    while let Some((form, exiting)) = pending.pop() {
        if !exiting {
            pending.push((form, true));
            pending.extend(
                form.arguments
                    .iter()
                    .rev()
                    .map(|argument| (argument, false)),
            );
            continue;
        }

        let child_start = encoded.len().saturating_sub(form.arguments.len());
        let children = encoded.split_off(child_start);
        let (head, head_payload) = match &form.head {
            TypeFormHead::Builtin(builtin) => {
                let head = match builtin {
                    fsl_forms::BuiltinType::Boolean => "boolean",
                    fsl_forms::BuiltinType::Integer => "integer",
                    fsl_forms::BuiltinType::Int => "int",
                    fsl_forms::BuiltinType::Rational => "rational",
                    fsl_forms::BuiltinType::Decimal => "decimal",
                    fsl_forms::BuiltinType::Float32 => "float32",
                    fsl_forms::BuiltinType::Float64 => "float64",
                    fsl_forms::BuiltinType::Text => "text",
                    fsl_forms::BuiltinType::Option => "option",
                    fsl_forms::BuiltinType::Reference => "reference",
                    fsl_forms::BuiltinType::Map => "map",
                    fsl_forms::BuiltinType::Quantity => "quantity",
                    fsl_forms::BuiltinType::Clock => "clock",
                };
                (head, Vec::new())
            }
            TypeFormHead::Collection(kind) => {
                let head = match kind {
                    CollectionKind::Sequence => "sequence",
                    CollectionKind::Set => "set",
                    CollectionKind::Bag => "bag",
                    CollectionKind::OrderedSet => "ordered-set",
                };
                (head, Vec::new())
            }
            TypeFormHead::Population => ("population", Vec::new()),
            TypeFormHead::Name(name) => ("name", text_segment(&name.name)),
            TypeFormHead::UnitExpression(terms) => {
                let mut parts = vec![usize_segment(terms.len())];
                for term in terms {
                    let exponent = term
                        .exponent
                        .as_ref()
                        .map_or_else(|| "1".to_owned(), |(exponent, _)| exponent.to_string());
                    parts.push(node_bytes(
                        b"unit-term",
                        &[text_segment(&term.name.name), text_segment(&exponent)],
                    ));
                }
                ("unit-expression", node_bytes(b"unit-terms", &parts))
            }
        };
        let mut parts = vec![
            head.as_bytes().to_vec(),
            head_payload,
            usize_segment(form.bounds.len()),
        ];
        parts.extend(form.bounds.iter().map(|bound| text_segment(bound)));
        parts.push(usize_segment(form.arguments.len()));
        parts.extend(children);
        encoded.push(node_bytes(b"type-form", &parts));
    }
    encoded.pop().unwrap_or_default()
}

fn usize_segment(value: usize) -> Vec<u8> {
    u64::try_from(value)
        .unwrap_or(u64::MAX)
        .to_be_bytes()
        .to_vec()
}

fn encode_formula(formula: &TemporalFormulaForm, swap: Swap<'_>) -> (Vec<u8>, bool) {
    let nodes = formula.nodes();
    let mut encoded: Vec<Option<Encoded>> = (0..nodes.len()).map(|_| None).collect();
    let mut opaque_mention = false;
    for (index, node) in nodes.iter().enumerate().rev() {
        let value = match node {
            TemporalNodeForm::Constant { value, .. } => {
                Encoded::Plain(node_bytes(b"constant", &[vec![u8::from(*value)]]))
            }
            TemporalNodeForm::Holds { condition, .. } => {
                let encodings = encode_expression(&condition.expression, swap, &[]);
                opaque_mention |= encodings.opaque_mention;
                Encoded::Plain(node_bytes(b"holds", &[encodings.root]))
            }
            TemporalNodeForm::AggregateAtom(atom) => {
                // This encoder is used for relation identity, not aggregate
                // checking. Preserve distinct authored sites conservatively;
                // FR-194's monitor checker owns aggregate semantics.
                opaque_mention = true;
                Encoded::Plain(node_bytes(
                    b"aggregate-unchecked",
                    &[
                        atom.span.start.to_be_bytes().to_vec(),
                        atom.span.end.to_be_bytes().to_vec(),
                    ],
                ))
            }
            TemporalNodeForm::Operator(operator) => {
                let operands: Vec<Encoded> = operator
                    .operands
                    .iter()
                    .filter_map(|operand| encoded.get_mut(operand.index()).and_then(Option::take))
                    .collect();
                let tag = temporal_tag(operator.operator);
                let interval = operator
                    .interval
                    .as_ref()
                    .map_or_else(Vec::new, |interval| match interval {
                        OperatorInterval::Steps(interval) => {
                            let upper = match interval.upper {
                                IntervalUpper::Finite(upper) => upper.to_be_bytes().to_vec(),
                                IntervalUpper::Open => b"*".to_vec(),
                            };
                            let mut bytes = interval.lower.to_be_bytes().to_vec();
                            bytes.extend(upper);
                            bytes
                        }
                        // A timed interval is refused when the clause is checked;
                        // it never reaches a comparison as a step interval.
                        OperatorInterval::Timed(_) => b"timed".to_vec(),
                    });
                match operator.operator {
                    TemporalOperator::And | TemporalOperator::Or => {
                        Encoded::Associative(tag, flatten(tag, operands))
                    }
                    _ => {
                        let mut parts = vec![interval];
                        parts.extend(operands.into_iter().map(Encoded::into_bytes));
                        Encoded::Plain(node_bytes(&[tag], &parts))
                    }
                }
            }
        };
        if let Some(slot) = encoded.get_mut(index) {
            *slot = Some(value);
        }
    }
    let root = encoded
        .get_mut(formula.root().index())
        .and_then(Option::take)
        .map(Encoded::into_bytes)
        .unwrap_or_default();
    (root, opaque_mention)
}

fn temporal_tag(operator: TemporalOperator) -> u8 {
    match operator {
        TemporalOperator::Not => 20,
        TemporalOperator::And => 1,
        TemporalOperator::Or => 2,
        TemporalOperator::Implies => 21,
        TemporalOperator::Eventually => 22,
        TemporalOperator::Always => 23,
        TemporalOperator::Once => 24,
        TemporalOperator::Historically => 25,
        TemporalOperator::Until => 26,
        TemporalOperator::Release => 27,
        TemporalOperator::Since => 28,
        TemporalOperator::Triggered => 29,
    }
}

/// The normal form of a probabilistic claim's state predicate (FR-174's
/// encoding of one expression), for the claim's normal form (FR-186). The
/// `over` binder, when named, is encoded as a binder, not as its name.
pub(super) fn encode_predicate(expression: &Expression, binder: Option<&str>) -> Vec<u8> {
    encode_expression(expression, Swap(None, binder), &[]).root
}

/// The normal form of a probabilistic claim's temporal event, for its
/// normal form (FR-186).
pub(super) fn encode_event(formula: &TemporalFormulaForm, binder: Option<&str>) -> Vec<u8> {
    encode_formula(formula, Swap(None, binder)).0
}

/// The encoding of the `match` conjuncts `predicates` of `expression`, as one
/// conjunction under `swap`, and whether an opaque node reads a trace variable.
fn encode_conjuncts(
    expression: Option<&Expression>,
    predicates: &[CheckedStepPredicate],
    swap: Swap<'_>,
) -> (Vec<u8>, bool) {
    let Some(expression) = expression else {
        return (Vec::new(), false);
    };
    let roots: Vec<ExprId> = predicates.iter().map(|predicate| predicate.root).collect();
    let encodings = encode_expression(expression, swap, &roots);
    let mut operands = encodings.kept;
    operands.sort();
    (
        node_bytes(b"conjunction", &operands),
        encodings.opaque_mention,
    )
}

/// FR-174 "Copy-swap detection": the classes of universal variables of one
/// alias with equal fairness sets whose exchange leaves `mu_U` and the body
/// equal in the normal form.
fn copy_group(
    quantifiers: &[CheckedQuantifier],
    body: &TemporalFormulaForm,
    match_expression: Option<&Expression>,
    mu_universal: &[CheckedStepPredicate],
) -> CopyGroup {
    let universal: Vec<&CheckedQuantifier> = quantifiers
        .iter()
        .filter(|quantifier| quantifier.kind == QuantifierKind::Forall)
        .collect();
    let (plain_body, _) = encode_formula(body, Swap(None, None));
    let (plain_mu, _) = encode_conjuncts(match_expression, mu_universal, Swap(None, None));
    let (plain_atoms, _) = atom_encodings(body, Swap(None, None));
    let swappable = |first: &CheckedQuantifier, second: &CheckedQuantifier| {
        if first.alias != second.alias || !same_set(&first.fairness, &second.fairness) {
            return false;
        }
        let swap = Swap(
            Some((first.variable.as_str(), second.variable.as_str())),
            None,
        );
        let (swapped_body, body_opaque) = encode_formula(body, swap);
        let (swapped_mu, mu_opaque) = encode_conjuncts(match_expression, mu_universal, swap);
        !body_opaque && !mu_opaque && swapped_body == plain_body && swapped_mu == plain_mu
    };
    // Classes by the equivalence "swappable": a variable joins the class of
    // the first earlier variable it can be swapped with.
    let mut class_of: Vec<usize> = (0..universal.len()).collect();
    for (later, second) in universal.iter().enumerate() {
        for (earlier, first) in universal.iter().enumerate().take(later) {
            if swappable(first, second) {
                let root = class_of[earlier];
                let previous = class_of[later];
                for slot in &mut class_of {
                    if *slot == previous {
                        *slot = root;
                    }
                }
                break;
            }
        }
    }
    let mut classes: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
    for (position, variable) in universal.iter().enumerate() {
        classes
            .entry(class_of[position])
            .or_default()
            .push(variable.variable.as_str());
    }
    // A generator for each pair of consecutive variables of a class. A class
    // whose pair cannot be matched atom for atom is left out, so the group
    // stays inside the symmetries the test proved.
    let position = |name: &str| {
        quantifiers
            .iter()
            .position(|quantifier| quantifier.variable == name)
    };
    let mut kept: Vec<Vec<String>> = Vec::new();
    let mut generators = Vec::new();
    for class in classes.into_values().filter(|class| class.len() >= 2) {
        let pairs: Option<Vec<CopyGenerator>> = class
            .windows(2)
            .map(|pair| {
                let (swapped, _) = atom_encodings(body, Swap(Some((pair[0], pair[1])), None));
                Some(CopyGenerator {
                    first: position(pair[0])?,
                    second: position(pair[1])?,
                    atoms: atom_exchange(&plain_atoms, &swapped)?,
                })
            })
            .collect();
        if let Some(pairs) = pairs {
            generators.extend(pairs);
            kept.push(class.into_iter().map(str::to_owned).collect());
        }
    }
    CopyGroup {
        classes: kept,
        generators,
    }
}

/// The normal-form encoding of each `holds` atom of `body` under `swap`, in
/// arena order.
fn atom_encodings(body: &TemporalFormulaForm, swap: Swap<'_>) -> (Vec<Vec<u8>>, bool) {
    let mut opaque_mention = false;
    let encodings = body
        .nodes()
        .iter()
        .filter_map(|node| match node {
            TemporalNodeForm::Holds { condition, .. } => {
                let encodings = encode_expression(&condition.expression, swap, &[]);
                opaque_mention |= encodings.opaque_mention;
                Some(encodings.root)
            }
            _ => None,
        })
        .collect();
    (encodings, opaque_mention)
}

/// For each atom, the atom whose encoding in `plain` is its encoding in
/// `swapped`, equal encodings paired in arena order; `None` unless that is an
/// involution.
fn atom_exchange(plain: &[Vec<u8>], swapped: &[Vec<u8>]) -> Option<Vec<usize>> {
    let mut candidates: BTreeMap<&[u8], VecDeque<usize>> = BTreeMap::new();
    for (index, encoding) in plain.iter().enumerate() {
        candidates.entry(encoding).or_default().push_back(index);
    }
    let exchange: Vec<usize> = swapped
        .iter()
        .map(|encoding| candidates.get_mut(encoding.as_slice())?.pop_front())
        .collect::<Option<_>>()?;
    (0..exchange.len())
        .all(|atom| exchange[exchange[atom]] == atom)
        .then_some(exchange)
}

/// Whether two fairness sets hold the same constraints.
fn same_set(first: &[FairnessConstraint], second: &[FairnessConstraint]) -> bool {
    first.iter().all(|constraint| second.contains(constraint))
        && second.iter().all(|constraint| first.contains(constraint))
}

fn identity(
    aliases: &[ModelAlias],
    parameters: &[ObjectParameter],
    quantifiers: &[CheckedQuantifier],
    body: &TemporalFormulaForm,
    match_expression: Option<&Expression>,
    (mu_universal, mu_existential): (&[CheckedStepPredicate], &[CheckedStepPredicate]),
    align_skip: &[OperationKey],
) -> HyperIdentity {
    HyperIdentity {
        aliases: aliases.to_vec(),
        parameters: parameters.to_vec(),
        prefix: quantifiers
            .iter()
            .map(|quantifier| {
                let mut fairness = quantifier.fairness.clone();
                fairness.sort();
                (quantifier.kind, quantifier.alias.clone(), fairness)
            })
            .collect(),
        mu_universal: encode_conjuncts(match_expression, mu_universal, Swap(None, None)).0,
        mu_existential: encode_conjuncts(match_expression, mu_existential, Swap(None, None)).0,
        align_skip: align_skip.to_vec(),
        body: encode_formula(body, Swap(None, None)).0,
    }
}

// ---------------------------------------------------------------------------
// Relations (FR-172 "Relations over model executions", FR-180)
// ---------------------------------------------------------------------------

fn check_relation(
    form: &ModelRelationForm,
    declarations: &HyperDeclarations<'_>,
    cx: &mut CheckContext<'_, HyperDeclarations<'_>>,
) -> Result<CheckedModelRelation, StageFailure<SemanticCheckRefusal>> {
    let temporal = &declarations.temporal;
    let scope = temporal.scope;
    let mut found: Vec<Found> = Vec::new();
    let mut executions = Vec::with_capacity(form.executions.len());
    let mut execution_aliases = Vec::with_capacity(form.executions.len());
    let mut execution_fields = BTreeMap::new();
    let mut body_parameters = Vec::new();
    let mut roots: Vec<ValueType> = Vec::new();
    for binding in &form.executions {
        if execution_fields.contains_key(binding.variable.name.as_str()) {
            found.push(Found::Hyper(HyperCause::DuplicateName {
                name: binding.variable.name.clone(),
                span: binding.variable.span,
            }));
            continue;
        }
        let alias = binding
            .operation
            .name
            .split("::")
            .next()
            .unwrap_or_default();
        let resolved = declarations
            .model_of(alias)
            .and_then(|_| resolve_operation(declarations, alias, &binding.operation).ok());
        let Some((operation, declaration)) = resolved else {
            found.push(Found::Hyper(HyperCause::ExecutionNotAnOperation {
                name: binding.operation.name.clone(),
                span: binding.operation.span,
            }));
            continue;
        };
        let Some(key) = operation_key(declarations, alias, &operation) else {
            return Err(fault("execution-operation-keyed"));
        };
        roots.push(ValueType::Reference(operation.declaring_type()));
        roots.extend(
            declaration
                .parameters()
                .iter()
                .map(|(_, value_type)| value_type.clone()),
        );
        let mut fields = BTreeMap::new();
        let self_slot = body_parameters.len();
        let self_type = ValueType::Reference(operation.declaring_type());
        fields.insert("self".to_owned(), (self_slot, self_type.clone()));
        body_parameters.push((format!("{}.self", binding.variable.name), self_type));
        if let Some(result) = declaration.result() {
            let slot = body_parameters.len();
            fields.insert("result".to_owned(), (slot, result.clone()));
            body_parameters.push((format!("{}.result", binding.variable.name), result.clone()));
        }
        for (name, value_type) in declaration.parameters() {
            let slot = body_parameters.len();
            fields.insert(name.clone(), (slot, value_type.clone()));
            body_parameters.push((
                format!("{}.{}", binding.variable.name, name),
                value_type.clone(),
            ));
        }
        execution_fields.insert(binding.variable.name.clone(), fields);
        executions.push((binding.variable.name.clone(), key));
        execution_aliases.push(alias.to_owned());
    }
    earliest(found)?;
    let mut nodes_used = declarations.nodes_used.get();
    let execution_roots = execution_fields
        .iter()
        .filter_map(|(name, fields)| {
            let (_, value_type) = fields.get("self")?;
            let ValueType::Reference(object) = value_type else {
                return None;
            };
            Some((name.clone(), object.clone()))
        })
        .collect();
    let execution_member_names = execution_fields
        .iter()
        .map(|(name, fields)| {
            (
                name.clone(),
                fields.keys().cloned().collect::<BTreeSet<_>>(),
            )
        })
        .collect();
    let hyper_typing = HyperTyping {
        reserved_roots: form
            .executions
            .iter()
            .map(|binding| binding.variable.name.clone())
            .collect(),
        executions: execution_fields,
        ..HyperTyping::default()
    };
    let body_location = Location::root(Origin::TypeDeclaration {
        name: format!("relation {} body", form.name.name),
    });
    let typed_body = Typer::new(
        scope,
        declarations.signatures,
        declarations.checking_limits,
        &mut nodes_used,
        fsl_forms::ClauseKind::Invariant,
    )
    // FR-180 relation bodies read the receiver state through execution
    // binders; they are checked in the model profile even though they are not
    // a state-clause body.
    .with_model_family(true)
    .with_cancel(declarations.cancel)
    .with_context(cx.reborrow(scope))
    .with_hyper(hyper_typing)
    .check_as(&form.body.expression, &ValueType::Boolean, &body_location)
    .map_err(|refusal| {
        body_refusal(
            refusal,
            &form.body.expression,
            &form.body.spans,
            &execution_roots,
            &execution_member_names,
            scope,
        )
        .into_failure()
    })?;
    declarations.nodes_used.set(nodes_used);
    let root_refs: Vec<&ValueType> = roots.iter().collect();
    let code_domains = classify_domains(&root_refs, scope.types(), temporal.position_limit)
        .map_err(|failure| match failure {
            ClassifyFailure::Limit(limit) => {
                super::temporal_clause::located(limit, temporal, form.span)
            }
            ClassifyFailure::Fault(fault) => StageFailure::Fault(fault),
        })?;
    let component_reads = relation_component_reads(
        &form.body.expression,
        &body_location,
        &form.executions,
        &typed_body,
        body_parameters.len(),
    );
    let aliases = scope
        .model_spellings()
        .declared_aliases(declarations.clause_source.borrow().as_ref())
        .iter()
        .filter(|alias| execution_aliases.contains(alias))
        .cloned()
        .collect();
    Ok(CheckedModelRelation {
        name: form.name.name.clone(),
        span: form.span,
        executions,
        execution_aliases,
        aliases,
        body: form.body.expression.clone(),
        body_spans: form.body.spans.clone(),
        typed_body,
        body_parameters,
        component_reads,
        claim: TemporalClaim::new(BTreeMap::new(), true, true),
        code_domains,
        identity: None,
        occurrence: None,
    })
}

/// Track which transition observation each model read in a relation body uses.
fn relation_component_reads(
    expression: &Expression,
    body_location: &Location,
    executions: &[fsl_forms::ExecutionBindingForm],
    typed_body: &CheckedBody,
    parameter_count: usize,
) -> BTreeMap<Location, (usize, Observation)> {
    let execution_index: BTreeMap<_, _> = executions
        .iter()
        .enumerate()
        .map(|(index, execution)| (execution.variable.name.as_str(), index))
        .collect();
    let observations = super::observation::Observations::of(
        typed_body.root(),
        Observation::Current,
        parameter_count,
    );
    let mut reads = BTreeMap::new();
    let mut pending = vec![(expression.root(), Vec::<usize>::new())];
    while let Some((node, path)) = pending.pop() {
        if matches!(node.node(), ExprNode::Field { .. } | ExprNode::Deref(_)) {
            if let Some(index) = read_root(node).and_then(|root| execution_index.get(root)) {
                let location = Location::at(body_location.origin.clone(), &path);
                let observation = observations
                    .of_read(&location)
                    .unwrap_or(Observation::Current);
                reads.insert(location, (*index, observation));
            }
        }
        for (index, child) in node.children().into_iter().enumerate().rev() {
            let mut child_path = path.clone();
            child_path.push(index);
            pending.push((child, child_path));
        }
    }
    reads
}

/// Every `hyper` clause and `relation` of `package`, checked as the
/// assembler's check would (test-support only).
#[cfg(any(test, feature = "test-support"))]
pub fn check_hyper_clauses(
    package: &crate::check::PackageDeclarations,
) -> Vec<Result<CheckedHyper, StageFailure<SemanticCheckRefusal>>> {
    let complete_value = package
        .function_selections
        .values()
        .any(super::state_clause::is_complete_value)
        || package
            .state_clauses
            .iter()
            .any(|clause| super::state_clause::is_complete_value(&clause.selection));
    let mut scope = Scope::new(
        package.types.clone(),
        package.operations.clone(),
        package.enums.clone(),
        package.aliases.clone(),
        package.model_operations.clone(),
        package.ieee_profile.clone(),
        package.dispatch_operations.clone(),
    )
    .with_integer_division(package.integer_division)
    .with_complete_value(complete_value)
    .with_known_populations(super::refinement::population_names(&package.models))
    .with_clock_places(&package.models)
    .with_clock_place_keys(
        &package.models,
        &package.time_sources,
        &package.package_name,
    )
    .with_complete_model(!package.models.is_empty())
    .with_model_spellings(package.model_spellings.clone())
    .with_source_owners(package.source_owners.clone())
    .with_untyped_members(package.untyped_members.clone())
    .with_declared_units(&package.units);
    // The declared functions' signatures, which a body's calls resolve
    // against; a function that does not resolve is left out.
    let signatures = Signatures::new(
        package
            .functions
            .iter()
            .filter_map(|function| {
                let location = super::root_location();
                let (parameters, result) =
                    super::resolve_signature(&scope, function, &location).ok()?;
                Some(super::check::Signature {
                    name: function.name.clone(),
                    parameters,
                    result,
                    callable_by_name: function.callable_by_name(),
                })
            })
            .collect(),
    );
    let has_ieee_literal = package
        .hyper_clauses
        .iter()
        .any(declaration_has_ieee_literal);
    scope
        .select_declared_ieee_profile(signatures.as_slice(), has_ieee_literal)
        .ok();
    let declarations = HyperDeclarations {
        temporal: TemporalDeclarations {
            scope: &scope,
            selections: &package.temporal_selections,
            source: &package.source,
            package_name: &package.package_name,
            embedding: None,
            position_limit: 10_000,
            models: &package.models,
            protocols: &[],
            // A hyper body reads step intervals only.
            timed: super::temporal_clause::TimedContext {
                units: &super::time_units::TimeUnits::default(),
                time_sources: &[],
                rational_bits: 0,
                clock_units: &[],
            },
        },
        models: &package.models,
        signatures: &signatures,
        dispatch_tables: &package.dispatch_tables,
        checking_limits: filament_semantic_value::checking::CheckingLimits::default(),
        cancel: None,
        nodes_used: std::cell::Cell::new(0),
        behaviours_checked: std::cell::Cell::new(0),
        clause_source: std::cell::RefCell::new(None),
    };
    package
        .hyper_clauses
        .iter()
        .map(|clause| {
            let mut meter =
                filament_exact::Meter::new(crate::check::family::SCALAR_LIMITS_UNLIMITED);
            let mut diagnostics = crate::family::DiagnosticSink::default();
            let mut scopes = crate::family::ScopeStack::default();
            let mut cx = CheckContext::new(
                &declarations,
                crate::family::StageLimits {
                    input_bytes: u64::MAX,
                    node_count: u64::MAX,
                },
                &mut meter,
                &mut diagnostics,
                &mut scopes,
            )
            .with_source_owner(package.source_owners.get(clause.name()).cloned());
            HyperTraceFamily::check(clause, &mut cx).map(Staged::into_value)
        })
        .collect()
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;

    /// A step argument is decoded for the types the evaluator decodes, and
    /// the conjunct that reads any other is refused at S3.
    #[test]
    fn only_the_types_the_evaluator_decodes_are_readable_arguments() {
        assert!(decodable_argument(&ValueType::Boolean));
        assert!(decodable_argument(&ValueType::String));
        assert!(decodable_argument(&ValueType::Integer));
        assert!(!decodable_argument(&ValueType::Uuid));
        assert!(decodable_argument(&ValueType::Option(std::sync::Arc::new(
            ValueType::Boolean
        ))));
        assert!(!decodable_argument(&ValueType::Option(
            std::sync::Arc::new(ValueType::Timestamp)
        )));
    }

    /// A copy swap must preserve a typed `size` only when its result type is
    /// also identical; the type argument is part of the expression's shape.
    #[test]
    fn typed_size_type_arguments_distinguish_copy_swap_encodings() {
        let span = Span { start: 0, end: 0 };
        let integer_domain = |upper: &str| {
            fsl_forms::TypeForm::builtin(fsl_forms::BuiltinType::Int, span)
                .with_bounds(vec!["0".to_owned(), upper.to_owned()])
        };
        let first = Expression::size(Expression::name("a"), Some(integer_domain("4")));
        let second = Expression::size(Expression::name("b"), Some(integer_domain("5")));

        let swapped_first = encode_expression(&first, Swap(Some(("a", "b")), None), &[]).root;
        let second = encode_expression(&second, Swap(None, None), &[]).root;

        assert_ne!(swapped_first, second);
    }

    #[test]
    fn map_type_form_has_a_distinct_copy_swap_encoding() {
        let span = Span { start: 0, end: 0 };
        let map = fsl_forms::TypeForm::builtin(fsl_forms::BuiltinType::Map, span);
        let option = fsl_forms::TypeForm::builtin(fsl_forms::BuiltinType::Option, span);

        assert_ne!(encode_type_form(&map), encode_type_form(&option));
    }
}
