// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-185: the `random`, `reward` and `workload` declarations resolved,
//! typed and recorded on the checked graph.
//!
//! An operation is written `Type::op`, or `Alias::Type::op` to name the
//! model: `Type` is an object type's artifact id in a selected model, and
//! `op` resolves in that type's effective view (FR-104), so an inherited
//! operation is identified by its declaring type. A `random` or `reward`
//! operation resolves in every selected model, a workload weight only in the
//! workload's own model. A random parameter's values are typed against the
//! parameter's declared type and must each be a literal of it; a reward is
//! typed over the operation's parameters and must be an integer or a
//! quantity.

use crate::check::Edge;
use filament_checked::node::{CheckedLiteral, NodeKind};
use std::collections::BTreeMap;

use filament_exact::{EffectiveId, Identifier, NodeKey, Rational, Value, ValueType};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::quantity::UnitTable;
use fsl_forms::{
    ClauseKind, DelayDistributionForm, DelayForm, ExpressionForm, NameForm, QuantityForm,
    RandomForm, RewardForm, WorkloadForm,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::super::check::{bind_parameters, Scope, Signatures, Typer};
use super::super::facts::Definedness;
use super::super::ir::{CheckedBody, CheckedNode, DispatchTable};
use super::super::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use super::super::state_clause::ClauseOperation;
use super::super::temporal_clause::{ModelTimeSource, TimeSourceKind};
use super::super::time_units::TimeUnits;
use super::super::AdmittedModel;
use super::claim::CheckedProbabilisticClaim;
use super::{
    exact, refusal, DelayFault, ProbabilisticCause, ProbabilisticDeclaration, WeightOwner,
};
use crate::family::CheckContext;
use crate::model::operation::{OperationDeclaration, OperationLookup};
use filament_checked::key::DeclarationKey;

mod package;
pub use package::{
    PackageDelay, PackageDelayFamily, PackageLiteral, PackageProbabilistic,
    PackageProbabilisticRefusal, PackageRandomParameter, PackageReward, PackageSupport,
    PackageWeight, PackageWorkload,
};

/// An operation a random parameter, a reward or a workload weight names,
/// resolved (FR-185).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilisticOperation {
    model: String,
    key: DeclarationKey,
    declaring: EffectiveId,
    declaring_key: Option<DeclarationKey>,
    name: String,
}

impl ProbabilisticOperation {
    /// The declaration key of the object type that declares the operation:
    /// the identity of its `model` node. `None` when the declaring type is
    /// no object type of the operation's own model (nothing then names a
    /// node for it): lowering roots nothing and emission refuses the
    /// declaration with its locus.
    pub fn declaring_key(&self) -> Option<&DeclarationKey> {
        self.declaring_key.as_ref()
    }

    /// The `model` alias whose domain package declares the operation.
    pub fn model(&self) -> &str {
        &self.model
    }

    /// The operation's declaration key in its domain package: its identity.
    pub fn key(&self) -> &DeclarationKey {
        &self.key
    }

    /// The object type that declares the operation.
    pub fn declaring(&self) -> EffectiveId {
        self.declaring.clone()
    }

    /// The operation's name.
    pub fn name(&self) -> &str {
        &self.name
    }
}

/// One value of a random parameter's distribution (FR-185 "Random
/// parameters").
#[derive(Clone, Debug, PartialEq)]
pub struct SupportValue {
    /// The value, of the parameter's type, compared by its canonical key.
    pub value: CheckedLiteral,
    /// Its declared weight, reduced, positive.
    pub weight: Rational,
    /// Its probability: the weight over the sum of the distribution's
    /// weights, in lowest terms.
    pub probability: Rational,
}

/// A checked random parameter: an operation parameter with its distribution
/// (FR-185 "Outputs").
#[derive(Clone, Debug, PartialEq)]
pub struct RandomParameter {
    /// The declaration's index among the unit's probabilistic
    /// declarations: its source order.
    declared: usize,
    operation: ProbabilisticOperation,
    parameter: String,
    position: usize,
    value_type: ValueType,
    support: Vec<SupportValue>,
}

impl RandomParameter {
    /// The location of the declaration, whose region is the declaration's
    /// label span.
    pub fn declaration_location(&self) -> Location {
        site_location(self.declared, Site::Declaration)
    }

    /// The operation the parameter belongs to.
    pub fn operation(&self) -> &ProbabilisticOperation {
        &self.operation
    }

    /// The parameter's name.
    pub fn parameter(&self) -> &str {
        &self.parameter
    }

    /// The parameter's position among the operation's parameters.
    pub fn position(&self) -> usize {
        self.position
    }

    /// The parameter's declared type.
    pub fn value_type(&self) -> &ValueType {
        &self.value_type
    }

    /// The distribution, in declared order: the parameter's finite support.
    pub fn support(&self) -> &[SupportValue] {
        &self.support
    }
}

/// A checked workload: one non-negative weight per operation of its model
/// (FR-185 "Workloads").
#[derive(Clone, Debug, PartialEq)]
pub struct Workload {
    /// The declaration's source order, as [`RandomParameter`]'s.
    declared: usize,
    name: String,
    model: String,
    /// The identity of the package the `model` alias is bound to in the
    /// workload's own unit (FR-480 "Selections and imports").
    package: String,
    model_key: Option<DeclarationKey>,
    weights: Vec<(ProbabilisticOperation, Rational)>,
}

impl Workload {
    /// The identity of the domain package the workload's model is.
    pub fn package(&self) -> &str {
        &self.package
    }

    /// The location of the declaration, whose region is the declaration's
    /// label span.
    pub fn declaration_location(&self) -> Location {
        site_location(self.declared, Site::Declaration)
    }

    /// The workload's declared name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The `model` alias the workload is declared on.
    pub fn model(&self) -> &str {
        &self.model
    }

    /// The object type of the model whose supertype lineage declares every
    /// operation the workload weights: the identity of the workload's
    /// `model` node in a package. `None` when the model's operations share
    /// no such type.
    pub fn model_key(&self) -> Option<&DeclarationKey> {
        self.model_key.as_ref()
    }

    /// Each operation of the model with its weight, reduced, in declared
    /// order.
    pub fn weights(&self) -> &[(ProbabilisticOperation, Rational)] {
        &self.weights
    }
}

/// A checked reward: a named integer or quantity expression over an
/// operation's parameters (FR-185 "Rewards").
#[derive(Debug)]
pub struct Reward {
    /// The declaration's source order, as [`RandomParameter`]'s.
    declared: usize,
    name: String,
    operation: ProbabilisticOperation,
    parameters: Vec<(String, ValueType)>,
    body: CheckedBody,
    slots: usize,
    /// The name each evaluation slot was bound under, parameters first.
    slot_names: Vec<String>,
    /// The clause function node the reward lowers to, set once lowering
    /// has written it; `None` for a reward on an object type a package has
    /// no `model` node for.
    function: Option<NodeKey>,
    /// The operand that names the expression in the reward node's identity
    /// (FSpec FR-640-AC-3): the key of the expression node the function body
    /// names, which is keyed by the expression's content, or the text of a
    /// literal body, which has no node. Set with [`Self::function`].
    expression_operand: Option<filament_exact::PathSegment>,
    /// The node of the object type that declares the operation: a `model`
    /// node, or a source object type's own node. Set with [`Self::function`].
    declaring_node: Option<NodeKey>,
    /// The mode the function is checked under. A declared clause function
    /// that is not an operation `body` is checked `Linked` (FR-952), which
    /// the reader's owner join requires of a `reward` function (FR-094, FR-770).
    function_mode: Option<filament_semantic_value::checking::CheckMode>,
}

impl Reward {
    /// The location of the declaration, whose region is the declaration's
    /// label span.
    pub fn declaration_location(&self) -> Location {
        site_location(self.declared, Site::Declaration)
    }

    /// The source location of the reward expression.
    pub fn evaluation_location(&self) -> Location {
        site_location(self.declared, Site::Reward)
    }

    /// The node of the clause function the expression lowers to (FSpec
    /// FR-640), once lowered.
    pub fn function(&self) -> Option<&NodeKey> {
        self.function.as_ref()
    }

    /// The operand that carries the expression's content in the reward's
    /// identity, once lowered: it is the key of an already content-keyed
    /// node (or a literal's text), so its size does not depend on how deep
    /// the expression nests and no source position enters it.
    pub fn expression_operand(&self) -> Option<&filament_exact::PathSegment> {
        self.expression_operand.as_ref()
    }

    /// The node of the object type that declares the reward's operation,
    /// once lowered.
    pub fn declaring_node(&self) -> Option<&NodeKey> {
        self.declaring_node.as_ref()
    }

    /// Record the function node the expression lowered to and the operand
    /// that names its content.
    pub(crate) fn set_function(&mut self, lowered: Option<crate::check::lowering::LoweredReward>) {
        let (declaring, function, operand) = match lowered {
            Some(lowered) => (
                Some(lowered.declaring),
                Some(lowered.function),
                Some(lowered.operand),
            ),
            None => (None, None, None),
        };
        self.declaring_node = declaring;
        self.function_mode = function
            .as_ref()
            .map(|_| filament_semantic_value::checking::CheckMode::Linked);
        self.function = function;
        self.expression_operand = operand;
    }

    /// The name each evaluation slot was bound under.
    pub fn slot_names(&self) -> &[String] {
        &self.slot_names
    }

    /// The reward's declared name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The operation the reward is declared on.
    pub fn operation(&self) -> &ProbabilisticOperation {
        &self.operation
    }

    /// The reward's value type: an integer or a quantity type.
    pub fn value_type(&self) -> &ValueType {
        self.body.root().value_type()
    }

    /// The operation's parameters, each with its type, in slot order: the
    /// expression reads parameter `i` at slot `i` and nothing else of the
    /// operation.
    pub fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }

    /// The checked expression.
    pub fn expression(&self) -> CheckedNode<'_> {
        self.body.root()
    }

    /// Source-free checked body used by evaluator model projections.
    pub fn evaluator_body(&self) -> &filament_checked::CheckedBody {
        self.body.evaluator_view()
    }

    /// The evaluation slot count.
    pub fn slots(&self) -> usize {
        self.slots
    }
}

/// A reward read back from a package's `reward` node (FSpec FR-640): its
/// identity, the operation's parameters and the nodes of its value type and
/// clause function. A package spells the expression as the function's nodes,
/// which evaluators read through the package's own projection, so the record
/// holds no checked expression.
#[derive(Clone, Debug, PartialEq)]
pub struct ReadReward {
    /// The node's position among the model's declarations, as
    /// [`RandomParameter`]'s source order.
    pub declared: usize,
    /// The reward's name.
    pub name: String,
    /// The operation the reward is declared on.
    pub operation: ProbabilisticOperation,
    /// The operation's parameters in declared order, each with its type.
    pub parameters: Vec<(String, ValueType)>,
    /// The integer or quantity type node of the reward.
    pub value_type: NodeKey,
    /// The clause function node of the reward's expression.
    pub function: NodeKey,
}

/// A delay distribution (FR-253 "Outputs"): exact, in the unit of the model's
/// time source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DelayDistribution {
    /// `uniform`: uniform over the identity's window.
    Uniform,
    /// `uniform[a, b]`, with `0 <= a <= b`.
    UniformRange {
        /// The lower end.
        a: Rational,
        /// The upper end.
        b: Rational,
    },
    /// `exponential(rate)`, with a positive rate.
    Exponential {
        /// The rate, per model time unit.
        rate: Rational,
    },
    /// `discrete { d: w, ... }`: distinct non-negative delays with positive
    /// weights, in declared order, not normalized.
    Discrete(Vec<(Rational, Rational)>),
}

/// A checked `delay` declaration: the distribution an operation's delay is
/// drawn from (FR-253). An operation with no such record has a free delay
/// (`None`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Delay {
    /// The declaration's source order, as [`RandomParameter`]'s.
    declared: usize,
    operation: ProbabilisticOperation,
    distribution: DelayDistribution,
}

impl Delay {
    /// The location of the declaration, whose region is the declaration's
    /// label span.
    pub fn declaration_location(&self) -> Location {
        site_location(self.declared, Site::Declaration)
    }

    /// The operation the delay is declared on.
    pub fn operation(&self) -> &ProbabilisticOperation {
        &self.operation
    }

    /// The distribution.
    pub fn distribution(&self) -> &DelayDistribution {
        &self.distribution
    }
}

/// Every checked `random`, `reward` and `workload` declaration of a package,
/// each in declaration order (FR-185 "Outputs").
#[derive(Debug, Default)]
pub struct CheckedProbabilisticModel {
    random_parameters: Vec<RandomParameter>,
    pub(super) rewards: Vec<Reward>,
    pub(super) read_rewards: Vec<ReadReward>,
    workloads: Vec<Workload>,
    delays: Vec<Delay>,
    pub(super) claims: Vec<CheckedProbabilisticClaim>,
}

impl CheckedProbabilisticModel {
    /// Every random parameter.
    pub fn random_parameters(&self) -> &[RandomParameter] {
        &self.random_parameters
    }

    /// The random parameter `parameter` of the operation `operation`.
    pub fn random_parameter(
        &self,
        operation: &DeclarationKey,
        parameter: &str,
    ) -> Option<&RandomParameter> {
        self.random_parameters.iter().find(|random| {
            random.operation.key == *operation && random.parameter.as_str() == parameter
        })
    }

    /// Every reward.
    pub fn rewards(&self) -> &[Reward] {
        &self.rewards
    }

    /// Every checked delay distribution, in declaration order.
    pub fn delays(&self) -> &[Delay] {
        &self.delays
    }

    /// The delay distribution of the operation `operation`: `None` for a free
    /// delay, an operation with no `delay` declaration (FR-253).
    pub fn delay(&self, operation: &DeclarationKey) -> Option<&DelayDistribution> {
        self.delays
            .iter()
            .find(|delay| delay.operation.key == *operation)
            .map(|delay| &delay.distribution)
    }

    /// Every workload.
    pub fn workloads(&self) -> &[Workload] {
        &self.workloads
    }

    /// The workload declared `name`.
    pub fn workload(&self, name: &str) -> Option<&Workload> {
        self.workloads
            .iter()
            .find(|workload| workload.name.as_str() == name)
    }

    /// Every checked claim.
    pub fn claims(&self) -> &[CheckedProbabilisticClaim] {
        &self.claims
    }

    /// Retain an admitted package eventuality in this model so every product
    /// and independent certificate check reads the same owning claim slice.
    #[implements("FR-940-AC-39")]
    pub fn push_package_claim(&mut self, form: super::claim::PackageProbabilityClaimForm) {
        self.claims
            .push(CheckedProbabilisticClaim::of_package_claim(form));
    }

    /// The checked claims, to assemble into a package (FR-498).
    pub(crate) fn claims_mut(&mut self) -> &mut [CheckedProbabilisticClaim] {
        &mut self.claims
    }

    /// The claim named `name`.
    pub fn claim(&self, name: &str) -> Option<&CheckedProbabilisticClaim> {
        self.claims.iter().find(|claim| claim.name == name)
    }

    /// Whether the package declares none of the four.
    pub fn is_empty(&self) -> bool {
        self.random_parameters.is_empty()
            && self.rewards.is_empty()
            && self.read_rewards.is_empty()
            && self.workloads.is_empty()
            && self.delays.is_empty()
            && self.claims.is_empty()
    }

    /// The mode the reward function `function` was checked under.
    pub fn reward_function_check_mode(
        &self,
        function: &NodeKey,
    ) -> Option<filament_semantic_value::checking::CheckMode> {
        self.rewards
            .iter()
            .find(|reward| reward.function.as_ref() == Some(function))
            .and_then(|reward| reward.function_mode)
    }

    /// The rewards a package read rebuilt, in package order.
    pub fn read_rewards(&self) -> &[ReadReward] {
        &self.read_rewards
    }

    /// Every reward, to record the node its function lowered to.
    pub(crate) fn rewards_mut(&mut self) -> &mut [Reward] {
        &mut self.rewards
    }
}

/// The kind of a probabilistic declaration, by its feature name (FR-185
/// "Package emission").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbabilisticFeature {
    /// A `random` declaration: `random-parameter`.
    RandomParameter,
    /// A `workload` declaration: `workload`.
    Workload,
    /// A `reward` declaration: `reward`.
    Reward,
    /// A `delay` declaration: `delay`.
    Delay,
}

impl ProbabilisticFeature {
    /// The feature name.
    pub fn name(self) -> &'static str {
        match self {
            Self::RandomParameter => "random-parameter",
            Self::Workload => "workload",
            Self::Reward => "reward",
            Self::Delay => "delay",
        }
    }

    /// The feature name in a user-facing diagnostic sentence.
    pub fn display_name(self) -> &'static str {
        match self {
            Self::RandomParameter => "random parameter",
            Self::Workload => "workload",
            Self::Reward => "reward",
            Self::Delay => "delay",
        }
    }
}

/// Which precondition reads a parameter (FR-185 "Random parameters").
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum PreconditionSite {
    /// The unit's `pre` clause of this name.
    Clause(String),
    /// The domain package's `requires` clause at this position of its
    /// operation.
    Requires(usize),
}

/// One read of an operation parameter by one of the operation's checked
/// preconditions, located at the read.
#[derive(Clone, Debug)]
pub(crate) struct PreconditionRead {
    declaring: EffectiveId,
    operation: String,
    parameter: String,
    site: PreconditionSite,
    location: Location,
}

/// Every read of a parameter of `operation` in a precondition whose
/// parameters are `parameters` (the operation's last, after `self`) and
/// whose checked body is `body`.
pub(crate) fn precondition_reads(
    operation: &ClauseOperation,
    parameters: &[(String, ValueType)],
    body: CheckedNode<'_>,
    site: &PreconditionSite,
) -> Vec<PreconditionRead> {
    let declared = operation.declaration.parameters();
    let first = parameters.len().saturating_sub(declared.len());
    body.descendants()
        .into_iter()
        .filter_map(|node| match node.kind() {
            NodeKind::Local(slot) if *slot >= first => {
                let (parameter, _) = declared.get(slot - first)?;
                Some(PreconditionRead {
                    declaring: operation.declaring.clone(),
                    operation: operation.declaration.name().to_owned(),
                    parameter: parameter.clone(),
                    site: site.clone(),
                    location: node.location().clone(),
                })
            }
            _ => None,
        })
        .collect()
}

/// A located site of a probabilistic declaration, by the declaration's
/// index among the unit's probabilistic declarations.
#[derive(Clone, Copy, Debug)]
pub(super) enum Site {
    /// A probabilistic claim's authored `over` parameter.
    Over,
    /// The whole declaration.
    Declaration,
    /// The `value` of a random parameter's distribution pair.
    Value(usize),
    /// The weight of a distribution pair or of a workload operation.
    Weight(usize),
    /// A reward's expression.
    Reward,
    /// The expression at this position of a claim's
    /// [`claim_expressions`](super::claim::claim_expressions).
    Expression(usize),
    /// The exact value at this position of a claim's
    /// [`claim_exact_values`](super::claim::claim_exact_values).
    Exact(usize),
    /// The operator at this arena index of a claim's temporal event.
    Operator(usize),
    /// The whole application of the interval-bearing operator at this arena
    /// index of a claim's temporal event.
    Application(usize),
    /// The written interval of the operator at this arena index.
    Interval(usize),
    /// A random declaration's parameter name.
    Parameter,
}

/// The `Origin::TypeDeclaration` site name of `site` of declaration
/// `declaration`. Spaced, so it names no declared type.
fn site_name(declaration: usize, site: Site) -> String {
    match site {
        Site::Over => format!("probabilistic {declaration} over"),
        Site::Declaration => format!("probabilistic {declaration}"),
        Site::Value(pair) => format!("probabilistic {declaration} value {pair}"),
        Site::Weight(pair) => format!("probabilistic {declaration} weight {pair}"),
        Site::Reward => format!("probabilistic {declaration} reward"),
        Site::Expression(position) => {
            format!("probabilistic {declaration} expression {position}")
        }
        Site::Exact(position) => format!("probabilistic {declaration} exact {position}"),
        Site::Operator(node) => format!("probabilistic {declaration} operator {node}"),
        Site::Application(node) => format!("probabilistic {declaration} application {node}"),
        Site::Interval(node) => format!("probabilistic {declaration} interval {node}"),
        Site::Parameter => format!("probabilistic {declaration} parameter"),
    }
}

pub(super) fn site_location(declaration: usize, site: Site) -> Location {
    Location::root(Origin::TypeDeclaration {
        name: site_name(declaration, site),
    })
}

/// The spans of a site with no expression tree: its own span alone.
fn spanned(span: Span) -> Option<fsl_forms::ExpressionSpans> {
    fsl_forms::ExpressionSpans::new(span).ok()
}

/// The expression spans of every site of `declarations`, by site name, for
/// the unit's region map (FR-096).
pub(crate) fn site_spans(
    declarations: &[ProbabilisticDeclaration],
) -> impl Iterator<Item = (String, fsl_forms::ExpressionSpans)> + '_ {
    declarations
        .iter()
        .enumerate()
        .flat_map(|(index, declaration)| {
            let mut sites: Vec<(Site, Option<fsl_forms::ExpressionSpans>)> = Vec::new();
            match declaration {
                ProbabilisticDeclaration::Random(form) => {
                    sites.push((Site::Declaration, spanned(form.span)));
                    sites.push((Site::Parameter, spanned(form.parameter.span)));
                    for (pair, value) in form.support.iter().enumerate() {
                        sites.push((Site::Value(pair), Some(value.value.spans.clone())));
                        sites.push((Site::Weight(pair), spanned(value.weight.span)));
                    }
                }
                ProbabilisticDeclaration::Reward(form) => {
                    sites.push((Site::Declaration, spanned(form.span)));
                    sites.push((Site::Reward, Some(form.expression.spans.clone())));
                }
                ProbabilisticDeclaration::Delay(form) => {
                    sites.push((Site::Declaration, spanned(form.span)));
                }
                ProbabilisticDeclaration::Workload(form) => {
                    sites.push((Site::Declaration, spanned(form.span)));
                    for (weight, written) in form.weights.iter().enumerate() {
                        sites.push((Site::Weight(weight), spanned(written.weight.span)));
                    }
                }
                ProbabilisticDeclaration::Claim(form) => {
                    sites.push((Site::Declaration, spanned(form.span)));
                    if let Some(over) = &form.over {
                        sites.push((Site::Over, spanned(over.name.span)));
                    }
                    for (position, expression) in super::claim::claim_expressions(form)
                        .into_iter()
                        .enumerate()
                    {
                        sites.push((Site::Expression(position), Some(expression.spans.clone())));
                    }
                    if let fsl_forms::ProbabilisticBody::Probability {
                        event: fsl_forms::EventForm::Temporal(formula),
                        ..
                    } = &form.body
                    {
                        for (id, node) in formula.iter() {
                            if let fsl_forms::TemporalNodeForm::Operator(operator) = node {
                                if let Some(interval) = &operator.interval {
                                    sites.push((
                                        Site::Application(id.index()),
                                        spanned(operator.span),
                                    ));
                                    sites.push((
                                        Site::Interval(id.index()),
                                        spanned(interval.span()),
                                    ));
                                }
                                sites.push((
                                    Site::Operator(id.index()),
                                    spanned(operator.operator_span),
                                ));
                            }
                        }
                    }
                    for (position, value) in super::claim::claim_exact_values(form)
                        .into_iter()
                        .enumerate()
                    {
                        sites.push((Site::Exact(position), spanned(value.span)));
                    }
                }
            }
            sites
                .into_iter()
                .filter_map(move |(site, spans)| Some((site_name(index, site), spans?)))
        })
}

/// The key of the model's own object type whose identity is `declaring`.
/// `None` when the declaring type is none of the model's object types: no
/// key then names its `model` node, so lowering roots nothing and emission
/// refuses the declaration with its locus.
fn declaring_key_of(
    objects: &BTreeMap<Identifier, DeclarationKey>,
    object_types: &BTreeMap<DeclarationKey, EffectiveId>,
    declaring: &EffectiveId,
) -> Option<DeclarationKey> {
    objects
        .values()
        .find(|candidate| object_types.get(*candidate) == Some(declaring))
        .cloned()
}

/// What the declarations are resolved and typed against.
pub(crate) struct ProbabilisticInput<'a> {
    pub(crate) scope: &'a Scope,
    pub(crate) signatures: &'a Signatures,
    pub(crate) dispatch_tables: &'a [DispatchTable],
    pub(crate) models: &'a [AdmittedModel],
    /// The unit's clock-reading declarations, whose calls read clocks.
    pub(crate) clock_reading: &'a [super::super::assemble::ClockReadingDeclaration],
    /// Each `model` alias's object types, by artifact id.
    pub(crate) model_objects: &'a super::super::ModelTypeTable,
    /// Each object type's effective identity, by its declaration key.
    pub(crate) object_types: &'a BTreeMap<DeclarationKey, EffectiveId>,
    /// The checked time source of each timed model.
    pub(crate) time_sources: &'a [ModelTimeSource],
    /// The time units of the unit graph.
    pub(crate) time_units: &'a TimeUnits,
    /// Every read of an operation parameter by a checked precondition.
    pub(crate) preconditions: &'a [PreconditionRead],
    /// Every header profile selection of the unit.
    pub(crate) profiles: &'a [fsl_foundation::selection::AuthoredProfileSelection],
    pub(crate) limits: CheckingLimits,
    /// The source unit each declaration of the unit was written in, by its
    /// position: a source object type is visible only in the unit that declares
    /// it (FR-569).
    pub(crate) declaration_owners: &'a [Option<fsl_foundation::source::provenance::RawSourceRef>],
    /// The source unit each task-set declaration was written in, by its position.
    pub(crate) task_set_owners: &'a [Option<fsl_foundation::source::provenance::RawSourceRef>],
    pub(crate) cancel: &'a filament_exact::Cancel,
}

/// The source unit a name is resolved in, `None` when it has none.
#[derive(Clone, Copy)]
pub(crate) struct Seen<'o>(Option<&'o fsl_foundation::source::provenance::RawSourceRef>);

/// Why an operation name resolves to no single operation.
pub(crate) enum Unresolved {
    Missing,
    Ambiguous,
}

impl<'a> ProbabilisticInput<'a> {
    /// The source unit task-set declaration `declaration` was written in.
    pub(crate) fn seen_by_task_set(&self, declaration: usize) -> Seen<'_> {
        Seen(
            self.task_set_owners
                .get(declaration)
                .and_then(Option::as_ref),
        )
    }

    /// The source unit probabilistic declaration `declaration` was written in.
    pub(crate) fn seen_by(&self, declaration: usize) -> Seen<'_> {
        Seen(
            self.declaration_owners
                .get(declaration)
                .and_then(Option::as_ref),
        )
    }

    /// Whether the source object type `key` is visible to `seen`: a source model is
    /// seen only by the unit that declares it (FR-569). Every other key, and a call
    /// that names no unit, is visible.
    fn visible(&self, seen: Seen<'_>, key: &DeclarationKey) -> bool {
        let Seen(owner) = seen;
        self.models
            .iter()
            .filter(|model| model.declares(key))
            .all(|model| model.visible_in(owner))
    }

    /// The time source of the model of `alias` on the package `package`:
    /// two units may bind one alias to two packages (FR-480 "Selections and
    /// imports"), so the alias alone does not name the model.
    pub(crate) fn time_source(&self, alias: &str, package: &str) -> Option<&'a ModelTimeSource> {
        let model = self
            .models
            .iter()
            .find(|model| model.alias() == Some(alias) && model.selection().identity == package)?;
        self.time_sources.iter().find(|source| source.times(model))
    }

    /// The object types of the model `alias` as the unit `seen` reads them:
    /// of the package that unit binds `alias` to (FR-480 "Selections and
    /// imports"), or of the only package that binds it when the unit binds
    /// none.
    fn objects_of(
        &self,
        alias: &str,
        seen: Seen<'_>,
    ) -> Option<&'a BTreeMap<Identifier, DeclarationKey>> {
        let package = self.scope.model_spellings().package_identity(seen.0, alias);
        self.model_objects.read(alias, package)
    }

    /// The identity of the package the unit `seen` reads its model alias
    /// `alias` as.
    fn package_identity(&self, alias: &str, seen: Seen<'_>) -> String {
        self.scope
            .model_spellings()
            .package_identity(seen.0, alias)
            .map(str::to_owned)
            .or_else(|| {
                self.objects_of(alias, seen)?
                    .values()
                    .next()
                    .map(|key| key.package.clone())
            })
            .unwrap_or_default()
    }

    /// The operation `written` names: in the model `model` only when given,
    /// else in every selected model.
    pub(crate) fn operation(
        &self,
        written: &NameForm,
        model: Option<&str>,
        seen: Seen<'_>,
    ) -> Result<(ProbabilisticOperation, &'a OperationDeclaration), Unresolved> {
        let segments: Vec<&str> = written.name.split("::").collect();
        let (alias, object, operation) = match segments[..] {
            [alias, object, operation] => (Some(alias), object, operation),
            [object, operation] => (None, object, operation),
            _ => return Err(Unresolved::Missing),
        };
        let object = Identifier::new(object).map_err(|_| Unresolved::Missing)?;
        let candidates: Vec<(&String, &DeclarationKey)> = self
            .model_objects
            .aliases()
            .filter(|(candidate, _)| {
                alias.is_none_or(|alias| candidate.as_str() == alias)
                    && model.is_none_or(|model| candidate.as_str() == model)
            })
            .filter_map(|(candidate, _)| {
                let key = self.objects_of(candidate, seen)?.get(&object)?;
                self.visible(seen, key).then_some((candidate, key))
            })
            .collect();
        let (alias, key) = match candidates[..] {
            [] => return Err(Unresolved::Missing),
            [found] => found,
            _ => return Err(Unresolved::Ambiguous),
        };
        let objects = self.objects_of(alias, seen).ok_or(Unresolved::Missing)?;
        let context = self
            .object_types
            .get(key)
            .ok_or(Unresolved::Missing)?
            .clone();
        let (declaring, declaration) =
            match self
                .scope
                .operations()
                .resolve(self.scope.types(), context, operation)
            {
                OperationLookup::Declared {
                    declaring,
                    operation,
                } => (declaring, operation),
                OperationLookup::Missing => return Err(Unresolved::Missing),
                OperationLookup::Ambiguous(_) => return Err(Unresolved::Ambiguous),
            };
        let resolved = ClauseOperation {
            declaring: declaring.clone(),
            declaration: declaration.clone(),
        };
        let key = self
            .models
            .iter()
            .filter(|candidate| {
                candidate.alias() == Some(alias.as_str())
                    && self.scope.model_spellings().reads(seen.0, candidate)
            })
            .find_map(|candidate| candidate.operation_key(&resolved))
            .ok_or(Unresolved::Missing)?;
        Ok((
            ProbabilisticOperation {
                model: alias.clone(),
                key: key.clone(),
                declaring_key: declaring_key_of(objects, self.object_types, &declaring),
                declaring,
                name: declaration.name().to_owned(),
            },
            declaration,
        ))
    }

    /// FR-185 "Workloads": what the `on` name of a workload names, resolved as
    /// FR-230 resolves a time member: first as a model alias of the unit and,
    /// failing that, as an object type of the unit's own source model, whose
    /// operations alone the workload then weighs. The model alias and the
    /// source object type, when one is named.
    fn workload_target(
        &self,
        written: &str,
        declaration: usize,
    ) -> Option<(String, Option<DeclarationKey>)> {
        if self.model_objects.contains_alias(written) {
            return Some((written.to_owned(), None));
        }
        let object = Identifier::new(written).ok()?;
        let key = self
            .objects_of(super::super::source_model::ALIAS, self.seen_by(declaration))?
            .get(&object)?;
        if !self.visible(self.seen_by(declaration), key) {
            return None;
        }
        Some((
            super::super::source_model::ALIAS.to_owned(),
            Some(key.clone()),
        ))
    }

    /// Every operation of the model `alias`, each with its spelling
    /// `Type::op`, in object type then declaration order.
    fn model_operations(
        &self,
        alias: &str,
        only: Option<&DeclarationKey>,
        seen: Seen<'_>,
    ) -> Vec<(EffectiveId, &'a str, String)> {
        let Some(objects) = self.objects_of(alias, seen) else {
            return Vec::new();
        };
        let mut operations = Vec::new();
        if let Some(only) = only {
            // A source-object workload weighs the type's effective view: each
            // operation it declares or inherits, an ancestor's redefined
            // operation hidden by the type's own. A name several unrelated
            // ancestors declare keeps every nearest declaration, as the type's
            // instances carry each (FR-104 refuses only a written `Type::op`
            // that names several).
            let Some(of) = self.object_types.get(only) else {
                return operations;
            };
            let types = self.scope.types();
            let reachable: Vec<(&Identifier, &EffectiveId)> = objects
                .iter()
                .filter_map(|(artifact, key)| Some((artifact, self.object_types.get(key)?)))
                .filter(|(_, declaring)| types.conforms(of.clone(), (*declaring).clone()))
                .collect();
            for (artifact, declaring) in &reachable {
                for operation in self.scope.operations().declared_by((*declaring).clone()) {
                    let hidden = reachable.iter().any(|(_, other)| {
                        other != declaring
                            && types.conforms((*other).clone(), (*declaring).clone())
                            && self
                                .scope
                                .operations()
                                .declared_by((*other).clone())
                                .iter()
                                .any(|redefined| redefined.name() == operation.name())
                    });
                    if !hidden {
                        operations.push((
                            (*declaring).clone(),
                            operation.name(),
                            format!("{}::{}", artifact.as_str(), operation.name()),
                        ));
                    }
                }
            }
            return operations;
        }
        for (artifact, key) in objects {
            let Some(declaring) = self.object_types.get(key).cloned() else {
                continue;
            };
            for operation in self.scope.operations().declared_by(declaring.clone()) {
                operations.push((
                    declaring.clone(),
                    operation.name(),
                    format!("{}::{}", artifact.as_str(), operation.name()),
                ));
            }
        }
        operations
    }

    /// The object type of the model `alias` whose supertype lineage declares
    /// every operation of the model: the one type a package's workload node
    /// names as its model (FSpec FR-640). When several types qualify, the one
    /// conforming to the fewest of the model's types, then the first in key
    /// order. `None` when the model's operations share no such type.
    fn workload_model(
        &self,
        alias: &str,
        only: Option<&DeclarationKey>,
        seen: Seen<'_>,
    ) -> Option<DeclarationKey> {
        let objects = self.objects_of(alias, seen)?;
        let types = self.scope.types();
        let declaring: Vec<EffectiveId> = self
            .model_operations(alias, only, seen)
            .into_iter()
            .map(|(declaring, _, _)| declaring)
            .collect();
        let identities: Vec<(&DeclarationKey, EffectiveId)> = objects
            .values()
            .filter(|key| only.is_none_or(|only| only == *key))
            .filter_map(|key| Some((key, self.object_types.get(key)?.clone())))
            .collect();
        identities
            .iter()
            .filter(|(_, candidate)| {
                declaring
                    .iter()
                    .all(|declaring| types.conforms(candidate.clone(), declaring.clone()))
            })
            .min_by_key(|(key, candidate)| {
                let lineage = identities
                    .iter()
                    .filter(|(_, ancestor)| types.conforms(candidate.clone(), ancestor.clone()))
                    .count();
                (lineage, (*key).clone())
            })
            .map(|(key, _)| (*key).clone())
    }

    /// A typer over this input's scope, charging `nodes`.
    pub(super) fn typer<'t>(
        &'t self,
        nodes: &'t mut u64,
        cx: &'t mut CheckContext<'_, Scope>,
        seen: Seen<'_>,
    ) -> Typer<'t>
    where
        'a: 't,
    {
        Typer::new(
            self.scope,
            self.signatures,
            self.limits,
            nodes,
            ClauseKind::Body,
        )
        .with_cancel(Some(self.cancel))
        .with_source_owner(seen.source().cloned())
        .with_context(cx.reborrow(self.scope))
    }
}

impl<'a> Seen<'a> {
    /// The source unit in which this probabilistic declaration was written.
    pub(crate) fn source(self) -> Option<&'a fsl_foundation::source::provenance::RawSourceRef> {
        self.0
    }
}

/// The refusal of an operation name that resolves to no single operation.
pub(super) fn unresolved(unresolved: Unresolved, written: &NameForm) -> ProbabilisticCause {
    match unresolved {
        Unresolved::Missing => ProbabilisticCause::UnresolvedOperation {
            name: written.name.clone(),
            span: written.span,
        },
        Unresolved::Ambiguous => ProbabilisticCause::AmbiguousOperation {
            name: written.name.clone(),
            span: written.span,
        },
    }
}

/// An exact weight at `location`: positive for a distribution and
/// non-negative for a workload.
fn weight(
    value: &fsl_forms::ExactValueForm,
    ceiling: u64,
    location: Location,
    zero_is_valid: bool,
    owner: impl FnOnce() -> WeightOwner,
) -> Result<Rational, SemanticCheckRefusal> {
    let span = value.span;
    let rational = exact::value(value, ceiling)
        .map_err(|fault| super::exact_refusal(fault, ceiling, span, location))?;
    if rational.numerator().is_negative() || (!zero_is_valid && rational.is_zero()) {
        return Err(refusal(ProbabilisticCause::InvalidWeight {
            owner: owner(),
            span,
        }));
    }
    Ok(rational)
}

/// The literal value a checked support value is, admitted into its type's
/// integer interval when it is coerced into one.
pub(super) fn literal(node: CheckedNode<'_>) -> Option<CheckedLiteral> {
    match node.kind() {
        NodeKind::Literal(literal) => Some(literal.clone()),
        NodeKind::Coerce(operand, interval) => match node.at(*operand).kind() {
            NodeKind::Literal(CheckedLiteral(Value::Integer(value)))
                if interval.contains(value) =>
            {
                Some(CheckedLiteral(Value::Integer(value.clone())))
            }
            _ => None,
        },
        _ => None,
    }
}

/// A broken invariant of this check, never a refusal of the input.
fn fault(location: Location, invariant: &'static str) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location,
        cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
            filament_semantic_value::catalog::InternalFault::new("S3", invariant),
        )))),
    }
}

/// The checks of one pass, and what they recorded.
pub(crate) struct Checked {
    pub(crate) model: CheckedProbabilisticModel,
    pub(crate) formed_units: UnitTable,
    pub(crate) refusals: Vec<SemanticCheckRefusal>,
}

/// Checks the `random`, `reward` and `workload` declarations of
/// `declarations`, charging `nodes`; a claim is checked by
/// [`super::claim`].
pub(crate) fn check(
    declarations: &[ProbabilisticDeclaration],
    input: &ProbabilisticInput<'_>,
    cx: &mut CheckContext<'_, Scope>,
    nodes: &mut u64,
) -> Checked {
    let mut pass = Pass {
        input,
        model: CheckedProbabilisticModel::default(),
        distributions: Vec::new(),
        rewards: Vec::new(),
        workloads: Vec::new(),
        delays: Vec::new(),
        formed_units: UnitTable::default(),
        refusals: Vec::new(),
    };
    for (index, declaration) in declarations.iter().enumerate() {
        match declaration {
            ProbabilisticDeclaration::Random(form) => pass.random(index, form, cx, nodes),
            ProbabilisticDeclaration::Reward(form) => pass.reward(index, form, cx, nodes),
            ProbabilisticDeclaration::Delay(form) => pass.delay(index, form),
            ProbabilisticDeclaration::Workload(form) => pass.workload(index, form),
            ProbabilisticDeclaration::Claim(_) => {}
        }
    }
    // A claim names workloads and rewards declared anywhere in the unit, so
    // it is checked once every declaration is.
    for (index, declaration) in declarations.iter().enumerate() {
        if let ProbabilisticDeclaration::Claim(form) = declaration {
            pass.claim(index, form, cx, nodes);
        }
    }
    pass.preconditions();
    Checked {
        model: pass.model,
        formed_units: pass.formed_units,
        refusals: pass.refusals,
    }
}

pub(super) struct Pass<'i, 'a> {
    pub(super) input: &'i ProbabilisticInput<'a>,
    pub(super) model: CheckedProbabilisticModel,
    /// Each (operation, parameter) a `random` declaration resolved to, so a
    /// second is a duplicate, and a precondition read of it refuses,
    /// whether or not its distribution was admitted.
    distributions: Vec<(ProbabilisticOperation, String)>,
    /// Each (operation, name) a `reward` declaration resolved to.
    rewards: Vec<(DeclarationKey, String)>,
    /// Each workload name declared so far, with its name span.
    workloads: Vec<(String, Span)>,
    /// Each operation a `delay` declaration resolved to on a `time dense`
    /// model.
    delays: Vec<DeclarationKey>,
    /// Compound units formed by reward typing, retained until lowering.
    formed_units: UnitTable,
    pub(super) refusals: Vec<SemanticCheckRefusal>,
}

impl Pass<'_, '_> {
    fn refuse(&mut self, cause: ProbabilisticCause) {
        self.refusals.push(refusal(cause));
    }

    #[implements("FR-480-AC-20")]
    fn random(
        &mut self,
        index: usize,
        form: &RandomForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) {
        let (operation, declaration) =
            match self
                .input
                .operation(&form.operation, None, self.input.seen_by(index))
            {
                Ok(resolved) => resolved,
                Err(fault) => return self.refuse(unresolved(fault, &form.operation)),
            };
        let parameter = form.parameter.name.as_str();
        let Some((position, (_, value_type))) = declaration
            .parameters()
            .iter()
            .enumerate()
            .find(|(_, (name, _))| name.as_str() == parameter)
        else {
            return self.refuse(ProbabilisticCause::UnresolvedParameter {
                operation: form.operation.name.clone(),
                parameter: parameter.to_owned(),
                span: form.parameter.span,
            });
        };
        let names = || (form.operation.name.clone(), parameter.to_owned());
        if self
            .distributions
            .iter()
            .any(|(earlier, name)| earlier.key == operation.key && name.as_str() == parameter)
        {
            let (operation, parameter) = names();
            return self.refuse(ProbabilisticCause::DuplicateDistribution {
                operation,
                parameter,
                span: form.span,
            });
        }
        self.distributions
            .push((operation.clone(), parameter.to_owned()));
        let mut refusals: Vec<SemanticCheckRefusal> = Vec::new();
        let mut support: Vec<(CheckedLiteral, Rational)> = Vec::with_capacity(form.support.len());
        let mut seen: Vec<CheckedLiteral> = Vec::with_capacity(form.support.len());
        for (pair_index, pair) in form.support.iter().enumerate() {
            let weight = weight(
                &pair.weight,
                self.input.limits.rational_bits(),
                site_location(index, Site::Weight(pair_index)),
                false,
                || {
                    let (operation, parameter) = names();
                    WeightOwner::Parameter {
                        operation,
                        parameter,
                    }
                },
            );
            let value_span = pair.value.spans.at(&[]).unwrap_or(pair.span);
            let location = site_location(index, Site::Value(pair_index));
            let typed = self
                .input
                .typer(nodes, cx, self.input.seen_by(index))
                .check_as(&pair.value.expression, value_type, &location);
            let value = match typed {
                Ok(body) => literal(body.root()),
                Err(refusal) if refusal.cause.code() == Code::IllTyped => None,
                Err(refusal) => {
                    refusals.extend(weight.err());
                    refusals.push(refusal);
                    continue;
                }
            };
            let Some(value) = value else {
                refusals.extend(weight.err());
                let (operation, parameter) = names();
                refusals.push(refusal(ProbabilisticCause::ValueOutsideType {
                    operation,
                    parameter,
                    span: value_span,
                }));
                continue;
            };
            if seen.contains(&value) {
                let (operation, parameter) = names();
                refusals.push(refusal(ProbabilisticCause::RepeatedSupportValue {
                    operation,
                    parameter,
                    span: value_span,
                }));
            }
            seen.push(value.clone());
            match weight {
                Ok(weight) => support.push((value, weight)),
                Err(refused) => refusals.push(refused),
            }
        }
        if !refusals.is_empty() || support.len() != form.support.len() {
            self.refusals.extend(refusals);
            return;
        }
        match self.probabilities(index, support) {
            Ok(support) => self.model.random_parameters.push(RandomParameter {
                declared: index,
                operation,
                parameter: parameter.to_owned(),
                position,
                value_type: value_type.clone(),
                support,
            }),
            Err(refused) => self.refusals.push(refused),
        }
    }

    /// Each value's probability: its weight over the sum of the weights.
    /// The running sum is bounded by the `s3.rational_bits` ceiling, as a written
    /// value is, measured after each addition, so in-limit weights with
    /// coprime denominators cannot grow it without bound; its refusal is
    /// located at the parameter it names. The handle is polled before each
    /// addition (FR-185 "Exact values").
    fn probabilities(
        &self,
        index: usize,
        support: Vec<(CheckedLiteral, Rational)>,
    ) -> Result<Vec<SupportValue>, SemanticCheckRefusal> {
        let location = site_location(index, Site::Declaration);
        let ceiling = self.input.limits.rational_bits();
        let mut total = Rational::from_integer(filament_exact::Integer::zero());
        for (_, weight) in &support {
            if self.input.cancel.poll() {
                return Err(super::super::check::cancelled_refusal(&location));
            }
            total = total.add(weight);
            let bits = total.max_part_bits();
            if bits > ceiling {
                return Err(super::limit_refusal(
                    super::Excess { bits, ceiling },
                    site_location(index, Site::Parameter),
                ));
            }
        }
        support
            .into_iter()
            .map(|(value, weight)| {
                if self.input.cancel.poll() {
                    return Err(super::super::check::cancelled_refusal(&location));
                }
                // `total` is a sum of positive weights, so it is not zero.
                let probability = weight.div(&total).ok_or_else(|| {
                    fault(location.clone(), "probabilistic-weight-sum-is-nonzero")
                })?;
                Ok(SupportValue {
                    value,
                    weight,
                    probability,
                })
            })
            .collect()
    }

    #[implements("FR-480-AC-20")]
    fn reward(
        &mut self,
        index: usize,
        form: &RewardForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) {
        let reads = super::reward(form);
        let (operation, declaration) =
            match self
                .input
                .operation(&form.operation, None, self.input.seen_by(index))
            {
                Ok(resolved) => resolved,
                Err(fault) => {
                    self.refusals.extend(reads.into_iter().map(refusal));
                    return self.refuse(unresolved(fault, &form.operation));
                }
            };
        let name = form.name.name.as_str();
        let declared = (operation.key.clone(), name.to_owned());
        if self.rewards.contains(&declared) {
            self.refusals.extend(reads.into_iter().map(refusal));
            return self.refuse(ProbabilisticCause::DuplicateReward {
                reward: name.to_owned(),
                operation: form.operation.name.clone(),
                span: form.span,
            });
        }
        self.rewards.push(declared);
        if !reads.is_empty() {
            self.refusals.extend(reads.into_iter().map(refusal));
            return;
        }
        let parameters = declaration.parameters().to_vec();
        let location = site_location(index, Site::Reward);
        match self.typed_reward(
            form,
            &parameters,
            &location,
            self.input.seen_by(index),
            cx,
            nodes,
        ) {
            Ok((body, slots, slot_names)) => {
                let typed = body.root().value_type();
                // A `BoundedQuantity` reward type is a conservative refusal:
                // no source form builds the type yet (QSL-1155), and the
                // reward arithmetic has no bound-checked accumulation.
                if !matches!(
                    typed,
                    ValueType::Integer | ValueType::Int(_) | ValueType::Quantity(_)
                ) {
                    return self.refuse(ProbabilisticCause::RewardType {
                        reward: name.to_owned(),
                        operation: form.operation.name.clone(),
                        span: expression_span(&form.expression, form.span),
                    });
                }
                self.model.rewards.push(Reward {
                    declared: index,
                    name: name.to_owned(),
                    operation,
                    parameters,
                    body,
                    slots,
                    slot_names,
                    function: None,
                    expression_operand: None,
                    declaring_node: None,
                    function_mode: None,
                });
            }
            Err(refusal) => self.refusals.push(refusal),
        }
    }

    /// The reward's expression typed over the operation's parameters, with
    /// its definedness checked.
    #[implements("FR-480-AC-20")]
    fn typed_reward(
        &mut self,
        form: &RewardForm,
        parameters: &[(String, ValueType)],
        location: &Location,
        seen: Seen<'_>,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<(CheckedBody, usize, Vec<String>), SemanticCheckRefusal> {
        let mut typer = self.input.typer(nodes, cx, seen);
        bind_parameters(&mut typer, parameters, location)?;
        let body = typer.infer(&form.expression.expression, None, location)?;
        let slots = typer.slots();
        let slot_names = typer.slot_names().to_vec();
        Definedness::new(
            parameters.len(),
            self.input.dispatch_tables,
            &self.input.scope.dispatch_operations,
        )
        .check(body.root())?;
        self.formed_units.append(typer.into_formed_units());
        Ok((body, slots, slot_names))
    }

    /// FR-253: a `delay` declaration, admitted on an operation of a `time
    /// dense` model only, with an exact distribution in the model's unit.
    fn delay(&mut self, index: usize, form: &DelayForm) {
        let (operation, _) =
            match self
                .input
                .operation(&form.operation, None, self.input.seen_by(index))
            {
                Ok(resolved) => resolved,
                Err(fault) => return self.refuse(unresolved(fault, &form.operation)),
            };
        let name = form.operation.name.as_str();
        let Some(source) = self
            .input
            .time_source(&operation.model, &operation.key.package)
            .filter(|source| matches!(source.source, TimeSourceKind::Dense))
        else {
            return self.refuse(ProbabilisticCause::DelayOnUntimedModel {
                operation: name.to_owned(),
                span: form.span,
            });
        };
        let malformed = |fault: DelayFault, span: Span| {
            refusal(ProbabilisticCause::InvalidDelay {
                operation: name.to_owned(),
                fault,
                span,
            })
        };
        if self.delays.contains(&operation.key) {
            return self
                .refusals
                .push(malformed(DelayFault::RepeatedDeclaration, form.span));
        }
        self.delays.push(operation.key.clone());
        match self.distribution(index, form, source, &malformed) {
            Ok(distribution) => self.model.delays.push(Delay {
                declared: index,
                operation,
                distribution,
            }),
            Err(refused) => self.refusals.push(refused),
        }
    }

    /// The exact distribution `form` writes, in `source`'s unit.
    fn distribution(
        &self,
        index: usize,
        form: &DelayForm,
        source: &ModelTimeSource,
        malformed: &dyn Fn(DelayFault, Span) -> SemanticCheckRefusal,
    ) -> Result<DelayDistribution, SemanticCheckRefusal> {
        let ceiling = self.input.limits.rational_bits();
        let location = site_location(index, Site::Declaration);
        let exact = |value: &fsl_forms::ExactValueForm| {
            exact::value(value, ceiling)
                .map_err(|fault| super::exact_refusal(fault, ceiling, value.span, location.clone()))
        };
        let units = self.input.time_units;
        let target = units
            .target(&source.unit)
            .ok()
            .flatten()
            .ok_or_else(|| fault(location.clone(), "delay-time-source-unit-is-a-time-unit"))?;
        let quantity = |written: &QuantityForm| -> Result<Rational, SemanticCheckRefusal> {
            let magnitude = exact(&written.magnitude)?;
            units
                .convert(&magnitude, &written.unit.name, &target)
                .map_err(|cause| SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::Temporal(Edge::new(
                        super::super::TemporalCause::TimeQuantity {
                            cause: Box::new(cause),
                            span: written.unit.span,
                        },
                    ))),
                })
        };
        let positive = |value: &Rational| !value.is_zero() && !value.numerator().is_negative();
        match &form.distribution {
            DelayDistributionForm::Uniform { range: None } => Ok(DelayDistribution::Uniform),
            DelayDistributionForm::Uniform { range: Some(range) } => {
                let (a, b) = (quantity(&range.0)?, quantity(&range.1)?);
                if a.numerator().is_negative() || b.sub(&a).numerator().is_negative() {
                    return Err(malformed(DelayFault::UniformRange, form.distribution_span));
                }
                Ok(DelayDistribution::UniformRange { a, b })
            }
            DelayDistributionForm::Exponential { rate: written } => {
                let rate = exact(written)?;
                if !positive(&rate) {
                    return Err(malformed(DelayFault::NonPositiveRate, written.span));
                }
                Ok(DelayDistribution::Exponential { rate })
            }
            DelayDistributionForm::Discrete { delays } => {
                let mut checked: Vec<(Rational, Rational)> = Vec::with_capacity(delays.len());
                let mut first_fault = None;
                for written in delays {
                    let delay = quantity(&written.delay)?;
                    let weight = exact(&written.weight)?;
                    let fault = if delay.numerator().is_negative() {
                        Some((DelayFault::NegativeDelay, written.delay.span))
                    } else if checked.iter().any(|(earlier, _)| *earlier == delay) {
                        Some((DelayFault::RepeatedDelay, written.delay.span))
                    } else if !positive(&weight) {
                        Some((DelayFault::NonPositiveWeight, written.weight.span))
                    } else {
                        None
                    };
                    match fault {
                        Some(fault) => {
                            first_fault.get_or_insert(fault);
                        }
                        None => checked.push((delay, weight)),
                    }
                }
                match first_fault {
                    Some((fault, span)) => Err(malformed(fault, span)),
                    None => Ok(DelayDistribution::Discrete(checked)),
                }
            }
        }
    }

    fn workload(&mut self, index: usize, form: &WorkloadForm) {
        let workload = form.name.name.as_str();
        let model = form.model.name.as_str();
        // A claim names a workload by its name alone (FR-186), so a name
        // names one workload of the package, whichever model it is on.
        if let Some((_, first)) = self
            .workloads
            .iter()
            .find(|(earlier, _)| earlier.as_str() == workload)
        {
            let first = *first;
            return self.refuse(ProbabilisticCause::DuplicateWorkload {
                workload: workload.to_owned(),
                span: form.name.span,
                related: [first, form.name.span],
            });
        }
        self.workloads.push((workload.to_owned(), form.name.span));
        let Some((alias, only)) = self.input.workload_target(model, index) else {
            return self.refuse(ProbabilisticCause::UnresolvedModel {
                workload: workload.to_owned(),
                model: model.to_owned(),
                span: form.model.span,
            });
        };
        let model = alias.as_str();
        let weighable = only.as_ref().map(|only| {
            self.input
                .model_operations(model, Some(only), self.input.seen_by(index))
        });
        let mut refusals: Vec<SemanticCheckRefusal> = Vec::new();
        let mut weighted: Vec<DeclarationKey> = Vec::new();
        let mut weights: Vec<(ProbabilisticOperation, Rational)> = Vec::new();
        for (position, written) in form.weights.iter().enumerate() {
            let weight = weight(
                &written.weight,
                self.input.limits.rational_bits(),
                site_location(index, Site::Weight(position)),
                true,
                || WeightOwner::Workload {
                    workload: workload.to_owned(),
                    operation: written.operation.name.clone(),
                },
            );
            let operation = match self.input.operation(
                &written.operation,
                Some(model),
                self.input.seen_by(index),
            ) {
                Ok((operation, _))
                    if weighable.as_ref().is_none_or(|weighable| {
                        weighable.iter().any(|(declaring, name, _)| {
                            *declaring == operation.declaring && *name == operation.name.as_str()
                        })
                    }) =>
                {
                    operation
                }
                Ok(_) | Err(Unresolved::Missing) => {
                    refusals.extend(weight.err());
                    refusals.push(refusal(ProbabilisticCause::UnknownOperation {
                        workload: workload.to_owned(),
                        operation: written.operation.name.clone(),
                        span: written.operation.span,
                    }));
                    continue;
                }
                Err(fault @ Unresolved::Ambiguous) => {
                    refusals.extend(weight.err());
                    refusals.push(refusal(unresolved(fault, &written.operation)));
                    continue;
                }
            };
            if weighted.contains(&operation.key) {
                refusals.extend(weight.err());
                refusals.push(refusal(ProbabilisticCause::DuplicateWeight {
                    workload: workload.to_owned(),
                    operation: written.operation.name.clone(),
                    span: written.span,
                }));
                continue;
            }
            weighted.push(operation.key.clone());
            match weight {
                Ok(weight) => weights.push((operation, weight)),
                Err(refused) => refusals.push(refused),
            }
        }
        for (declaring, name, spelled) in
            self.input
                .model_operations(model, only.as_ref(), self.input.seen_by(index))
        {
            let covered = form.weights.iter().any(|written| {
                self.input
                    .operation(&written.operation, Some(model), self.input.seen_by(index))
                    .is_ok_and(|(operation, _)| {
                        operation.declaring == declaring && operation.name.as_str() == name
                    })
            });
            if !covered {
                refusals.push(refusal(ProbabilisticCause::IncompleteWorkload {
                    workload: workload.to_owned(),
                    operation: spelled,
                    span: form.span,
                }));
            }
        }
        if !refusals.is_empty() {
            self.refusals.extend(refusals);
            return;
        }
        self.model.workloads.push(Workload {
            declared: index,
            name: workload.to_owned(),
            model: model.to_owned(),
            package: self
                .input
                .package_identity(model, self.input.seen_by(index)),
            model_key: self
                .input
                .workload_model(model, only.as_ref(), self.input.seen_by(index)),
            weights,
        });
    }

    /// Every precondition read of a random parameter refuses at the read,
    /// whether or not the parameter's distribution was admitted.
    fn preconditions(&mut self) {
        for read in self.input.preconditions {
            let random = self.distributions.iter().any(|(operation, parameter)| {
                operation.declaring == read.declaring
                    && operation.name.as_str() == read.operation.as_str()
                    && parameter.as_str() == read.parameter.as_str()
            });
            if random {
                self.refusals.push(SemanticCheckRefusal {
                    location: read.location.clone(),
                    cause: Box::new(CheckCause::Probabilistic(Box::new(
                        ProbabilisticCause::RandomReadInPrecondition {
                            operation: read.operation.clone(),
                            parameter: read.parameter.clone(),
                            precondition: read.site.clone(),
                        },
                    ))),
                });
            }
        }
    }
}

/// The span of `expression`'s root, or `fallback`.
fn expression_span(expression: &ExpressionForm, fallback: Span) -> Span {
    expression.spans.at(&[]).unwrap_or(fallback)
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod declaring_key_tests {
    use super::*;
    use filament_exact::OriginalDeclarationKey;

    fn id(node: &str) -> EffectiveId {
        EffectiveId::new(None, OriginalDeclarationKey::new("fixture", node))
    }

    fn key(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "fixture".into(),
            node: node.into(),
        }
    }

    /// FR-185-AC-12: a declaring type that is none of the model's object
    /// types has no key (never another package's key, never the
    /// operation's), so S3 neither refuses nor roots it, and emission
    /// refuses the declaration with its locus.
    #[test]
    fn a_declaring_type_outside_the_models_objects_has_no_key() {
        let own = key("own");
        let foreign = key("foreign");
        let objects = BTreeMap::from([(Identifier::new("Own").unwrap(), own.clone())]);
        let object_types = BTreeMap::from([(own.clone(), id("own")), (foreign, id("foreign"))]);
        assert_eq!(
            declaring_key_of(&objects, &object_types, &id("own")),
            Some(own)
        );
        assert_eq!(
            declaring_key_of(&objects, &object_types, &id("foreign")),
            None
        );
    }
}
