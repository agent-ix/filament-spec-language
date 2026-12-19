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

use crate::check::exact_ops::Exact;
use crate::check::node_walk::NodeWalk;
use crate::check::refusal::internal::semantic_stage;
use crate::check::source_facts::ProbabilisticModelFacts;
use crate::check::stage_exec::{stop_refusal, StageExec};
use crate::check::Edge;
use filament_checked::construct;
use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::probabilistic::{
    CheckedDelay, CheckedProbabilisticModel, CheckedRandomParameter, CheckedReadReward,
    CheckedReward, DelayDistribution, SupportValue,
};
use filament_checked::model::task::{ProbabilisticOperation, Workload};
use filament_checked::node::{CheckedLiteral, NodeKind};
use std::collections::BTreeMap;

use filament_exact::{EffectiveId, Identifier, NodeKey, Rational, Stop, Value, ValueType};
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
use super::super::refusal::{CheckCause, SemanticCheckRefusal};
use super::super::temporal_clause::ModelTimeSource;
use super::super::time_units::TimeUnits;
use super::super::AdmittedModel;
use super::claim::ClaimDraft;
use super::{
    exact, refusal, DelayFault, ProbabilisticCause, ProbabilisticDeclaration, WeightOwner,
};
use crate::family::CheckContext;
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::model::operation::{OperationDeclaration, OperationLookup};
use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::CheckedBody;
use filament_checked::CheckedNode;

mod package;
pub use package::{
    package_declared_task_operation, package_probabilistic_model, package_probabilistic_operation,
    PackageDelay, PackageDelayFamily, PackageLiteral, PackageProbabilistic,
    PackageProbabilisticRefusal, PackageRandomParameter, PackageReward, PackageSupport,
    PackageWeight, PackageWorkload,
};

/// A checked reward: a named integer or quantity expression over an
/// operation's parameters (FR-185 "Rewards").
#[derive(Debug)]
pub(crate) struct RewardDraft {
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
    /// literal body, which has no node. Set by `set_function`.
    expression_operand: Option<filament_exact::PathSegment>,
    /// The node of the object type that declares the operation: a `model`
    /// node, or a source object type's own node. Set with [`Self::function`].
    declaring_node: Option<NodeKey>,
    /// The mode the function is checked under. A declared clause function
    /// that is not an operation `body` is checked `Linked` (FR-952), which
    /// the reader's owner join requires of a `reward` function (FR-094, FR-770).
    function_mode: Option<filament_semantic_value::checking::CheckMode>,
}

impl RewardDraft {
    /// The location of the declaration, whose region is the declaration's
    /// label span.
    pub(crate) fn declaration_location(&self) -> Location {
        site_location(self.declared, Site::Declaration)
    }

    /// The source location of the reward expression.
    pub(crate) fn evaluation_location(&self) -> Location {
        site_location(self.declared, Site::Reward)
    }

    /// Record the function node the expression lowered to and the operand
    /// that names its content.
    /// The provider reward.
    pub(crate) fn publish(self, exact: Exact<'_>) -> Result<CheckedReward, Stop> {
        let value_type = self
            .body
            .root()
            .value_type()
            .checked_copy(exact.bounds(), exact.storage())?;
        Ok(filament_checked::construct::checked_reward(
            self.declared,
            self.name,
            self.operation,
            self.parameters,
            value_type,
            self.body,
            self.slots,
            self.slot_names,
            self.function,
            self.expression_operand,
            self.declaring_node,
            self.function_mode,
        ))
    }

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
    pub(crate) fn slot_names(&self) -> &[String] {
        &self.slot_names
    }

    /// The reward's declared name.
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// The operation the reward is declared on.
    pub(crate) fn operation(&self) -> &ProbabilisticOperation {
        &self.operation
    }

    /// The reward's value type: an integer or a quantity type.
    pub(crate) fn value_type(&self) -> &ValueType {
        self.body.root().value_type()
    }

    /// The operation's parameters, each with its type, in slot order: the
    /// expression reads parameter `i` at slot `i` and nothing else of the
    /// operation.
    pub(crate) fn parameters(&self) -> &[(String, ValueType)] {
        &self.parameters
    }

    /// The checked expression.
    pub(crate) fn expression(&self) -> CheckedNode<'_> {
        self.body.root()
    }
}

/// Every checked `random`, `reward` and `workload` declaration of a package,
/// each in declaration order (FR-185 "Outputs"), as the checker builds them.
/// [`Self::publish`] builds the provider's `CheckedProbabilisticModel`.
#[derive(Debug, Default)]
pub(crate) struct ProbabilisticModelDraft {
    random_parameters: Vec<CheckedRandomParameter>,
    pub(super) rewards: Vec<RewardDraft>,
    pub(super) read_rewards: Vec<CheckedReadReward>,
    workloads: Vec<Workload>,
    delays: Vec<CheckedDelay>,
    pub(super) claims: Vec<ClaimDraft>,
}

impl ProbabilisticModelDraft {
    /// Every random parameter.
    pub(crate) fn random_parameters(&self) -> &[CheckedRandomParameter] {
        &self.random_parameters
    }

    /// Every reward.
    pub(crate) fn rewards(&self) -> &[RewardDraft] {
        &self.rewards
    }

    /// Every checked delay distribution, in declaration order.
    pub(crate) fn delays(&self) -> &[CheckedDelay] {
        &self.delays
    }

    /// Every workload.
    pub(crate) fn workloads(&self) -> &[Workload] {
        &self.workloads
    }

    /// The workload declared `name`.
    pub(crate) fn workload(&self, name: &str) -> Option<&Workload> {
        self.workloads
            .iter()
            .find(|workload| workload.name() == name)
    }

    /// Every checked claim.
    pub(crate) fn claims(&self) -> &[ClaimDraft] {
        &self.claims
    }

    /// The checked claims, to assemble into a package (FR-498).
    pub(crate) fn claims_mut(&mut self) -> &mut [ClaimDraft] {
        &mut self.claims
    }

    /// Every reward, to record the node its function lowered to.
    pub(crate) fn rewards_mut(&mut self) -> &mut [RewardDraft] {
        &mut self.rewards
    }

    /// The provider model and its facts. Every stage that builds the model
    /// has run: the draft is consumed.
    pub(crate) fn publish(
        self,
        exact: Exact<'_>,
    ) -> Result<(CheckedProbabilisticModel, ProbabilisticModelFacts), Stop> {
        self.publish_with(Vec::new(), exact)
    }

    /// [`Self::publish`] with the already published claims of an admitted
    /// package after the checker's own.
    pub(crate) fn publish_with(
        self,
        admitted: Vec<(
            filament_checked::model::probabilistic::CheckedProbabilisticClaim,
            crate::check::source_facts::ClaimFacts,
        )>,
        exact: Exact<'_>,
    ) -> Result<(CheckedProbabilisticModel, ProbabilisticModelFacts), Stop> {
        let Self {
            random_parameters,
            rewards,
            read_rewards,
            workloads,
            delays,
            claims,
        } = self;
        let rewards = rewards
            .into_iter()
            .map(|reward| reward.publish(exact))
            .collect::<Result<Vec<_>, Stop>>()?;
        let (claims, claim_facts): (Vec<_>, Vec<_>) = claims
            .into_iter()
            .map(ClaimDraft::publish)
            .chain(admitted)
            .unzip();
        Ok((
            construct::checked_probabilistic_model(
                random_parameters,
                rewards,
                read_rewards,
                workloads,
                delays,
                claims,
            ),
            ProbabilisticModelFacts {
                claims: claim_facts,
            },
        ))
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
    let declared = operation.declaration().parameters();
    let first = parameters.len().saturating_sub(declared.len());
    body.descendants()
        .into_iter()
        .filter_map(|node| match node.kind() {
            NodeKind::Local(slot) if *slot >= first => {
                let (parameter, _) = declared.get(slot - first)?;
                Some(PreconditionRead {
                    declaring: operation.declaring().clone(),
                    operation: operation.declaration().name().to_owned(),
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

/// The location of the reward expression of the declaration at `declared`.
pub(crate) fn evaluation_location(declared: usize) -> Location {
    site_location(declared, Site::Reward)
}

/// The location of the declaration at `declared`.
pub fn declaration_location(declared: usize) -> Location {
    site_location(declared, Site::Declaration)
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
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`](filament_exact::Stop) of matching the model's
    /// time source under `exact`.
    pub(crate) fn time_source(
        &self,
        alias: &str,
        package: &str,
        exact: crate::check::exact_ops::Exact<'_>,
    ) -> Result<Option<&'a ModelTimeSource>, filament_exact::Stop> {
        let Some(model) = self
            .models
            .iter()
            .find(|model| model.alias() == Some(alias) && model.selection().identity == package)
        else {
            return Ok(None);
        };
        crate::check::temporal_clause::timed::time_source_of(self.time_sources, model, exact)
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
    /// else in every selected model; the stop that ended resolving it under
    /// `exact`.
    pub(crate) fn operation(
        &self,
        written: &NameForm,
        model: Option<&str>,
        seen: Seen<'_>,
        exact: Exact<'_>,
    ) -> Result<Result<(ProbabilisticOperation, &'a OperationDeclaration), Unresolved>, Stop> {
        let segments: Vec<&str> = written.name.split("::").collect();
        let (alias, object, operation) = match segments[..] {
            [alias, object, operation] => (Some(alias), object, operation),
            [object, operation] => (None, object, operation),
            _ => return Ok(Err(Unresolved::Missing)),
        };
        let Some(object) = identifier(object, exact)? else {
            return Ok(Err(Unresolved::Missing));
        };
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
            [] => return Ok(Err(Unresolved::Missing)),
            [found] => found,
            _ => return Ok(Err(Unresolved::Ambiguous)),
        };
        let Some(objects) = self.objects_of(alias, seen) else {
            return Ok(Err(Unresolved::Missing));
        };
        let Some(context) = self.object_types.get(key) else {
            return Ok(Err(Unresolved::Missing));
        };
        let (declaring, declaration) = match self.scope.operations().resolve(
            self.scope.types(),
            context.clone(),
            operation,
            exact.bounds(),
            exact.storage(),
        )? {
            OperationLookup::Declared {
                declaring,
                operation,
            } => (declaring, operation),
            OperationLookup::Missing => return Ok(Err(Unresolved::Missing)),
            OperationLookup::Ambiguous(_) => return Ok(Err(Unresolved::Ambiguous)),
        };
        let resolved = filament_checked::construct::clause_operation(
            declaring.clone(),
            crate::check::declaration_copy::operation(declaration, exact.bounds(), exact.storage())?,
        );
        let mut key = None;
        for candidate in self.models {
            if candidate.alias() == Some(alias.as_str())
                && self.scope.model_spellings().reads(seen.0, candidate)
            {
                if let Some(found) = candidate.operation_key(&resolved) {
                    key = Some(found);
                    break;
                }
            }
        }
        let Some(key) = key else {
            return Ok(Err(Unresolved::Missing));
        };
        Ok(Ok((
            construct::probabilistic_operation(
                alias.clone(),
                key.clone(),
                declaring.clone(),
                declaring_key_of(objects, self.object_types, &declaring),
                declaration.name().to_owned(),
            ),
            declaration,
        )))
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
        exact: Exact<'_>,
    ) -> Result<Option<(String, Option<DeclarationKey>)>, Stop> {
        if self.model_objects.contains_alias(written) {
            return Ok(Some((written.to_owned(), None)));
        }
        let Some(object) = identifier(written, exact)? else {
            return Ok(None);
        };
        let Some(key) = self
            .objects_of(super::super::source_model::ALIAS, self.seen_by(declaration))
            .and_then(|objects| objects.get(&object))
        else {
            return Ok(None);
        };
        if !self.visible(self.seen_by(declaration), key) {
            return Ok(None);
        }
        Ok(Some((
            super::super::source_model::ALIAS.to_owned(),
            Some(key.clone()),
        )))
    }

    /// Every operation of the model `alias`, each with its spelling
    /// `Type::op`, in object type then declaration order.
    fn model_operations(
        &self,
        alias: &str,
        only: Option<&DeclarationKey>,
        seen: Seen<'_>,
        exact: Exact<'_>,
    ) -> Result<Vec<(EffectiveId, &'a str, String)>, Stop> {
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let Some(objects) = self.objects_of(alias, seen) else {
            return Ok(Vec::new());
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
                return Ok(operations);
            };
            let types = self.scope.types();
            let mut reachable: Vec<(&Identifier, &EffectiveId)> = Vec::new();
            for (artifact, key) in objects {
                if let Some(declaring) = self.object_types.get(key) {
                    if types.conforms(of, declaring, bounds, storage)? {
                        reachable.push((artifact, declaring));
                    }
                }
            }
            for (artifact, declaring) in &reachable {
                for operation in self.scope.operations().declared_by((*declaring).clone()) {
                    let mut hidden = false;
                    for (_, other) in &reachable {
                        if other != declaring
                            && types.conforms(other, declaring, bounds, storage)?
                            && self
                                .scope
                                .operations()
                                .declared_by((*other).clone())
                                .iter()
                                .any(|redefined| redefined.name() == operation.name())
                        {
                            hidden = true;
                            break;
                        }
                    }
                    if !hidden {
                        operations.push((
                            (*declaring).clone(),
                            operation.name(),
                            format!("{}::{}", artifact.as_str(), operation.name()),
                        ));
                    }
                }
            }
            return Ok(operations);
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
        Ok(operations)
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
        exact: Exact<'_>,
    ) -> Result<Option<DeclarationKey>, Stop> {
        let (bounds, storage) = (exact.bounds(), exact.storage());
        let Some(objects) = self.objects_of(alias, seen) else {
            return Ok(None);
        };
        let types = self.scope.types();
        let declaring: Vec<EffectiveId> = self
            .model_operations(alias, only, seen, exact)?
            .into_iter()
            .map(|(declaring, _, _)| declaring)
            .collect();
        let identities: Vec<(&DeclarationKey, &EffectiveId)> = objects
            .values()
            .filter(|key| only.is_none_or(|only| only == *key))
            .filter_map(|key| Some((key, self.object_types.get(key)?)))
            .collect();
        let mut best: Option<(usize, &DeclarationKey)> = None;
        for (key, candidate) in &identities {
            let mut declares_all = true;
            for declaring in &declaring {
                if !types.conforms(candidate, declaring, bounds, storage)? {
                    declares_all = false;
                    break;
                }
            }
            if !declares_all {
                continue;
            }
            let mut lineage = 0_usize;
            for (_, ancestor) in &identities {
                if types.conforms(candidate, ancestor, bounds, storage)? {
                    lineage += 1;
                }
            }
            if best.is_none_or(|(least, held)| (lineage, *key) < (least, held)) {
                best = Some((lineage, key));
            }
        }
        Ok(best.map(|(_, key)| key.clone()))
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

/// `text` as an identifier, `None` when it is not one.
pub(super) fn identifier(text: &str, exact: Exact<'_>) -> Result<Option<Identifier>, Stop> {
    let (bounds, storage) = (exact.bounds(), exact.storage());
    if !filament_exact::is_identifier(text, bounds, storage)? {
        return Ok(None);
    }
    Identifier::construct(text.to_owned(), bounds, storage).map(Some)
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
    exact: Exact<'_>,
) -> Result<Rational, SemanticCheckRefusal> {
    let span = value.span;
    let rational = exact::value(value, ceiling, exact)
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
pub(super) fn literal(node: CheckedNode<'_>, exact: Exact<'_>) -> Result<Option<CheckedLiteral>, Stop> {
    Ok(match node.kind() {
        NodeKind::Literal(CheckedLiteral(value)) => Some(CheckedLiteral(
            value.checked_copy(exact.bounds(), exact.storage())?,
        )),
        NodeKind::Coerce(operand, interval) => match node.at(*operand).kind() {
            NodeKind::Literal(CheckedLiteral(Value::Integer(value)))
                if exact.contains(interval, value)? =>
            {
                Some(CheckedLiteral(Value::Integer(exact.copy(value)?)))
            }
            _ => None,
        },
        _ => None,
    })
}

/// A broken invariant of this check, never a refusal of the input.
/// The checks of one pass, and what they recorded.
pub(crate) struct Checked {
    pub(crate) model: ProbabilisticModelDraft,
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
    let exec = StageExec::checking(&input.limits, input.cancel.clone());
    let mut pass = Pass {
        input,
        model: ProbabilisticModelDraft::default(),
        distributions: Vec::new(),
        rewards: Vec::new(),
        workloads: Vec::new(),
        delays: Vec::new(),
        formed_units: UnitTable::default(),
        refusals: Vec::new(),
        exec: &exec,
    };
    if let Err((index, stop)) = pass.declarations(declarations, cx, nodes) {
        pass.stopped(&site_location(index, Site::Declaration), &stop);
    } else {
        pass.preconditions();
    }
    Checked {
        model: pass.model,
        formed_units: pass.formed_units,
        refusals: pass.refusals,
    }
}

pub(super) struct Pass<'i, 'a> {
    pub(super) input: &'i ProbabilisticInput<'a>,
    pub(super) model: ProbabilisticModelDraft,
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
    /// The bounds and storage this pass's exact values are built under.
    exec: &'i StageExec,
}

impl<'i> Pass<'i, '_> {
    /// Checks each declaration, then each claim: a claim names workloads
    /// and rewards declared anywhere in the unit. The first stop ends the
    /// pass, with the index of the declaration it stopped.
    fn declarations(
        &mut self,
        declarations: &[ProbabilisticDeclaration],
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<(), (usize, Stop)> {
        for (index, declaration) in declarations.iter().enumerate() {
            match declaration {
                ProbabilisticDeclaration::Random(form) => self.random(index, form, cx, nodes),
                ProbabilisticDeclaration::Reward(form) => self.reward(index, form, cx, nodes),
                ProbabilisticDeclaration::Delay(form) => self.delay(index, form),
                ProbabilisticDeclaration::Workload(form) => self.workload(index, form),
                ProbabilisticDeclaration::Claim(_) => Ok(()),
            }
            .map_err(|stop| (index, stop))?;
        }
        for (index, declaration) in declarations.iter().enumerate() {
            if let ProbabilisticDeclaration::Claim(form) = declaration {
                self.claim(index, form, cx, nodes)
                    .map_err(|stop| (index, stop))?;
            }
        }
        Ok(())
    }

    fn refuse(&mut self, cause: ProbabilisticCause) {
        self.refusals.push(refusal(cause));
    }

    /// This pass's exact arithmetic.
    pub(super) fn exact(&self) -> Exact<'i> {
        Exact::new(self.exec.bounds(), self.exec.storage())
    }

    /// Records the kernel's `stop` at `location`: the stop of this pass's
    /// check, never a probabilistic finding.
    pub(super) fn stopped(&mut self, location: &Location, stop: &Stop) {
        self.refusals.push(stop_refusal(location, stop));
    }

    #[implements("FR-480-AC-20")]
    fn random(
        &mut self,
        index: usize,
        form: &RandomForm,
        cx: &mut CheckContext<'_, Scope>,
        nodes: &mut u64,
    ) -> Result<(), Stop> {
        let exact = Exact::new(self.exec.bounds(), self.exec.storage());
        let (operation, declaration) = match self.input.operation(
            &form.operation,
            None,
            self.input.seen_by(index),
            exact,
        )? {
            Ok(resolved) => resolved,
            Err(fault) => {
                self.refuse(unresolved(fault, &form.operation));
                return Ok(());
            }
        };
        let parameter = form.parameter.name.as_str();
        let Some((position, (_, value_type))) = declaration
            .parameters()
            .iter()
            .enumerate()
            .find(|(_, (name, _))| name.as_str() == parameter)
        else {
            self.refuse(ProbabilisticCause::UnresolvedParameter {
                operation: form.operation.name.clone(),
                parameter: parameter.to_owned(),
                span: form.parameter.span,
            });
            return Ok(());
        };
        let names = || (form.operation.name.clone(), parameter.to_owned());
        if self
            .distributions
            .iter()
            .any(|(earlier, name)| earlier.key() == operation.key() && name.as_str() == parameter)
        {
            let (operation, parameter) = names();
            self.refuse(ProbabilisticCause::DuplicateDistribution {
                operation,
                parameter,
                span: form.span,
            });
            return Ok(());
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
                exact,
            );
            let value_span = pair.value.spans.at(&[]).unwrap_or(pair.span);
            let location = site_location(index, Site::Value(pair_index));
            let typed = self
                .input
                .typer(nodes, cx, self.input.seen_by(index))
                .check_as(&pair.value.expression, value_type, &location);
            let value = match typed {
                Ok(body) => literal(body.root(), exact)?,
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
            let mut repeated = false;
            for earlier in &seen {
                if earlier.equals(&value, exact.bounds(), exact.storage())? {
                    repeated = true;
                    break;
                }
            }
            if repeated {
                let (operation, parameter) = names();
                refusals.push(refusal(ProbabilisticCause::RepeatedSupportValue {
                    operation,
                    parameter,
                    span: value_span,
                }));
            }
            seen.push(CheckedLiteral(
                value.0.checked_copy(exact.bounds(), exact.storage())?,
            ));
            match weight {
                Ok(weight) => support.push((value, weight)),
                Err(refused) => refusals.push(refused),
            }
        }
        if !refusals.is_empty() || support.len() != form.support.len() {
            self.refusals.extend(refusals);
            return Ok(());
        }
        match self.probabilities(index, support) {
            Ok(support) => self
                .model
                .random_parameters
                .push(construct::checked_random_parameter(
                    index,
                    operation,
                    parameter.to_owned(),
                    position,
                    value_type.checked_copy(exact.bounds(), exact.storage())?,
                    support,
                )),
            Err(refused) => self.refusals.push(refused),
        }
        Ok(())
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
        let exact = self.exact();
        let location = site_location(index, Site::Declaration);
        let ceiling = self.input.limits.rational_bits();
        let parameter = site_location(index, Site::Parameter);
        let at_parameter = |stop: Stop| stop_refusal(&parameter, &stop);
        let mut total = exact
            .of_integer(&filament_exact::Integer::zero())
            .map_err(at_parameter)?;
        for (_, weight) in &support {
            total = exact.rational_add(&total, weight).map_err(at_parameter)?;
            let bits = total.max_part_bits();
            if bits > ceiling {
                return Err(super::limit_refusal(
                    super::Excess { bits, ceiling },
                    parameter.clone(),
                ));
            }
        }
        // `total` is a sum of positive weights, so it is not zero.
        if total.is_zero() {
            return Err(fault(location, "probabilistic-weight-sum-is-nonzero"));
        }
        support
            .into_iter()
            .map(|(value, weight)| {
                let probability = exact
                    .rational_div(&weight, &total)
                    .map_err(|stop| stop_refusal(&location, &stop))?;
                Ok(construct::support_value(value, weight, probability))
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
    ) -> Result<(), Stop> {
        let exact = Exact::new(self.exec.bounds(), self.exec.storage());
        let reads = super::reward(form);
        let (operation, declaration) = match self.input.operation(
            &form.operation,
            None,
            self.input.seen_by(index),
            exact,
        )? {
            Ok(resolved) => resolved,
            Err(fault) => {
                self.refusals.extend(reads.into_iter().map(refusal));
                self.refuse(unresolved(fault, &form.operation));
                return Ok(());
            }
        };
        let name = form.name.name.as_str();
        let declared = (operation.key().clone(), name.to_owned());
        if self.rewards.contains(&declared) {
            self.refusals.extend(reads.into_iter().map(refusal));
            self.refuse(ProbabilisticCause::DuplicateReward {
                reward: name.to_owned(),
                operation: form.operation.name.clone(),
                span: form.span,
            });
            return Ok(());
        }
        self.rewards.push(declared);
        if !reads.is_empty() {
            self.refusals.extend(reads.into_iter().map(refusal));
            return Ok(());
        }
        let mut parameters = Vec::with_capacity(declaration.parameters().len());
        for (name, value_type) in declaration.parameters() {
            parameters.push((
                name.clone(),
                value_type.checked_copy(exact.bounds(), exact.storage())?,
            ));
        }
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
                    self.refuse(ProbabilisticCause::RewardType {
                        reward: name.to_owned(),
                        operation: form.operation.name.clone(),
                        span: expression_span(&form.expression, form.span),
                    });
                    return Ok(());
                }
                self.model.rewards.push(RewardDraft {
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
        Ok(())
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
            Exact::new(self.exec.bounds(), self.exec.storage()),
        )
        .check(body.root())?;
        self.formed_units.append(typer.into_formed_units());
        Ok((body, slots, slot_names))
    }

    /// FR-253: a `delay` declaration, admitted on an operation of a `time
    /// dense` model only, with an exact distribution in the model's unit.
    fn delay(&mut self, index: usize, form: &DelayForm) -> Result<(), Stop> {
        let exact = Exact::new(self.exec.bounds(), self.exec.storage());
        let (operation, _) = match self.input.operation(
            &form.operation,
            None,
            self.input.seen_by(index),
            exact,
        )? {
            Ok(resolved) => resolved,
            Err(fault) => {
                self.refuse(unresolved(fault, &form.operation));
                return Ok(());
            }
        };
        let name = form.operation.name.as_str();
        let Some(source) = self
            .input
            .time_source(operation.model(), &operation.key().package, exact)?
            .filter(|source| matches!(source.source, TimeSourceKind::Dense))
        else {
            self.refuse(ProbabilisticCause::DelayOnUntimedModel {
                operation: name.to_owned(),
                span: form.span,
            });
            return Ok(());
        };
        let malformed = |fault: DelayFault, span: Span| {
            refusal(ProbabilisticCause::InvalidDelay {
                operation: name.to_owned(),
                fault,
                span,
            })
        };
        if self.delays.contains(operation.key()) {
            self.refusals
                .push(malformed(DelayFault::RepeatedDeclaration, form.span));
            return Ok(());
        }
        self.delays.push(operation.key().clone());
        match self.distribution(index, form, source, &malformed) {
            Ok(distribution) => {
                self.model
                    .delays
                    .push(construct::checked_delay(index, operation, distribution))
            }
            Err(refused) => self.refusals.push(refused),
        }
        Ok(())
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
        let arithmetic = self.exact();
        let stopped = |stop: Stop| stop_refusal(&location, &stop);
        let exact = |value: &fsl_forms::ExactValueForm| {
            exact::value(value, ceiling, arithmetic)
                .map_err(|fault| super::exact_refusal(fault, ceiling, value.span, location.clone()))
        };
        let units = self.input.time_units;
        let target = match units.target(&source.unit, arithmetic) {
            Ok(Some(target)) => target,
            Err(super::super::refusal::TimeUnitCause::Stopped(stop)) => return Err(stopped(stop)),
            Ok(None) | Err(_) => {
                return Err(fault(
                    location.clone(),
                    "delay-time-source-unit-is-a-time-unit",
                ));
            }
        };
        let quantity = |written: &QuantityForm| -> Result<Rational, SemanticCheckRefusal> {
            let magnitude = exact(&written.magnitude)?;
            units
                .convert(&magnitude, &written.unit.name, &target, arithmetic)
                .map_err(|cause| match cause {
                    super::super::refusal::TimeUnitCause::Stopped(stop) => stopped(stop),
                    cause => SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::Temporal(Edge::new(
                        super::super::TemporalCause::TimeQuantity {
                            cause: Box::new(cause),
                            span: written.unit.span,
                        },
                    ))),
                    },
                })
        };
        let positive = |value: &Rational| !value.is_zero() && !value.numerator().is_negative();
        match &form.distribution {
            DelayDistributionForm::Uniform { range: None } => Ok(DelayDistribution::Uniform),
            DelayDistributionForm::Uniform { range: Some(range) } => {
                let (a, b) = (quantity(&range.0)?, quantity(&range.1)?);
                if a.numerator().is_negative() || arithmetic.rational_less(&b, &a).map_err(stopped)? {
                    return Err(malformed(DelayFault::UniformRange, form.distribution_span));
                }
                Ok(DelayDistribution::UniformRange { lower: a, upper: b })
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

    fn workload(&mut self, index: usize, form: &WorkloadForm) -> Result<(), Stop> {
        let exact = Exact::new(self.exec.bounds(), self.exec.storage());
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
            self.refuse(ProbabilisticCause::DuplicateWorkload {
                workload: workload.to_owned(),
                span: form.name.span,
                related: [first, form.name.span],
            });
            return Ok(());
        }
        self.workloads.push((workload.to_owned(), form.name.span));
        let Some((alias, only)) = self.input.workload_target(model, index, exact)? else {
            self.refuse(ProbabilisticCause::UnresolvedModel {
                workload: workload.to_owned(),
                model: model.to_owned(),
                span: form.model.span,
            });
            return Ok(());
        };
        let model = alias.as_str();
        let weighable = match only.as_ref() {
            Some(only) => Some(self.input.model_operations(
                model,
                Some(only),
                self.input.seen_by(index),
                exact,
            )?),
            None => None,
        };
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
                exact,
            );
            let operation = match self.input.operation(
                &written.operation,
                Some(model),
                self.input.seen_by(index),
                exact,
            )? {
                Ok((operation, _))
                    if weighable.as_ref().is_none_or(|weighable| {
                        weighable.iter().any(|(declaring, name, _)| {
                            declaring == operation.declaring() && *name == operation.name()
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
            if weighted.contains(operation.key()) {
                refusals.extend(weight.err());
                refusals.push(refusal(ProbabilisticCause::DuplicateWeight {
                    workload: workload.to_owned(),
                    operation: written.operation.name.clone(),
                    span: written.span,
                }));
                continue;
            }
            weighted.push(operation.key().clone());
            match weight {
                Ok(weight) => weights.push((operation, weight)),
                Err(refused) => refusals.push(refused),
            }
        }
        for (declaring, name, spelled) in
            self.input
                .model_operations(model, only.as_ref(), self.input.seen_by(index), exact)?
        {
            let mut covered = false;
            for written in &form.weights {
                if let Ok((operation, _)) = self.input.operation(
                    &written.operation,
                    Some(model),
                    self.input.seen_by(index),
                    exact,
                )? {
                    if *operation.declaring() == declaring && operation.name() == name {
                        covered = true;
                        break;
                    }
                }
            }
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
            return Ok(());
        }
        let workload_model =
            self.input
                .workload_model(model, only.as_ref(), self.input.seen_by(index), exact)?;
        self.model.workloads.push(construct::workload(
            index,
            workload.to_owned(),
            model.to_owned(),
            self.input
                .package_identity(model, self.input.seen_by(index)),
            workload_model,
            weights,
        ));
        Ok(())
    }

    /// Every precondition read of a random parameter refuses at the read,
    /// whether or not the parameter's distribution was admitted.
    fn preconditions(&mut self) {
        for read in self.input.preconditions {
            let random = self.distributions.iter().any(|(operation, parameter)| {
                *operation.declaring() == read.declaring
                    && operation.name() == read.operation.as_str()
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

/// Builds a located probabilistic-check fault.
fn fault(location: Location, invariant: &'static str) -> SemanticCheckRefusal {
    semantic_stage(&location, invariant)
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
