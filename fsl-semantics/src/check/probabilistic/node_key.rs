// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-640: the structural key of each `probabilistic` node and the nodes
//! a probabilistic claim reads (FSL FR-498).
//!
//! A `probabilistic` node's path is `["probabilistic", form, operand...]`,
//! its operands the model type's node and the canonical spelling of what the
//! declaration holds, so a changed weight, support value or expression changes
//! its key. A claim's path holds the keys of the nodes it reads as operand
//! segments, so the claim's key changes with each of them. Lowering keys the
//! claim and S4 writes each node under the same keys, so both read this module.

use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{NodeKey, PathSegment, Rational, Value};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use filament_walk::drop_children;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use ix_trace_rs::implements;

use super::claim::{EventDraft, MeasureDraft, ProbFormDraft};
use super::{ClaimDraft, ProbabilisticModelDraft, RewardDraft};
use crate::check::node_path;
use crate::model::key::declaring_node_key;
use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::probabilistic::{
    CheckedDelay, CheckedProbabilisticClaim, CheckedProbabilisticModel, CheckedRandomParameter,
    ProbScheduler,
};
use crate::check::source_facts::ClaimFacts;
use filament_checked::model::task::Workload;

mod owned_operations;

/// The `probabilistic` node key of `form` with `operand`.
fn key(package: &str, form: &str, operand: Vec<PathSegment>) -> Option<NodeKey> {
    let path = node_path::probabilistic_path(form, operand).ok()?;
    node_path::node_key(package, path, 0).ok()
}

/// An exact weight in its FR-205 canonical spelling, `n` or `n/d`.
fn spelling(value: &Rational) -> String {
    if value.is_integer() {
        value.numerator().to_string()
    } else {
        format!("{}/{}", value.numerator(), value.denominator())
    }
}

/// The canonical spelling of a support value, as its node's identity carries
/// it: integers and rationals in FR-205 form, a quantity as its magnitude, a
/// text as its JSON string encoding, a Boolean as `true` or `false` and an enum
/// member as its case name. `None` for a value no node can carry yet.
fn support_spelling(value: &Value) -> Option<String> {
    match value {
        Value::Integer(value) => Some(value.to_string()),
        Value::Rational(value) => Some(spelling(value)),
        Value::Text(value) => serde_json::to_string(value.retained()).ok(),
        Value::Quantity(value) => Some(spelling(value.magnitude())),
        Value::Boolean(value) => Some(value.to_string()),
        Value::Enum(member) => Some(member.variant().case().to_owned()),
        _ => None,
    }
}

/// The key of the parameter's `random_parameter` node in `package`, or
/// `None` when its declaring type has no `model` node or a support value
/// is not one a node carries.
#[must_use]
pub fn random_parameter_node_key(this: &CheckedRandomParameter, package: &str) -> Option<NodeKey> {
    let operation = this.operation();
    let declaring = declaring_node_key(operation.declaring_key()?, package)?;
    let content = this
        .support()
        .iter()
        .map(|support| {
            Some(format!(
                "{}*{}",
                support_spelling(&support.value().0)?,
                spelling(&support.weight())
            ))
        })
        .collect::<Option<Vec<_>>>()?;
    key(
        package,
        "random_parameter",
        vec![
            PathSegment::Node(declaring),
            PathSegment::Text(operation.name().into()),
            PathSegment::Text(this.parameter().into()),
            PathSegment::Text(content.join(",")),
        ],
    )
}

/// The model node a workload refers to in `package`. A single object-type
/// lineage uses its `model` node; a selected package with unrelated
/// operation owners uses the package's `model_root`.
#[implements("FR-740-AC-9")]
#[must_use]
pub fn workload_model_node_key(this: &Workload, package: &str) -> Option<NodeKey> {
    if let Some(model) = this.model_key() {
        return declaring_node_key(model, package);
    }

    let mut selected_package = None;
    for (operation, _) in this.operations() {
        let owner = &operation.declaring_key()?.package;
        if selected_package.is_some_and(|selected| selected != owner) {
            return None;
        }
        selected_package = Some(owner);
    }
    let identity = selected_package?;
    super::super::model_root_key(&DomainPackageRef {
        identity: identity.clone(),
    })
    .ok()
}

/// The key of the workload's `workload` node in `package`, or `None` when
/// it has no model node or root to reference. Its weights are spelled in
/// ascending (declaring node, operation name) order, so the order they are
/// written in changes nothing.
#[implements("FR-740-AC-9")]
#[must_use]
pub fn workload_node_key(this: &Workload, package: &str) -> Option<NodeKey> {
    let model = workload_model_node_key(this, package)?;
    let mut weights = Vec::with_capacity(this.operations().len());
    for (operation, weight) in this.operations() {
        let declaring = declaring_node_key(operation.declaring_key()?, package)?;
        weights.push((declaring, operation.name(), weight));
    }
    weights.sort_by(|left, right| (&left.0, left.1).cmp(&(&right.0, right.1)));
    let content: Vec<String> = weights
        .iter()
        .map(|(_, operation, weight)| format!("{operation}*{}", spelling(weight)))
        .collect();
    key(
        package,
        "workload",
        vec![
            PathSegment::Node(model),
            PathSegment::Text(this.name().into()),
            PathSegment::Text(content.join(",")),
        ],
    )
}

/// The key of the delay's `delay_distribution` node in `package`, or
/// `None` when its declaring type has no `model` node.
#[must_use]
pub fn delay_node_key(this: &CheckedDelay, package: &str) -> Option<NodeKey> {
    let operation = this.operation();
    let declaring = declaring_node_key(operation.declaring_key()?, package)?;
    let (family, content) = match this.distribution() {
        DelayDistribution::Uniform => ("uniform", String::new()),
        DelayDistribution::UniformRange { lower: a, upper: b } => (
            "uniform_interval",
            format!("{},{}", spelling(a), spelling(b)),
        ),
        DelayDistribution::Exponential { rate } => ("exponential", spelling(rate)),
        DelayDistribution::Discrete(rows) => (
            "discrete",
            rows.iter()
                .map(|(delay, weight)| format!("{}*{}", spelling(delay), spelling(weight)))
                .collect::<Vec<_>>()
                .join(","),
        ),
    };
    key(
        package,
        "delay_distribution",
        vec![
            PathSegment::Node(declaring),
            PathSegment::Text(operation.name().into()),
            PathSegment::Text(family.into()),
            PathSegment::Text(content),
        ],
    )
}

impl RewardDraft {
    /// The key of the reward's `reward` node in `package` with the
    /// `expression` operand its lowering produced, for the lowering that has
    /// not recorded it on the reward yet.
    pub(crate) fn node_key_over(
        &self,
        package: &str,
        declaring: &NodeKey,
        expression: &PathSegment,
    ) -> Option<NodeKey> {
        let operation = self.operation();
        key(
            package,
            "reward",
            vec![
                PathSegment::Node(declaring.clone()),
                PathSegment::Text(operation.name().into()),
                PathSegment::Text(self.name().into()),
                expression.clone(),
            ],
        )
    }
}

/// One fairness constraint a claim `under every scheduler` states.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FairnessRead {
    /// The `model` node that declares the constrained operation.
    pub declaring: NodeKey,
    /// The constrained operation's name.
    pub operation: String,
    /// `weak` or `strong`.
    pub kind: &'static str,
    /// `whole` or `each`.
    pub granularity: &'static str,
}

/// The scheduler a claim reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SchedulerRead {
    /// `under W`: `W`'s node.
    Workload(NodeKey),
    /// `under every scheduler`: its fairness set, ascending, with no repeat.
    Every(Vec<FairnessRead>),
}

/// What a claim reads, which unresolved declarations a node cannot carry.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClaimReadFault {
    /// The workload the claim is stated under has no node of the subject's
    /// model.
    Workload(String),
    /// The reward the claim's form reads has no node of the subject's model.
    Reward(String),
    /// The subject's `model_root` or a fairness operation has no key.
    Subject,
}

/// The nodes a probabilistic claim reads (FSpec FR-640 "Probabilistic claim
/// node"), by their keys, each list ascending.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClaimReads {
    /// The subject's `model_root` node.
    pub subject: Option<NodeKey>,
    /// The scheduler, `None` when it could not be resolved.
    pub scheduler: Option<SchedulerRead>,
    /// Every `reward` node of the one reward the form reads.
    pub rewards: Vec<NodeKey>,
    /// Every `random_parameter` node of the subject's model.
    pub distributions: Vec<NodeKey>,
    /// Every `delay_distribution` node of the subject's model.
    pub delays: Vec<NodeKey>,
    /// The first thing the claim reads that no node carries.
    pub fault: Option<ClaimReadFault>,
}

impl ClaimReads {
    /// The operand segments of the claim's path after its name, in the body's
    /// member order: `"subject", {root}, "scheduler", S, "reward", {r}...,
    /// "distributions", {p}..., "delays", {d}...`.
    #[must_use]
    pub fn operands(&self) -> Vec<PathSegment> {
        let text = |value: &str| PathSegment::Text(value.to_owned());
        let mut path = vec![text("subject")];
        path.extend(self.subject.iter().cloned().map(PathSegment::Node));
        path.push(text("scheduler"));
        match &self.scheduler {
            Some(SchedulerRead::Workload(node)) => path.push(PathSegment::Node(node.clone())),
            Some(SchedulerRead::Every(fairness)) => {
                path.push(text("every"));
                for member in fairness {
                    path.push(text(member.kind));
                    path.push(text(member.granularity));
                    path.push(PathSegment::Node(member.declaring.clone()));
                    path.push(text(&member.operation));
                }
            }
            None => {}
        }
        path.push(text("reward"));
        path.extend(self.rewards.iter().cloned().map(PathSegment::Node));
        path.push(text("distributions"));
        path.extend(self.distributions.iter().cloned().map(PathSegment::Node));
        path.push(text("delays"));
        path.extend(self.delays.iter().cloned().map(PathSegment::Node));
        path
    }
}

impl ClaimDraft {
    /// The name of the one reward the claim's form reads (FSpec FR-640):
    /// `accumulate R`, a fraction or long-run fraction `weighted by R` and
    /// `expected accumulate R`; `None` for every other form.
    #[must_use]
    pub(crate) fn reward_read(&self) -> Option<&str> {
        fn measure(measure: &MeasureDraft) -> Option<&str> {
            match measure {
                MeasureDraft::Accumulate { reward, .. } => Some(reward.as_str()),
                MeasureDraft::Fraction(fraction) => fraction
                    .weight
                    .as_ref()
                    .and_then(crate::check::weighting_reward_name),
                MeasureDraft::Steps { .. } | MeasureDraft::Elapsed { .. } => None,
            }
        }
        match &self.form {
            ProbFormDraft::Probability {
                event: EventDraft::Compare { measure: read, .. },
                ..
            }
            | ProbFormDraft::Quantile { measure: read, .. } => measure(read),
            ProbFormDraft::MeanOfFraction { fraction, .. } => fraction
                .weight
                .as_ref()
                .and_then(crate::check::weighting_reward_name),
            ProbFormDraft::LongRunFraction { weight, .. } => weight
                .as_ref()
                .and_then(crate::check::weighting_reward_name),
            ProbFormDraft::ExpectedReward { reward, .. } => Some(reward.as_str()),
            ProbFormDraft::Probability {
                event: EventDraft::Formula { .. },
                ..
            }
            | ProbFormDraft::Reach { .. }
            | ProbFormDraft::MeanTime { .. } => None,
        }
    }

    /// The nodes the claim reads, keyed in `package`. `rewards` holds the key
    /// of each reward of `model`, in `model`'s order, `None` for one with no
    /// node.
    #[must_use]
    pub(crate) fn reads(
        &self,
        package: &str,
        model: &ProbabilisticModelDraft,
        rewards: &[Option<NodeKey>],
    ) -> ClaimReads {
        let identity = self.subject.package.identity.as_str();
        let belongs = |declaring: Option<&filament_checked::key::DeclarationKey>| {
            declaring.is_some_and(|declaring| declaring.package == identity)
        };
        let mut fault = None;
        let subject = super::super::model_root_key(&self.subject.package).ok();
        if subject.is_none() {
            fault = Some(ClaimReadFault::Subject);
        }
        let scheduler = match &self.scheduler {
            ProbScheduler::Workload(name) => {
                let node = model
                    .workload(name)
                    .filter(|workload| belongs(workload.model_key()))
                    .and_then(|workload| workload_node_key(workload, package));
                if node.is_none() {
                    fault.get_or_insert(ClaimReadFault::Workload(name.clone()));
                }
                node.map(SchedulerRead::Workload)
            }
            ProbScheduler::Every => {
                let mut set = Vec::with_capacity(self.fairness.len());
                for (constraint, declaring) in self.fairness.iter().zip(&self.fairness_declaring) {
                    let Some(declaring) = declaring
                        .as_ref()
                        .and_then(|declaring| declaring_node_key(declaring, package))
                    else {
                        fault.get_or_insert(ClaimReadFault::Subject);
                        continue;
                    };
                    set.push(FairnessRead {
                        declaring,
                        operation: constraint.operation().name().to_owned(),
                        kind: match constraint.kind() {
                            FairnessKind::Weak => "weak",
                            FairnessKind::Strong => "strong",
                        },
                        granularity: match constraint.granularity() {
                            FairnessGranularity::Whole => "whole",
                            FairnessGranularity::Each => "each",
                        },
                    });
                }
                set.sort();
                set.dedup();
                Some(SchedulerRead::Every(set))
            }
        };
        let mut read_rewards = Vec::new();
        if let Some(name) = self.reward_read() {
            for (reward, node) in model.rewards().iter().zip(rewards) {
                if reward.name() == name && belongs(reward.operation().declaring_key()) {
                    read_rewards.extend(node.clone());
                }
            }
            if read_rewards.is_empty() {
                fault.get_or_insert(ClaimReadFault::Reward(name.to_owned()));
            }
            read_rewards.sort();
        }
        let mut distributions: Vec<NodeKey> = model
            .random_parameters()
            .iter()
            .filter(|random| belongs(random.operation().declaring_key()))
            .filter_map(|random| random_parameter_node_key(random, package))
            .collect();
        distributions.sort();
        let mut delays: Vec<NodeKey> = model
            .delays()
            .iter()
            .filter(|delay| belongs(delay.operation().declaring_key()))
            .filter_map(|delay| delay_node_key(delay, package))
            .collect();
        delays.sort();
        ClaimReads {
            subject,
            scheduler,
            rewards: read_rewards,
            distributions,
            delays,
            fault,
        }
    }
}

/// The name of the one reward the checked claim's form reads (FSpec FR-640);
/// the provider-record form of the draft's `reward_read`.
#[must_use]
pub fn claim_reward_read(claim: &CheckedProbabilisticClaim) -> Option<&str> {
    use filament_checked::model::probabilistic::{BoundedMeasure, Event, ProbForm};
    fn measure(measure: &BoundedMeasure) -> Option<&str> {
        match measure {
            BoundedMeasure::Accumulate { reward, .. } => Some(reward.as_str()),
            BoundedMeasure::Fraction(fraction) => fraction
                .weight()
                .and_then(crate::check::weighting_reward_name),
            BoundedMeasure::Steps { .. } | BoundedMeasure::Elapsed { .. } => None,
        }
    }
    match claim.form() {
        ProbForm::Probability {
            event: Event::Compare { measure: read, .. },
            ..
        }
        | ProbForm::Quantile { measure: read, .. } => measure(read),
        ProbForm::MeanOfFraction { fraction, .. } => fraction
            .weight()
            .and_then(crate::check::weighting_reward_name),
        ProbForm::LongRunFraction { weight, .. } => weight
            .as_ref()
            .and_then(crate::check::weighting_reward_name),
        ProbForm::ExpectedReward { reward, .. } => Some(reward.as_str()),
        ProbForm::Probability {
            event: Event::Formula { .. },
            ..
        }
        | ProbForm::Reach { .. }
        | ProbForm::MeanTime { .. } => None,
    }
}

/// The nodes a checked claim reads, keyed in `package`: the provider-record
/// form of the draft's `reads`. `rewards` holds the key of each reward of
/// `model`, in `model`'s order, `None` for one with no node; `facts` supplies
/// the declaration key of each fairness operation.
#[must_use]
pub fn claim_reads(
    claim: &CheckedProbabilisticClaim,
    facts: &ClaimFacts,
    package: &str,
    model: &CheckedProbabilisticModel,
    rewards: &[Option<NodeKey>],
) -> ClaimReads {
    let identity = claim.subject().package.identity.as_str();
    let belongs = |declaring: Option<&filament_checked::key::DeclarationKey>| {
        declaring.is_some_and(|declaring| declaring.package == identity)
    };
    let mut fault = None;
    let subject = super::super::model_root_key(&claim.subject().package).ok();
    if subject.is_none() {
        fault = Some(ClaimReadFault::Subject);
    }
    let scheduler = match claim.scheduler() {
        ProbScheduler::Workload(name) => {
            let node = model
                .workload(name)
                .filter(|workload| belongs(workload.model_key()))
                .and_then(|workload| workload_node_key(workload, package));
            if node.is_none() {
                fault.get_or_insert(ClaimReadFault::Workload(name.clone()));
            }
            node.map(SchedulerRead::Workload)
        }
        ProbScheduler::Every => {
            let mut set = Vec::with_capacity(claim.fairness().len());
            for (constraint, declaring) in claim.fairness().iter().zip(facts.fairness_declaring()) {
                let Some(declaring) = declaring
                    .as_ref()
                    .and_then(|declaring| declaring_node_key(declaring, package))
                else {
                    fault.get_or_insert(ClaimReadFault::Subject);
                    continue;
                };
                set.push(FairnessRead {
                    declaring,
                    operation: constraint.operation().name().to_owned(),
                    kind: match constraint.kind() {
                        FairnessKind::Weak => "weak",
                        FairnessKind::Strong => "strong",
                    },
                    granularity: match constraint.granularity() {
                        FairnessGranularity::Whole => "whole",
                        FairnessGranularity::Each => "each",
                    },
                });
            }
            set.sort();
            set.dedup();
            Some(SchedulerRead::Every(set))
        }
    };
    let mut read_rewards = Vec::new();
    if let Some(name) = claim_reward_read(claim) {
        for (reward, node) in model.rewards().iter().zip(rewards) {
            if reward.name() == name && belongs(reward.operation().declaring_key()) {
                read_rewards.extend(node.clone());
            }
        }
        if read_rewards.is_empty() {
            fault.get_or_insert(ClaimReadFault::Reward(name.to_owned()));
        }
        read_rewards.sort();
    }
    let mut distributions: Vec<NodeKey> = model
        .random_parameters()
        .iter()
        .filter(|random| belongs(random.operation().declaring_key()))
        .filter_map(|random| random_parameter_node_key(random, package))
        .collect();
    distributions.sort();
    let mut delays: Vec<NodeKey> = model
        .delays()
        .iter()
        .filter(|delay| belongs(delay.operation().declaring_key()))
        .filter_map(|delay| delay_node_key(delay, package))
        .collect();
    delays.sort();
    ClaimReads {
        subject,
        scheduler,
        rewards: read_rewards,
        distributions,
        delays,
        fault,
    }
}

/// What a claim states in its `form`, `over`, `activation` and `confidence`
/// bindings (FSpec FR-640 "Probabilistic claim node"), as lowering holds it:
/// the nodes it references are keyed, each exact value is its canonical text.
/// The claim's path spells it ([`Statement::spell`]) and S4 writes the same
/// tree as the body's terms, so the path and the body cannot disagree.
#[derive(Eq)]
pub enum Statement {
    /// A text literal.
    Text(String),
    /// A reference to a node.
    Ref(NodeKey),
    /// A reference to the root `temporal`/`formula` node of an event formula,
    /// with the key of every formula node by its `FormulaNodeId` index, so a
    /// cause can name a nested node (FR-498 member path). It spells and
    /// writes as a reference to `root`.
    Formula {
        /// The node the claim's `formula` binding references.
        root: NodeKey,
        /// The key of each formula node, by node index.
        nodes: Vec<NodeKey>,
    },
    /// An exact value: its `value_kind`, the node it is typed at (the unit
    /// node of a quantity) and its canonical text.
    Exact {
        /// The literal's `value_kind`.
        kind: &'static str,
        /// The type node of the literal.
        ty: NodeKey,
        /// The canonical value text.
        text: String,
    },
    /// An aggregate of named bindings; the empty aggregate states nothing.
    Aggregate(Vec<(&'static str, Statement)>),
}

impl Statement {
    /// The exact rational `value`.
    #[must_use]
    pub fn rational(ty: NodeKey, value: &Rational) -> Self {
        Self::Exact {
            kind: "rational",
            ty,
            text: spelling(value),
        }
    }

    /// The exact integer `value`.
    #[must_use]
    pub fn integer(ty: NodeKey, value: u64) -> Self {
        Self::Exact {
            kind: "integer",
            ty,
            text: value.to_string(),
        }
    }

    /// The exact quantity `value` of the unit node `unit`.
    #[must_use]
    pub fn quantity(unit: NodeKey, value: &Rational) -> Self {
        Self::Exact {
            kind: "quantity",
            ty: unit,
            text: spelling(value),
        }
    }

    /// The path segments that spell this statement: an aggregate as each
    /// binding name then its value, a text as itself, a reference as an
    /// operand, an exact value as its kind, the unit operand of a quantity
    /// and its canonical text. A literal's type is no segment of an integer
    /// or a rational, since its position fixes it.
    #[ix_trace_rs::string_edge]
    pub fn spell(&self, path: &mut Vec<PathSegment>) {
        let Ok(()) = fold(
            &mut Spell {
                path,
                marker: std::marker::PhantomData,
            },
            Spelled::Statement(self),
        );
    }
}

/// A node of the walk that spells a [`Statement`]: a statement, or the name
/// of an aggregate binding, which spells before the binding's value.
#[derive(Clone, Copy)]
enum Spelled<'a> {
    Statement(&'a Statement),
    Name(&'static str),
}

/// [`Statement::spell`]'s walk, on the heap stack of [`fold`] so an aggregate
/// nested any deep costs no native stack.
struct Spell<'p, 'a> {
    path: &'p mut Vec<PathSegment>,
    marker: std::marker::PhantomData<&'a ()>,
}

impl<'a> Fold for Spell<'_, 'a> {
    type Node = Spelled<'a>;
    type Frame = ();
    type Out = ();
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: Spelled<'a>,
        kids: &mut Kids<'_, '_, Spelled<'a>>,
    ) -> Result<Entered<(), ()>, Self::Err> {
        let path = &mut *self.path;
        match node {
            Spelled::Name(name) => path.push(PathSegment::Text(name.into())),
            Spelled::Statement(Statement::Text(text)) => {
                path.push(PathSegment::Text(text.clone()));
            }
            Spelled::Statement(Statement::Ref(key) | Statement::Formula { root: key, .. }) => {
                path.push(PathSegment::Node(key.clone()))
            }
            Spelled::Statement(Statement::Exact { kind, ty, text }) => {
                path.push(PathSegment::Text((*kind).into()));
                if *kind == "quantity" {
                    path.push(PathSegment::Node(ty.clone()));
                }
                path.push(PathSegment::Text(text.clone()));
            }
            Spelled::Statement(Statement::Aggregate(members)) => {
                for (name, value) in members {
                    kids.push(Spelled::Name(name));
                    kids.push(Spelled::Statement(value));
                }
                return Ok(Entered::Open(()));
            }
        }
        Ok(Entered::Done(()))
    }

    fn exit(&mut self, (): (), _: &mut [()]) -> Result<(), Self::Err> {
        Ok(())
    }
}

impl Drop for Statement {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        // An aggregate nests as deep as its source: drop the members from an
        // explicit stack, not one native frame per level.
        drop_children(self, |statement, pending| {
            if let Self::Aggregate(members) = statement {
                pending.extend(members.drain(..).map(|(_, member)| member));
            }
        });
    }
}

impl Clone for Statement {
    /// Cloned from a heap stack, so an aggregate nested any deep costs no
    /// native stack.
    fn clone(&self) -> Self {
        let Ok(copy) = fold(&mut Duplicate(std::marker::PhantomData), self);
        copy
    }
}

/// [`Statement::clone`]'s walk: a leaf copies, an aggregate rebuilds from its
/// copied members under the same names.
struct Duplicate<'a>(std::marker::PhantomData<&'a ()>);

impl<'a> Fold for Duplicate<'a> {
    type Node = &'a Statement;
    type Frame = Vec<&'static str>;
    type Out = Statement;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'a Statement,
        kids: &mut Kids<'_, '_, &'a Statement>,
    ) -> Result<Entered<Vec<&'static str>, Statement>, Self::Err> {
        Ok(match node {
            Statement::Text(text) => Entered::Done(Statement::Text(text.clone())),
            Statement::Ref(key) => Entered::Done(Statement::Ref(key.clone())),
            Statement::Formula { root, nodes } => Entered::Done(Statement::Formula {
                root: root.clone(),
                nodes: nodes.clone(),
            }),
            Statement::Exact { kind, ty, text } => Entered::Done(Statement::Exact {
                kind,
                ty: ty.clone(),
                text: text.clone(),
            }),
            Statement::Aggregate(members) => {
                kids.extend(members.iter().map(|(_, member)| member));
                Entered::Open(members.iter().map(|(name, _)| *name).collect())
            }
        })
    }

    fn exit(
        &mut self,
        names: Vec<&'static str>,
        kids: &mut [Statement],
    ) -> Result<Statement, Self::Err> {
        Ok(Statement::Aggregate(
            names
                .into_iter()
                .zip(
                    kids.iter_mut()
                        .map(|kid| std::mem::replace(kid, Statement::Aggregate(Vec::new()))),
                )
                .collect(),
        ))
    }
}

#[cfg(test)]
mod key_tests {
    use filament_exact::{NodeKey, PathSegment};

    use super::key;

    /// A `probabilistic` node is `["probabilistic", form, operand...]` at
    /// ordinal 0: the one constructor every producer in this module calls,
    /// compared with a hand-written key for each form it keys.
    #[test]
    fn a_probabilistic_key_is_the_tag_form_and_operands() {
        let operand = NodeKey::new("p", vec![PathSegment::Text("T".to_owned())], 0).unwrap();
        for form in [
            "random_parameter",
            "workload",
            "delay_distribution",
            "reward",
            "weight",
        ] {
            let expected = NodeKey::new(
                "p",
                vec![
                    PathSegment::Text("probabilistic".to_owned()),
                    PathSegment::Text(form.to_owned()),
                    PathSegment::Node(operand.clone()),
                    PathSegment::Text("x".to_owned()),
                ],
                0,
            )
            .unwrap();
            assert_eq!(
                key(
                    "p",
                    form,
                    vec![
                        PathSegment::Node(operand.clone()),
                        PathSegment::Text("x".to_owned())
                    ]
                ),
                Some(expected),
                "{form}"
            );
        }
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use filament_exact::{NodeKey, PathSegment};
    use ix_trace_rs::trace;

    use super::Statement;
    use crate::small_stack::on_small_stack;

    fn key(index: usize) -> NodeKey {
        NodeKey::new(
            "fixture".to_owned(),
            vec![PathSegment::Text(format!("n{index}"))],
            0,
        )
        .expect("a fixture key is a valid structural identity")
    }

    /// The old recursive body of [`Statement::spell`].
    fn spell_recursive(statement: &Statement, path: &mut Vec<PathSegment>) {
        match statement {
            Statement::Text(text) => path.push(PathSegment::Text(text.clone())),
            Statement::Ref(key) | Statement::Formula { root: key, .. } => {
                path.push(PathSegment::Node(key.clone()));
            }
            Statement::Exact { kind, ty, text } => {
                path.push(PathSegment::Text((*kind).into()));
                if *kind == "quantity" {
                    path.push(PathSegment::Node(ty.clone()));
                }
                path.push(PathSegment::Text(text.clone()));
            }
            Statement::Aggregate(members) => {
                for (name, value) in members {
                    path.push(PathSegment::Text((*name).into()));
                    spell_recursive(value, path);
                }
            }
        }
    }

    /// Every statement of nesting up to `depth`.
    fn shapes(depth: usize) -> Vec<Statement> {
        let mut all = vec![
            Statement::Text("t".to_owned()),
            Statement::Ref(key(1)),
            Statement::Formula {
                root: key(2),
                nodes: vec![key(3), key(4)],
            },
            Statement::Exact {
                kind: "integer",
                ty: key(5),
                text: "7".to_owned(),
            },
            Statement::Exact {
                kind: "quantity",
                ty: key(6),
                text: "1/2".to_owned(),
            },
            Statement::Aggregate(Vec::new()),
        ];
        if depth > 0 {
            let inner = shapes(depth - 1);
            for first in &inner {
                all.push(Statement::Aggregate(vec![("a", first.clone())]));
                for second in inner.iter().take(4) {
                    all.push(Statement::Aggregate(vec![
                        ("a", first.clone()),
                        ("b", second.clone()),
                    ]));
                }
            }
        }
        all
    }

    fn nested(depth: usize) -> Statement {
        (0..depth).fold(Statement::Text("x".to_owned()), |inner, level| {
            Statement::Aggregate(vec![("n", inner), ("m", Statement::Ref(key(level % 7)))])
        })
    }

    /// FR-356-AC-11: `spell` writes the segments the recursive body wrote.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_statement_spell_matches_recursive() {
        let corpus = shapes(2);
        assert!(corpus.len() > 50, "{}", corpus.len());
        for statement in &corpus {
            let (mut walked, mut recursed) = (vec![PathSegment::Text("p".to_owned())], Vec::new());
            recursed.extend(walked.iter().cloned());
            statement.spell(&mut walked);
            spell_recursive(statement, &mut recursed);
            assert_eq!(walked, recursed);
        }
    }

    /// FR-356-AC-11: `spell` of an aggregate nested 100,000 levels runs on a
    /// 512 KiB stack and writes every segment.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_statement_spell_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let statement = nested(DEPTH);
            let mut path = Vec::new();
            statement.spell(&mut path);
            // Per level: two names and one reference; the innermost text.
            assert_eq!(path.len(), DEPTH * 3 + 1);
        });
    }

    /// FR-356-AC-11: the iterative clone equals the value it copies.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_statement_clone_matches_the_original() {
        for statement in shapes(2) {
            let copy = statement.clone();
            assert_eq!(copy, statement);
        }
    }

    /// FR-356-AC-11: a statement nested 100,000 aggregates deep clones on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_statement_clone_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let statement = nested(DEPTH);
            let copy = statement.clone();
            let mut spelled = Vec::new();
            copy.spell(&mut spelled);
            assert_eq!(spelled.len(), DEPTH * 3 + 1);
            // `Eq` and `Debug` of a deep statement are the derived
            // recursion: no public route compares or prints one (the claim
            // path spells it), so they stay derived (decision D3).
        });
    }

    /// FR-356-AC-8: a statement nested 1,000,000 aggregates deep drops on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-8", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_drop_statement() {
        on_small_stack(|| drop(nested(1_000_000)));
    }
}

/// The name of the one reward a published claim's form reads (FSpec FR-640);
/// see [`ClaimDraft::reward_read`].
#[must_use]
pub fn claim_reward_read(
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
) -> Option<&str> {
    use filament_checked::model::probabilistic::{BoundedMeasure, Event, ProbForm};
    fn measure(measure: &BoundedMeasure) -> Option<&str> {
        match measure {
            BoundedMeasure::Accumulate { reward, .. } => Some(reward.as_str()),
            BoundedMeasure::Fraction(fraction) => fraction
                .weight()
                .and_then(crate::check::weighting_reward_name),
            BoundedMeasure::Steps { .. } | BoundedMeasure::Elapsed { .. } => None,
        }
    }
    match claim.form() {
        ProbForm::Probability {
            event: Event::Compare { measure: read, .. },
            ..
        }
        | ProbForm::Quantile { measure: read, .. } => measure(read),
        ProbForm::MeanOfFraction { fraction, .. } => fraction
            .weight()
            .and_then(crate::check::weighting_reward_name),
        ProbForm::LongRunFraction { weight, .. } => weight
            .as_ref()
            .and_then(crate::check::weighting_reward_name),
        ProbForm::ExpectedReward { reward, .. } => Some(reward.as_str()),
        ProbForm::Probability {
            event: Event::Formula { .. },
            ..
        }
        | ProbForm::Reach { .. }
        | ProbForm::MeanTime { .. } => None,
    }
}

/// The nodes a published claim reads, keyed in `package`; the provider-record
/// counterpart of `ClaimDraft::reads`. `rewards` holds the key of each reward
/// of `model`, in `model`'s order, `None` for one with no node.
#[must_use]
pub fn claim_reads(
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
    facts: &crate::check::source_facts::ClaimFacts,
    package: &str,
    model: &filament_checked::model::probabilistic::CheckedProbabilisticModel,
    rewards: &[Option<NodeKey>],
) -> ClaimReads {
    let identity = claim.subject().package.identity.as_str();
    let belongs = |declaring: Option<&filament_checked::key::DeclarationKey>| {
        declaring.is_some_and(|declaring| declaring.package == identity)
    };
    let mut fault = None;
    let subject = super::super::model_root_key(&claim.subject().package).ok();
    if subject.is_none() {
        fault = Some(ClaimReadFault::Subject);
    }
    let scheduler = match claim.scheduler() {
        ProbScheduler::Workload(name) => {
            let node = model
                .workload(name)
                .filter(|workload| belongs(workload.model_key()))
                .and_then(|workload| workload_node_key(workload, package));
            if node.is_none() {
                fault.get_or_insert(ClaimReadFault::Workload(name.clone()));
            }
            node.map(SchedulerRead::Workload)
        }
        ProbScheduler::Every => {
            let mut set = Vec::with_capacity(claim.fairness().len());
            for (constraint, declaring) in claim.fairness().iter().zip(facts.fairness_declaring()) {
                let Some(declaring) = declaring
                    .as_ref()
                    .and_then(|declaring| declaring_node_key(declaring, package))
                else {
                    fault.get_or_insert(ClaimReadFault::Subject);
                    continue;
                };
                set.push(FairnessRead {
                    declaring,
                    operation: constraint.operation().name().to_owned(),
                    kind: match constraint.kind() {
                        FairnessKind::Weak => "weak",
                        FairnessKind::Strong => "strong",
                    },
                    granularity: match constraint.granularity() {
                        FairnessGranularity::Whole => "whole",
                        FairnessGranularity::Each => "each",
                    },
                });
            }
            set.sort();
            set.dedup();
            Some(SchedulerRead::Every(set))
        }
    };
    let mut read_rewards = Vec::new();
    if let Some(name) = claim_reward_read(claim) {
        for (reward, node) in model.rewards().iter().zip(rewards) {
            if reward.name() == name && belongs(reward.operation().declaring_key()) {
                read_rewards.extend(node.clone());
            }
        }
        if read_rewards.is_empty() {
            fault.get_or_insert(ClaimReadFault::Reward(name.to_owned()));
        }
        read_rewards.sort();
    }
    let mut distributions: Vec<NodeKey> = model
        .random_parameters()
        .iter()
        .filter(|random| belongs(random.operation().declaring_key()))
        .filter_map(|random| random_parameter_node_key(random, package))
        .collect();
    distributions.sort();
    let mut delays: Vec<NodeKey> = model
        .delays()
        .iter()
        .filter(|delay| belongs(delay.operation().declaring_key()))
        .filter_map(|delay| delay_node_key(delay, package))
        .collect();
    delays.sort();
    ClaimReads {
        subject,
        scheduler,
        rewards: read_rewards,
        distributions,
        delays,
        fault,
    }
}

/// The key of the reward's `reward` node in `package` once its function is
/// lowered, or `None` before that or when its declaring type has no `model`
/// node.
#[must_use]
pub fn reward_node_key(
    reward: &filament_checked::model::probabilistic::CheckedReward,
    package: &str,
) -> Option<NodeKey> {
    let operation = reward.operation();
    key(
        package,
        "reward",
        vec![
            PathSegment::Node(reward.declaring_node()?.clone()),
            PathSegment::Text(operation.name().into()),
            PathSegment::Text(reward.name().into()),
            reward.expression_operand()?.clone(),
        ],
    )
}
