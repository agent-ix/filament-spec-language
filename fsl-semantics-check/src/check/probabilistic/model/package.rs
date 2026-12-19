// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-740: the checked random parameters, workloads and delays read back from a
//! package's `probabilistic` nodes.
//!
//! A package carries a declaration's identity, its values and its weights;
//! the admitted model views (the domain packages a package selects) carry the
//! rest. [`StateModel::probabilistic_model`] joins the two: the view gives the
//! declaring type's [`EffectiveId`], the operation's declaration key, the
//! parameter's position and type, and with the type the enum ranks, the unit
//! and the text profile of each value, so the records equal the ones S3
//! checked.
//!
//! The package holds no `model` alias, so the alias of a read record is the
//! identity of the domain package that declares the operation, and a
//! record's source order is its order in the package.

use filament_exact::{
    admit_text, Bounds, Cancel, EffectiveId, Integer, NodeKey, Quantity, Rational, StorageBudget,
    StorageClass, ValueLimits,
    TextPayload, Value, ValueType,
};

use filament_checked::node::CheckedLiteral;
use ix_trace_rs::implements;

use super::ProbabilisticModelDraft;
use crate::check::DelayFault;
use crate::model::state::StateModel;
use filament_checked::construct;
use filament_checked::model::operation::{OperationLookup, OperationTable};
use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::probabilistic::{
    CheckedProbabilisticModel, CheckedRandomParameter,
};
use filament_checked::model::task::{ProbabilisticOperation, Workload};

/// A support value as a package spells it, before its parameter's type
/// reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackageLiteral {
    /// A `boolean` literal.
    Boolean(bool),
    /// An `integer` literal.
    Integer(Integer),
    /// A `rational` literal.
    Rational(Rational),
    /// A `quantity` literal: the magnitude in the unit its parameter's type
    /// names.
    Quantity(Rational),
    /// A `text` literal.
    Text(String),
    /// An `enum` literal: the case of the parameter's enumeration.
    Enum(String),
}

/// One support value of a package's random parameter with its weight.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageSupport {
    /// The value.
    pub value: PackageLiteral,
    /// The weight, positive.
    pub weight: Rational,
}

/// A `random_parameter` node of a package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageRandomParameter {
    /// The `model` object type node that declares the operation.
    pub declaring: NodeKey,
    /// The operation's name.
    pub operation: String,
    /// The parameter's name.
    pub parameter: String,
    /// The support in declared order.
    pub support: Vec<PackageSupport>,
}

/// One operation's weight in a package's workload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageWeight {
    /// The `model` object type node that declares the operation.
    pub declaring: NodeKey,
    /// The operation's name.
    pub operation: String,
    /// The weight, not negative.
    pub weight: Rational,
}

/// A `workload` node of a package. `model` may name an object type or, for
/// operations with unrelated roots, the selected package's `model_root`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageWorkload {
    /// The workload's name.
    pub name: String,
    /// The `model` object type node or selected package `model_root` the
    /// workload is on.
    pub model: NodeKey,
    /// The weights in ascending order of declaring node and operation.
    pub weights: Vec<PackageWeight>,
}

/// The distribution of a package's `delay_distribution` node, with its times
/// as magnitudes in the unit of the model's time source.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackageDelayFamily {
    /// `uniform`.
    Uniform,
    /// `uniform_interval`.
    UniformInterval {
        /// The lower end.
        lower: Rational,
        /// The upper end.
        upper: Rational,
    },
    /// `exponential`.
    Exponential {
        /// The rate.
        rate: Rational,
    },
    /// `discrete`: each delay with its weight, in declared order.
    Discrete(Vec<(Rational, Rational)>),
}

/// A `delay_distribution` node of a package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageDelay {
    /// The `model` object type node that declares the operation.
    pub declaring: NodeKey,
    /// The operation's name.
    pub operation: String,
    /// The distribution.
    pub family: PackageDelayFamily,
}

/// A `reward` node of a package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageReward {
    /// The `model` object type node that declares the operation.
    pub declaring: NodeKey,
    /// The operation's name.
    pub operation: String,
    /// The reward's name.
    pub name: String,
    /// The integer or quantity type node of the reward.
    pub value_type: NodeKey,
    /// The clause function node the reward's expression lowered to.
    pub function: NodeKey,
}

/// The random parameters, workloads, delays and rewards of a package, as its
/// nodes spell them, in the package's node order.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PackageProbabilistic {
    /// Every `random_parameter` node.
    pub random_parameters: Vec<PackageRandomParameter>,
    /// Every `workload` node.
    pub workloads: Vec<PackageWorkload>,
    /// Every `delay_distribution` node.
    pub delays: Vec<PackageDelay>,
    /// Every `reward` node.
    pub rewards: Vec<PackageReward>,
}

/// Why a package's probabilistic nodes do not rebuild S3's records.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageProbabilisticRefusal {
    /// A node names an object type no selected domain package declares.
    #[error("no selected domain package declares the object type of {0:?}")]
    UnknownModel(NodeKey),
    /// A node names an operation its object type does not declare.
    #[error("the object type declares no operation `{0}`")]
    UnknownOperation(String),
    /// A random parameter names a parameter its operation does not have.
    #[error("operation `{operation}` has no parameter `{parameter}`")]
    UnknownParameter {
        /// The operation.
        operation: String,
        /// The parameter.
        parameter: String,
    },
    /// A support value is not a value of its parameter's type.
    #[error("a support value of `{operation}({parameter})` is not of the parameter's type")]
    ValueOutsideType {
        /// The operation.
        operation: String,
        /// The parameter.
        parameter: String,
    },
    /// A delay breaks FR-253: a `uniform_interval` outside `0 <= a <= b`, a
    /// negative or repeated `discrete` delay, or a rate or weight that is not
    /// positive.
    #[error("the delay of `{operation}` breaks FR-253: {fault:?}")]
    InvalidDelay {
        /// The operation.
        operation: String,
        /// The rule it breaks.
        fault: DelayFault,
    },
    /// Two rewards of one name on one operation.
    #[error("operation `{operation}` has two rewards named `{reward}`")]
    DuplicateReward {
        /// The operation.
        operation: String,
        /// The reward.
        reward: String,
    },
    /// A package's weights sum to zero.
    #[error("the weights of `{operation}({parameter})` sum to zero")]
    ZeroSum {
        /// The operation.
        operation: String,
        /// The parameter.
        parameter: String,
    },
}

/// FSL FR-740: the provider probabilistic model and its facts that `read`
/// spells, joined to the selected domain packages' views and to `operations`
/// (the [`crate::check::StateModelAssembly::operation_table`] extension),
/// with `claims` admitted from the package as its claims (FR-940-AC-39).
///
/// FSL-only facts it sets: one [`ClaimFacts`](crate::check::source_facts::ClaimFacts)
/// per claim, as [`package_claim`](super::super::claim::package_claim) sets them.
///
/// # Errors
///
/// A [`PackageProbabilisticRefusal`] for a node whose model type,
/// operation, parameter or values the views do not carry.
pub fn package_probabilistic_model(
    state: &StateModel,
    operations: &OperationTable,
    read: &PackageProbabilistic,
    claims: Vec<super::super::claim::PackageProbabilityClaimForm>,
) -> Result<
    (
        CheckedProbabilisticModel,
        crate::check::source_facts::ProbabilisticModelFacts,
    ),
    PackageProbabilisticRefusal,
> {
    let model = state.probabilistic_draft(operations, read)?;
    let admitted = claims
        .into_iter()
        .map(super::super::claim::package_claim)
        .collect();
    Ok(model.publish_with(admitted))
}

/// Resolve an admitted operation binding through the retained model declarations.
///
/// # Errors
/// Returns the existing model/type/operation refusal for an absent declaration.
#[implements("FR-940-AC-76")]
pub fn package_probabilistic_operation(
    state: &StateModel,
    operations: &OperationTable,
    declaring: &NodeKey,
    name: &str,
) -> Result<ProbabilisticOperation, PackageProbabilisticRefusal> {
    state
        .operation(operations, declaring, name)
        .map(|(operation, _)| operation)
}

/// Join an authenticated binding's actual declaring type and declared member.
/// Inherited receiver dispatch is not performed: the carried identity already
/// names the original declaration selected by that dispatch.
///
/// # Errors
/// Preserves the existing model/member refusal or original caller stop.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub fn package_declared_task_operation<E: From<PackageProbabilisticRefusal>>(
    state: &StateModel,
    operations: &OperationTable,
    node: &NodeKey,
    name: &str,
    fund: &mut impl FnMut(filament_contract_model::NativeJoinChargeKind, u128) -> Result<(), E>,
) -> Result<ProbabilisticOperation, E> {
    use filament_contract_model::NativeJoinChargeKind::{Storage, Work};
    for view in &state.views {
        fund(Work, 1)?;
        for (key, effective) in view.view.type_identities() {
            fund(Work, 1 + key.node.len() as u128 + key.package.len() as u128)?;
            fund(
                Storage,
                1 + key.node.len() as u128 + key.package.len() as u128,
            )?;
            if crate::model::key::declaring_node_key(key, node.package()).as_ref() != Some(node) {
                continue;
            }
            let mut selected = None;
            fund_effective_task_copy(effective, fund)?;
            for declaration in operations.declared_by(effective.clone()) {
                fund(
                    Work,
                    1 + declaration.name().len() as u128 + name.len() as u128,
                )?;
                if declaration.name() == name {
                    if selected.is_some() {
                        fund(Storage, 1 + name.len() as u128)?;
                        return Err(
                            PackageProbabilisticRefusal::UnknownOperation(name.to_owned()).into(),
                        );
                    }
                    selected = Some(declaration);
                }
            }
            if selected.is_none() {
                fund(Storage, 1 + name.len() as u128)?;
                return Err(PackageProbabilisticRefusal::UnknownOperation(name.to_owned()).into());
            }
            for operation in view.view.shared_model_index().operations() {
                fund(
                    Work,
                    1 + operation.owner.node.len() as u128
                        + key.node.len() as u128
                        + operation.key.node.len() as u128
                        + name.len() as u128,
                )?;
                if &operation.owner == key
                    && crate::model::intake::member_identity_name(
                        &operation.owner.node,
                        &operation.key.node,
                    ) == Some(name)
                {
                    fund(
                        Storage,
                        4 + name.len() as u128
                            + operation.key.node.len() as u128
                            + operation.key.package.len() as u128,
                    )?;
                    fund_effective_task_copy(effective, fund)?;
                    fund(
                        Storage,
                        1 + key.node.len() as u128
                            + key.package.len() as u128
                            + view.view.domain_package().model_selection.identity.len() as u128,
                    )?;
                    return Ok(construct::probabilistic_operation(
                        view.view.domain_package().model_selection.identity.clone(),
                        operation.key.clone(),
                        effective.clone(),
                        Some(key.clone()),
                        name.to_owned(),
                    ));
                }
            }
            fund(Storage, 1 + name.len() as u128)?;
            return Err(PackageProbabilisticRefusal::UnknownOperation(name.to_owned()).into());
        }
    }
    fund(Storage, 1)?;
    Err(PackageProbabilisticRefusal::UnknownModel(node.clone()).into())
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn fund_effective_task_copy<E>(
    identity: &EffectiveId,
    fund: &mut impl FnMut(filament_contract_model::NativeJoinChargeKind, u128) -> Result<(), E>,
) -> Result<(), E> {
    use filament_contract_model::NativeJoinChargeKind::{Storage, Work};
    let mut owners = identity.owner_chain().iter();
    loop {
        fund(Work, 1)?;
        let Some(owner) = owners.next() else {
            break;
        };
        let bytes = owner.package().len() as u128 + owner.node().len() as u128;
        fund(Work, bytes)?;
        fund(Storage, 1 + bytes)?;
    }
    Ok(())
}

trait PackageProbabilisticStateModel {
    fn probabilistic_draft(
        &self,
        operations: &OperationTable,
        read: &PackageProbabilistic,
    ) -> Result<ProbabilisticModelDraft, PackageProbabilisticRefusal>;
    fn model_type(
        &self,
        node: &NodeKey,
    ) -> Result<
        (
            &crate::model::observation::ModelView,
            &filament_checked::key::DeclarationKey,
            &EffectiveId,
        ),
        PackageProbabilisticRefusal,
    >;
    fn model_root_view(&self, node: &NodeKey) -> Option<&crate::model::observation::ModelView>;
    fn operation<'o>(
        &self,
        operations: &'o OperationTable,
        node: &NodeKey,
        name: &str,
    ) -> Result<
        (
            ProbabilisticOperation,
            &'o filament_checked::model::operation::OperationDeclaration,
        ),
        PackageProbabilisticRefusal,
    >;
    fn random_parameter(
        &self,
        declared: usize,
        operation: (
            ProbabilisticOperation,
            &filament_checked::model::operation::OperationDeclaration,
        ),
        read: &PackageRandomParameter,
    ) -> Result<CheckedRandomParameter, PackageProbabilisticRefusal>;
    fn workload(
        &self,
        operations: &OperationTable,
        declared: usize,
        read: &PackageWorkload,
    ) -> Result<Workload, PackageProbabilisticRefusal>;
}

impl PackageProbabilisticStateModel for StateModel {
    /// FSL FR-740: the random parameters, workloads and delays `read` spells, as S3
    /// records them, joined to the selected domain packages' views and to
    /// `operations`, the operation table of the same packages
    /// ([`Self::operation_table`]).
    ///
    /// # Errors
    ///
    /// A [`PackageProbabilisticRefusal`] for a node whose model type,
    /// operation, parameter or values the views do not carry.
    fn probabilistic_draft(
        &self,
        operations: &OperationTable,
        read: &PackageProbabilistic,
    ) -> Result<ProbabilisticModelDraft, PackageProbabilisticRefusal> {
        let mut model = ProbabilisticModelDraft::default();
        let mut declared = 0;
        for parameter in &read.random_parameters {
            let operation =
                self.operation(operations, &parameter.declaring, &parameter.operation)?;
            model
                .random_parameters
                .push(self.random_parameter(declared, operation, parameter)?);
            declared += 1;
        }
        for workload in &read.workloads {
            model
                .workloads
                .push(self.workload(operations, declared, workload)?);
            declared += 1;
        }
        for delay in &read.delays {
            let (operation, _) = self.operation(operations, &delay.declaring, &delay.operation)?;
            if let Some(fault) = delay_fault(&delay.family) {
                return Err(PackageProbabilisticRefusal::InvalidDelay {
                    operation: delay.operation.clone(),
                    fault,
                });
            }
            model.delays.push(construct::checked_delay(
                declared,
                operation,
                match &delay.family {
                    PackageDelayFamily::Uniform => DelayDistribution::Uniform,
                    PackageDelayFamily::UniformInterval { lower, upper } => {
                        DelayDistribution::UniformRange {
                            lower: lower.clone(),
                            upper: upper.clone(),
                        }
                    }
                    PackageDelayFamily::Exponential { rate } => {
                        DelayDistribution::Exponential { rate: rate.clone() }
                    }
                    PackageDelayFamily::Discrete(rows) => DelayDistribution::Discrete(rows.clone()),
                },
            ));
            declared += 1;
        }
        for reward in &read.rewards {
            let (operation, declaration) =
                self.operation(operations, &reward.declaring, &reward.operation)?;
            if model.read_rewards.iter().any(|earlier| {
                earlier.operation().key() == operation.key() && earlier.name() == reward.name
            }) {
                return Err(PackageProbabilisticRefusal::DuplicateReward {
                    operation: reward.operation.clone(),
                    reward: reward.name.clone(),
                });
            }
            model.read_rewards.push(construct::checked_read_reward(
                declared,
                reward.name.clone(),
                operation,
                declaration.parameters().to_vec(),
                reward.value_type.clone(),
                reward.function.clone(),
            ));
            declared += 1;
        }
        Ok(model)
    }

    /// The selected domain package's view, declaration key and effective
    /// identity of the object type `node` names.
    fn model_type(
        &self,
        node: &NodeKey,
    ) -> Result<
        (
            &crate::model::observation::ModelView,
            &filament_checked::key::DeclarationKey,
            &EffectiveId,
        ),
        PackageProbabilisticRefusal,
    > {
        self.views
            .iter()
            .find_map(|view| {
                view.view
                    .type_identities()
                    .iter()
                    .find_map(|(key, effective)| {
                        (crate::model::key::declaring_node_key(key, node.package()).as_ref()
                            == Some(node))
                        .then_some((view, key, effective))
                    })
            })
            .ok_or_else(|| PackageProbabilisticRefusal::UnknownModel(node.clone()))
    }

    /// The admitted selected-package view whose `model_root` is `node`.
    fn model_root_view(&self, node: &NodeKey) -> Option<&crate::model::observation::ModelView> {
        self.views.iter().find(|view| {
            crate::check::model_root_key(&view.view.domain_package().model_selection)
                .ok()
                .as_ref()
                == Some(node)
        })
    }

    #[implements("FR-940-AC-39")]
    fn operation<'o>(
        &self,
        operations: &'o OperationTable,
        node: &NodeKey,
        name: &str,
    ) -> Result<
        (
            ProbabilisticOperation,
            &'o filament_checked::model::operation::OperationDeclaration,
        ),
        PackageProbabilisticRefusal,
    > {
        let (view, key, effective) = self.model_type(node)?;
        let unknown = || PackageProbabilisticRefusal::UnknownOperation(name.to_owned());
        // `model_type` found this exact object type in an admitted package
        // view. Package analysis can lack the external model's object type
        // in its value environment, so resolve that view's own declarations
        // directly through the shared operation table. When the value
        // environment does contain the type, keep the normal inherited and
        // ambiguity-aware resolver.
        let lookup = if self.types.object_type(effective.clone()).is_some() {
            operations.resolve(&self.types, effective.clone(), name)
        } else {
            let mut matching = operations
                .declared_by(effective.clone())
                .iter()
                .filter(|operation| operation.name() == name);
            match (matching.next(), matching.next()) {
                (None, _) => OperationLookup::Missing,
                (Some(operation), None) => OperationLookup::Declared {
                    declaring: effective.clone(),
                    operation,
                },
                (Some(_), Some(_)) => OperationLookup::Ambiguous(vec![effective.clone()]),
            }
        };
        let OperationLookup::Declared {
            declaring,
            operation,
        } = lookup
        else {
            return Err(unknown());
        };
        if &declaring != effective {
            return Err(unknown());
        }
        let resolved =
            filament_checked::construct::clause_operation(declaring.clone(), operation.clone());
        let operation_key = crate::check::AdmittedModel::from_view(&view.view)
            .operation_key(&resolved)
            .cloned()
            .ok_or_else(unknown)?;
        Ok((
            construct::probabilistic_operation(
                view.view.domain_package().model_selection.identity.clone(),
                operation_key,
                declaring,
                Some(key.clone()),
                name.to_owned(),
            ),
            operation,
        ))
    }

    fn random_parameter(
        &self,
        declared: usize,
        (operation, declaration): (
            ProbabilisticOperation,
            &filament_checked::model::operation::OperationDeclaration,
        ),
        read: &PackageRandomParameter,
    ) -> Result<CheckedRandomParameter, PackageProbabilisticRefusal> {
        let outside = || PackageProbabilisticRefusal::ValueOutsideType {
            operation: read.operation.clone(),
            parameter: read.parameter.clone(),
        };
        let (position, (_, value_type)) = declaration
            .parameters()
            .iter()
            .enumerate()
            .find(|(_, (name, _))| *name == read.parameter)
            .ok_or_else(|| PackageProbabilisticRefusal::UnknownParameter {
                operation: read.operation.clone(),
                parameter: read.parameter.clone(),
            })?;
        let mut total = Rational::from_integer(Integer::zero());
        for support in &read.support {
            total = total.add(&support.weight);
        }
        let support = read
            .support
            .iter()
            .map(|support| {
                let probability = support.weight.div(&total).ok_or_else(|| {
                    PackageProbabilisticRefusal::ZeroSum {
                        operation: read.operation.clone(),
                        parameter: read.parameter.clone(),
                    }
                })?;
                Ok(construct::support_value(
                    CheckedLiteral(value_of(&support.value, value_type).ok_or_else(outside)?),
                    support.weight.clone(),
                    probability,
                ))
            })
            .collect::<Result<Vec<_>, PackageProbabilisticRefusal>>()?;
        Ok(construct::checked_random_parameter(
            declared,
            operation,
            read.parameter.clone(),
            position,
            value_type.clone(),
            support,
        ))
    }

    #[implements("FR-740-AC-9")]
    fn workload(
        &self,
        operations: &OperationTable,
        declared: usize,
        read: &PackageWorkload,
    ) -> Result<Workload, PackageProbabilisticRefusal> {
        let mut weights = Vec::with_capacity(read.weights.len());
        for weight in &read.weights {
            let (operation, _) =
                self.operation(operations, &weight.declaring, &weight.operation)?;
            weights.push((operation, weight.weight.clone()));
        }
        let (model, model_key) = if let Some(view) = self.model_root_view(&read.model) {
            let identity = view.view.domain_package().model_selection.identity.clone();
            (identity, None)
        } else {
            let (view, key, _) = self.model_type(&read.model)?;
            (
                view.view.domain_package().model_selection.identity.clone(),
                Some(key.clone()),
            )
        };
        Ok(construct::workload(
            declared,
            read.name.clone(),
            model.clone(),
            model,
            model_key,
            weights,
        ))
    }
}

/// The FR-253 rule `family` breaks, if any: the checks S3 makes of a written
/// distribution, repeated on the read-back so a package from another producer
/// rebuilds no record S3 could not have checked.
fn delay_fault(family: &PackageDelayFamily) -> Option<DelayFault> {
    let positive = |value: &Rational| !value.is_zero() && !value.numerator().is_negative();
    match family {
        PackageDelayFamily::Uniform => None,
        PackageDelayFamily::UniformInterval { lower, upper } => (lower.numerator().is_negative()
            || upper.sub(lower).numerator().is_negative())
        .then_some(DelayFault::UniformRange),
        PackageDelayFamily::Exponential { rate } => {
            (!positive(rate)).then_some(DelayFault::NonPositiveRate)
        }
        PackageDelayFamily::Discrete(rows) => {
            for (at, (delay, weight)) in rows.iter().enumerate() {
                if delay.numerator().is_negative() {
                    return Some(DelayFault::NegativeDelay);
                }
                if rows[..at].iter().any(|(earlier, _)| earlier == delay) {
                    return Some(DelayFault::RepeatedDelay);
                }
                if !positive(weight) {
                    return Some(DelayFault::NonPositiveWeight);
                }
            }
            None
        }
    }
}

/// The scalar-limit bits of one package literal (FR-185's exact-value
/// measure).
const LITERAL_INTEGER_BITS: u64 = 65_536;

/// The value of `ty` that `literal` spells, admitted by `ty` itself: an
/// `Int`, `Rational` or bounded-quantity literal outside its type's bounds
/// is no value of it, so the reader refuses what S3 would have refused.
fn value_of(literal: &PackageLiteral, ty: &ValueType) -> Option<Value> {
    let value = unchecked_value_of(literal, ty)?;
    ty.admits(&value).then_some(value)
}

fn unchecked_value_of(literal: &PackageLiteral, ty: &ValueType) -> Option<Value> {
    match (literal, ty) {
        (PackageLiteral::Boolean(value), ValueType::Boolean) => Some(Value::Boolean(*value)),
        (PackageLiteral::Integer(value), ValueType::Integer | ValueType::Int(_)) => {
            Some(Value::Integer(value.clone()))
        }
        (PackageLiteral::Rational(value), ValueType::Rational(_)) => {
            Some(Value::Rational(value.clone()))
        }
        (PackageLiteral::Quantity(magnitude), ValueType::Quantity(unit)) => Some(Value::Quantity(
            Quantity::new(magnitude.clone(), unit.clone()),
        )),
        (PackageLiteral::Quantity(magnitude), ValueType::BoundedQuantity(bounded)) => Some(
            Value::Quantity(Quantity::new(magnitude.clone(), bounded.unit().clone())),
        ),
        (PackageLiteral::Text(text), ValueType::Text(text_type)) => {
            let payload = TextPayload::from_utf8(text.as_bytes()).ok()?;
            // Limits sized to this literal: its own bytes and scalars in,
            // and the worst normalization expansion (18x, NFKC) out.
            let length = u64::try_from(text.len()).ok()?;
            let bounds = Bounds::new(
                ValueLimits {
                    integer_bits: LITERAL_INTEGER_BITS,
                    decimal_digits: LITERAL_INTEGER_BITS,
                    scale_expansion: LITERAL_INTEGER_BITS,
                    text_input_bytes: length,
                    text_scalars: length,
                    normalized_scalars: length.saturating_mul(18),
                    unit_edges: LITERAL_INTEGER_BITS,
                    value_occurrences: LITERAL_INTEGER_BITS,
                },
                Cancel::new(),
            );
            let storage = StorageBudget::new(
                StorageClass::Builder,
                length
                    .saturating_mul(64)
                    .saturating_add(LITERAL_INTEGER_BITS),
            );
            Some(Value::Text(
                admit_text(&payload, text_type, &bounds, &storage).completed()?,
            ))
        }
        (PackageLiteral::Enum(case), ValueType::Enum(shape)) => {
            let variant = shape.variants().find(|variant| variant.case() == case)?;
            Some(Value::Enum(filament_exact::EnumMember::new(
                variant.clone(),
                shape.rank(variant)?,
            )))
        }
        _ => None,
    }
}
