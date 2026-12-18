// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-800 to FR-803: the goal, objective and policy rules of a plan
//! synthesis written in FSL source, evaluated over the checked package.
//!
//! [`CheckedPlanReader`] is the [`PlanRules`] of one checked `synthesis` declaration
//! whose grammar is a model object type. The declaration's `satisfies` block
//! and objective were typed over the plan value (`fsl_semantics`'s
//! `CheckedPlan`); here the plan the search is judging is written as that
//! value (`length`, `final`, `initial`, `steps`) and the checked bodies are
//! evaluated over it under one evaluation meter. An evaluation that is
//! undefined does not reach the goal and ranks no plan (FSpec FR-800, FR-802);
//! one the meter denies stops the search `incomplete` (FSpec FR-801).

use filament_checked::model::timed::CheckedTimeSourceRef;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_eval::value::plan_nodes::{self, PlanNode};
use fsl_eval::value::PlanTerms;
use std::borrow::Cow;
use std::collections::BTreeMap;

use filament_checked::model::plan::{CheckedPlan, PlanOperation};
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::CheckedTemporalClauseNode as TemporalClauseNode;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::timed::CheckedTimedModel;
use filament_checked::node::{Arithmetic, NodeKind};
use filament_checked::CheckedBody;
use filament_exact::{
    from_admitted, from_admitted_slots, CollectionKind, CollectionType, EnumMember, FieldValue,
    Integer, Outcome, Rational, ScalarLimits, UnionValue, Value, ValueType,
};
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::stop::Stop as ValueStop;
use fsl_eval::automaton::{PolicyContext, PolicyState, PolicyStateError, StepPolicy};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::model_subject::{AtomStop, ModelLetters};
use fsl_eval::simulation::model::{read_prepared_plan_clause, ClauseSource, PreparedClauseLetters};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, NoClaimInstances};
use fsl_eval::simulation::{ConflictingIdentity, NotSimulated};
use fsl_eval::temporal::AtomReading;
use fsl_eval::value::plan_reads_field as reads_field;
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::CheckedSynthesis;
use fsl_semantics::model::state::StateObject;
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::One;

use super::types::{
    Direction, MonitorStep, ObjectiveEvaluation, PlanRules, PlanStep, PlanView, RuleStop, StepTotal,
};

/// Why a checked synthesis cannot be judged as a plan.
#[derive(Debug, thiserror::Error)]
pub(crate) enum PlanReaderError {
    /// The checker retained the original native preparation failure.
    #[error(transparent)]
    PackageInput(Box<fsl_eval::simulation::model::PendingPackageForm>),
    /// Independent term interpretation stopped on the original policy ledger.
    #[error(transparent)]
    Policy(#[from] fsl_eval::automaton::PolicyStateError),
    /// The selected package plan has an unsupported admitted form.
    #[error("package planning of {0} is not supported")]
    PackageUnsupported(String),
    /// An original native model constructor stopped before a domain existed.
    #[error("native model construction stopped: {0:?}")]
    Native(fsl_eval::simulation::ExpansionStop),
    /// An admitted source form whose plan adapter is not implemented yet.
    #[error("source planning of {form} is not yet implemented")]
    UnsupportedForm {
        /// The specific unsupported form.
        form: String,
        /// The authored expression that selects it.
        location: filament_semantic_value::location::ExpressionLocation,
    },
    /// A result type has no declared finite domain and its checked operation
    /// contract does not prove a finite candidate set.
    #[error(
        "native operation `{operation}` has no complete finite result domain for {result_type}"
    )]
    UnsupportedResultDomain {
        /// The operation whose declared result cannot be enumerated.
        operation: String,
        /// The declared result's FSL type spelling.
        result_type: String,
        /// The result-bearing contract predicate, or the nearest available
        /// source locus when the model result declaration has no source map.
        location: Box<filament_semantic_value::location::ExpressionLocation>,
        /// The selected plan declaration that owns the refusal.
        declaration: String,
        /// The exact selected profile identity.
        profile: String,
    },
    /// The declaration's grammar is not a model object type.
    #[error("the synthesis `{0}` is not a plan synthesis")]
    NotAPlan(String),
    /// The model has an operation the plan value's operation enum does not
    /// list.
    #[error("the model's operation `{0}` is not an operation of the plan value")]
    UnknownOperation(String),
    /// The subject's initial records give one universe key two types, so no
    /// policy has an instance set to monitor (FR-125 "Instancing").
    #[error("instance key {} has conflicting object identities", .0.key)]
    ConflictingIdentity(Box<ConflictingIdentity>),
}

/// One step argument in its canonical value order (FSpec FR-804).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ArgumentKey {
    /// A Boolean argument.
    Boolean(bool),
    /// An integer argument.
    Integer(Integer),
    /// A reference in the canonical order of its complete identity.
    Reference(filament_exact::ObjectReference),
    /// An admitted enum member's declaration rank. The operation fixes its enum type.
    Enum(u32),
}

impl ArgumentKey {
    fn of(value: &Value) -> Option<Self> {
        Some(match value {
            Value::Boolean(value) => Self::Boolean(*value),
            Value::Integer(value) => Self::Integer(value.clone()),
            Value::Reference(value) => Self::Reference(value.clone()),
            Value::Enum(value) => Self::Enum(value.rank()),
            _ => return None,
        })
    }
}

/// What one checked body evaluated to.
enum Evaluated {
    Value(Value),
    Undefined,
}

/// The `PlanRules` of one checked plan synthesis.
pub(crate) struct CheckedPlanReader<
    'a,
    T: PlanTerms<'a> = (&'a CheckedBody, Option<&'a CheckedBody>),
> {
    synthesis: T,
    context: T::Context,
    plan: Cow<'a, CheckedPlan>,
    types: &'a TypeEnvironment,
    /// The original native operation enum shape.
    operation_enum: &'a filament_exact::EnumShape,
    time_source: Option<&'a CheckedTimeSourceRef>,
    has_probability: bool,
    random_parameters: Cow<'a, [Vec<usize>]>,
    system: &'a ModelSystem<'a>,
    /// The index in the plan value's operation list of each operation text a
    /// transition carries.
    operations: BTreeMap<String, usize>,
    native_operations: std::sync::Arc<[(filament_exact::EffectiveId, String)]>,
    native_timed_guards: Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>>,
    direction: Direction,
    goal_reads_final_attributes: bool,
    goal_reads_time: bool,
    elapsed_minimum: bool,
    objective_reads_final_attributes: bool,
    objective_reads_probability: bool,
    /// The temporal clauses the plan must satisfy, in the request's order
    /// (FSpec FR-803).
    policies: Vec<ClauseSource<'a>>,
    /// The states of each full-prefix policy trace, by monitor id. The
    /// history adapter preserves activation positions and captures for source
    /// policies outside the compact canonical monitor fragment.
    traces: Vec<Vec<ModelSimState>>,
    positive_policies: bool,
    canonical_policies: bool,
    timed: Option<fsl_eval::simulation::model::TimedSystem<'a, 'a>>,
    policy_cache: Vec<StepPolicy>,
    /// Immutable bindings; each call owns its transient reader.
    policy_letters: Vec<Option<PreparedClauseLetters<'a, 'a>>>,
    /// Policy instance lists prepared before search. An inner `None` marks a
    /// non-reference `over` binding, not an empty object policy.
    policy_instances: Option<Vec<Option<Vec<ModelInstance>>>>,
    trace_ids: fsl_eval::automaton::PolicyTraceIndex,
    /// Whether the last objective read produced a NaN, kept separate from an
    /// ordinary undefined objective for FR-802 result accounting.
    last_objective_nan: bool,
    fault: Option<String>,
}

impl<'a> CheckedPlanReader<'a> {
    #[ix_trace_rs::string_edge]
    #[implements("FR-1012-AC-15", "FR-1012-AC-21", "FR-1012-AC-22", "FR-1012-AC-23")]
    fn admit_policy(
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        positive: bool,
        time_source: Option<&CheckedTimeSourceRef>,
    ) -> Result<(), PlanReaderError> {
        let admitted = match clause.profile() {
            TemporalProfile::Timed => {
                matches!(
                    time_source.map(CheckedTimeSourceRef::source),
                    Some(filament_checked::model::temporal::TimeSourceKind::Tick { .. }
                        | filament_checked::model::temporal::TimeSourceKind::Dense)
                )
                    && clause.clock() == "model-time"
                    && crate::certificate::automaton::plan_word::admits(clause, true)
            }
            TemporalProfile::InfiniteTrace => !positive || clause.clock() == "model-steps",
            TemporalProfile::EventPositionFalseExtension => {
                clause.clock() == "model-steps" && crate::certificate::automaton::plan_word::admits(clause, false)
            }
            _ => !positive,
        };
        if admitted {
            Ok(())
        } else {
            Err(PlanReaderError::Policy(
                fsl_eval::automaton::AutomatonError::ProfileNotTranslated { profile: clause.profile() }.into()
            ))
        }
    }

    /// The rules of `synthesis` over `system` without restarting its active
    /// evaluation meter. Used when checking a certificate from the same search.
    pub(crate) fn with_shared_meter(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        system: &'a ModelSystem<'a>,
        policies: Vec<&'a TemporalClauseNode>,
        limits: ScalarLimits,
    ) -> Result<Self, PlanReaderError> {
        Self::build(package, synthesis, system, policies, limits, false)
    }

    #[implements("FR-1012-AC-15")]
    #[ix_trace_rs::string_edge]
    fn build(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        system: &'a ModelSystem<'a>,
        policies: Vec<&'a TemporalClauseNode>,
        limits: ScalarLimits,
        start_meter: bool,
    ) -> Result<Self, PlanReaderError> {
        let plan = synthesis
            .plan()
            .ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?;
        let facts = synthesis
            .plan_facts()
            .ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?;
        let scope = facts.scope();
        let time_source = facts.time_source();
        let has_probability = facts.probability().is_some();
        let positive_length =
            !matches!(synthesis.domain(), ValueType::Int(domain) if domain.upper().is_zero());
        let positive_policies = policies
            .iter()
            .all(|node| Self::admit_policy(node.clause(), true, time_source).is_ok());
        let canonical_policies = positive_policies
            && policies
                .iter()
                .all(|node| StepPolicy::new(node.clause()).is_some());
        for node in &policies {
            Self::admit_policy(node.clause(), positive_length, time_source)?;
        }
        if start_meter {
            system.share_evaluation_meter(limits);
        }
        let shape = plan.shape();
        let mut operations = BTreeMap::new();
        for (declaring, name, text) in system.operations() {
            let index = shape
                .operations()
                .iter()
                .position(|operation| {
                    operation.declaring() == &declaring && operation.name() == name
                })
                .ok_or_else(|| PlanReaderError::UnknownOperation(name.to_owned()))?;
            operations.insert(text.to_owned(), index);
        }
        for operation in shape.operations() {
            let declaration = scope
                .operations()
                .declared_by(operation.declaring().clone())
                .iter()
                .find(|declaration| declaration.name() == operation.name())
                .ok_or_else(|| PlanReaderError::UnknownOperation(operation.name().to_owned()))?;
            if let Some(result) = declaration.result() {
                if !system
                    .has_complete_native_result_domain(
                        package,
                        operation.declaring(),
                        operation.name(),
                        result,
                    )
                    .map_err(PlanReaderError::Native)?
                {
                    let profile = synthesis
                        .profile_identity()
                        .ok_or_else(|| {
                            PlanReaderError::UnknownOperation("synthesis profile".to_owned())
                        })?
                        .to_owned();
                    return Err(PlanReaderError::UnsupportedResultDomain {
                        operation: operation.name().to_owned(),
                        result_type: fsl_semantics::model::spelling::fsl_spelling(
                            &fsl_semantics::model::domain_package::ValueTypeRef::Resolved(
                                Box::new(result.clone()),
                            ),
                            &Default::default(),
                            None,
                        ),
                        location: Box::new(
                            system
                                .native_result_contract_locus(
                                    package,
                                    operation.declaring(),
                                    operation.name(),
                                )
                                .unwrap_or_else(|| synthesis.satisfies().root().location().clone()),
                        ),
                        declaration: synthesis.name().to_owned(),
                        profile,
                    });
                }
            }
        }
        let native_operations = shape
            .operations()
            .iter()
            .map(|operation| (operation.declaring().clone(), operation.name().to_owned()))
            .collect::<Vec<_>>()
            .into();
        let direction = match synthesis.objective_direction() {
            Some("maximize") => Direction::Maximize,
            _ => Direction::Minimize,
        };
        let plan_key = shape.plan();
        let attributes = |body: &CheckedBody| {
            shape
                .inline()
                .iter()
                .any(|name| reads_field(body, shape.state(), name))
        };
        let goal_reads_final_attributes = attributes(synthesis.satisfies());
        let objective_reads_final_attributes = synthesis.objective().is_some_and(attributes);
        let objective_reads_probability = synthesis
            .objective()
            .is_some_and(|body| reads_field(body, plan_key, "probability"));
        if goal_reads_final_attributes || objective_reads_final_attributes {
            use fsl_eval::simulation::TransitionSystem;
            let unique = system
                .try_initial()
                .map_err(PlanReaderError::Native)?
                .iter()
                .all(|state| {
                    state
                        .state()
                        .populations
                        .values()
                        .flat_map(|objects| objects.values())
                        .filter(|object| {
                            system
                                .type_identity(&object.type_identity)
                                .is_some_and(|identity| {
                                    scope.types().conforms(identity, shape.grammar().clone())
                                })
                        })
                        .count()
                        == 1
                });
            let deletes = shape.operations().iter().any(|operation| {
                scope
                    .operations()
                    .declared_by(operation.declaring().clone())
                    .iter()
                    .find(|declaration| declaration.name() == operation.name())
                    .is_some_and(|declaration| {
                        let effect = declaration.effect();
                        !effect.deletes.is_empty()
                            || effect.deletes_receiver
                            || !effect.deletes_arguments.is_empty()
                    })
            });
            if !unique || deletes {
                let body = if goal_reads_final_attributes {
                    synthesis.satisfies()
                } else {
                    synthesis
                        .objective()
                        .ok_or_else(|| PlanReaderError::UnsupportedForm {
                            form: "objective attribute projection has no synthesis objective"
                                .to_owned(),
                            location: synthesis.satisfies().root().location().clone(),
                        })?
                };
                return Err(PlanReaderError::UnsupportedForm {
                    form: "ambiguous grammar-object state-field projection (requires exactly one stable grammar object)".to_owned(),
                    location: body.root().location().clone(),
                });
            }
        }

        for node in &policies {
            if let Err(NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(
                conflict,
            ))) = system.claim_instances(&node.clause().over().1)
            {
                return Err(PlanReaderError::ConflictingIdentity(conflict));
            }
        }

        let timed = match time_source {
            Some(source) => Some(
                fsl_eval::simulation::model::TimedSystem::new(system, source.model())
                    .map_err(|_| PlanReaderError::UnsupportedForm {
                        form: "the admitted timed model has no timed plan subject".to_owned(),
                        location: synthesis.satisfies().root().location().clone(),
                    })?
                    .retaining_plan_predicate_stops(),
            ),
            None => None,
        };
        let native_timed_guards = timed
            .as_ref()
            .and_then(fsl_eval::simulation::model::TimedSystem::timed_model)
            .map(|model| {
                model
                    .guards()
                    .iter()
                    .map(|guard| {
                        (
                            guard.operation().declaring().clone(),
                            guard.operation().declaration().name().to_owned(),
                            guard.clause().to_owned(),
                        )
                    })
                    .collect::<Vec<_>>()
                    .into()
            });
        let types = facts.scope().types();
        let operation_enum = types
            .composite(plan.shape().step().clone())
            .and_then(|declaration| match declaration.shape() {
                CompositeShape::Record(fields) => {
                    fields.iter().find(|field| field.name() == "operation")
                }
                _ => None,
            })
            .and_then(|field| match field.value_type() {
                ValueType::Enum(shape) => Some(shape),
                _ => None,
            })
            .ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?;
        let native_time_source = match facts.time_source() {
            Some(source) => Some(
                package
                    .checked()
                    .time_sources()
                    .iter()
                    .find(|native| native.model_node() == source.model_node())
                    .ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?,
            ),
            None => None,
        };
        let goal = synthesis.satisfies().root();
        let goal_reads_time = plan_nodes::reads_field(goal, shape.plan(), "elapsed")
            || plan_nodes::reads_field(goal, shape.step(), "delay");
        let dense = native_time_source.is_some_and(|source| {
            matches!(
                source.source(),
                filament_checked::model::temporal::TimeSourceKind::Dense
            )
        });
        let objective = synthesis.objective().map(CheckedBody::root);
        let elapsed_minimum = elapsed_minimum(objective, plan, direction, dense, system)?
            .ok_or_else(|| PlanReaderError::UnsupportedForm {
                form: "continuous-delay objective without an independent extremum proof".to_owned(),
                location: objective.unwrap_or(goal).location().clone(),
            })?;
        Ok(Self {
            context: (package, scope.scope_view()),
            types,
            synthesis: (synthesis.satisfies(), synthesis.objective()),
            plan: Cow::Borrowed(plan),
            operation_enum,
            time_source: native_time_source,
            has_probability,
            random_parameters: Cow::Borrowed(facts.all_random_parameters()),
            system,
            operations,
            native_operations,
            native_timed_guards,
            direction,
            goal_reads_final_attributes,
            goal_reads_time,
            elapsed_minimum,
            objective_reads_final_attributes,
            objective_reads_probability,
            policies: policies.into_iter().map(ClauseSource::Source).collect(),
            traces: Vec::new(),
            positive_policies,
            canonical_policies,
            timed,
            policy_cache: Vec::new(),
            policy_letters: Vec::new(),
            policy_instances: None,
            trace_ids: Vec::new(),
            last_objective_nan: false,
            fault: None,
        })
    }
}

impl<'a> CheckedPlanReader<'a, &'a fsl_package_read::BareSynthesis> {
    /// Bind the original projected terms, independently admitted shape and native model.
    #[implements("FR-1012-AC-15", "FR-1012-AC-18")]
    #[ix_trace_rs::string_edge]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn in_package(
        input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
        synthesis: &'a fsl_package_read::BareSynthesis,
        declaration: &str,
        plan: CheckedPlan,
        system: &'a ModelSystem<'a>,
        policies: Vec<ClauseSource<'a>>,
        time_source: Option<&'a CheckedTimeSourceRef>,
    ) -> Result<Self, PlanReaderError> {
        if !synthesis.belongs_to(input.package()) {
            return Err(PlanReaderError::NotAPlan(declaration.to_owned()));
        }
        let unsupported = |form: &str| PlanReaderError::PackageUnsupported(form.to_owned());
        let positive_policies = policies.iter().all(|policy| {
            CheckedPlanReader::admit_policy(policy.clause(), true, time_source).is_ok()
        });
        let positive_length = !synthesis.domain().upper().is_zero();
        for policy in &policies {
            CheckedPlanReader::admit_policy(policy.clause(), positive_length, time_source)?;
        }
        let canonical_policies = positive_policies
            && policies.iter().all(|policy| StepPolicy::new(policy.clause()).is_some());
        let shape = plan.shape();
        let operations = system.operations();
        let mut operation_indices = BTreeMap::new();
        let mut random_parameters = Vec::new();
        let mut native_operations = Vec::new();
        let mut deletes = false;
        for (index, operation) in shape.operations().iter().enumerate() {
            let (_, _, identity) = operations.iter().find(|(owner, name, _)| {
                operation.declaring() == owner && operation.name() == *name
            }).ok_or_else(|| PlanReaderError::UnknownOperation(operation.name().to_owned()))?;
            operation_indices.insert((*identity).to_owned(), index);
            random_parameters.push(system.random_parameter_positions(identity).collect::<Vec<_>>());
            native_operations.push((operation.declaring().clone(), operation.name().to_owned()));
            let signature = system.input().operations.declared_by(operation.declaring().clone())
                .iter().find(|declared| declared.name() == operation.name())
                .ok_or_else(|| PlanReaderError::UnknownOperation(operation.name().to_owned()))?;
            let effect = signature.effect();
            deletes |= !effect.deletes.is_empty() || effect.deletes_receiver || !effect.deletes_arguments.is_empty();
            if let Some(result) = signature.result() {
                if !system.has_native_result_domain(result).map_err(PlanReaderError::Native)?
                    && system.finite_package_result_values(operation.declaring(), operation.name(), result)
                        .map_err(|original| PlanReaderError::PackageInput(Box::new(original)))?
                        .map_err(PlanReaderError::Native)?
                        .is_none()
                {
                    return Err(unsupported(&format!("operation {} has no complete result domain", operation.name())));
                }
            }
        }
        let has_probability = random_parameters.iter().any(|positions| !positions.is_empty());
        let types = input.refinement_world().types();
        let operation_enum = types
            .composite(shape.step().clone())
            .and_then(|declaration| match declaration.shape() {
                CompositeShape::Record(fields) => fields.iter().find(|field| field.name() == "operation"),
                _ => None,
            })
            .and_then(|field| match field.value_type() {
                ValueType::Enum(shape) => Some(shape),
                _ => None,
            })
            .ok_or_else(|| PlanReaderError::NotAPlan(declaration.to_owned()))?;
        let direction = if synthesis.objective().is_some_and(|objective| objective.maximizes()) {
            Direction::Maximize
        } else {
            Direction::Minimize
        };
        let goal = synthesis.goal_node();
        let objective = synthesis.objective_node();
        let attributes = |node| shape.inline().iter()
            .any(|name| plan_nodes::reads_field(node, shape.state(), name));
        let goal_reads_final_attributes = attributes(goal);
        let objective_reads_final_attributes = objective.is_some_and(attributes);
        if goal_reads_final_attributes || objective_reads_final_attributes {
            use fsl_eval::simulation::TransitionSystem;
            let unique = system.try_initial().map_err(PlanReaderError::Native)?.iter().all(|state| {
                state.state().populations.values().flat_map(|objects| objects.values())
                    .filter(|object| system.type_identity(&object.type_identity)
                        .is_some_and(|identity| types.conforms(identity, shape.grammar().clone())))
                    .count() == 1
            });
            if !unique || deletes {
                return Err(unsupported("ambiguous grammar-object state-field projection"));
            }
        }
        for policy in &policies {
            if let Err(NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(conflict))) =
                system.claim_instances(&policy.clause().over().1)
            {
                return Err(PlanReaderError::ConflictingIdentity(conflict));
            }
        }
        let goal_reads_time = plan_nodes::reads_field(goal, shape.plan(), "elapsed")
            || plan_nodes::reads_field(goal, shape.step(), "delay");
        let objective_reads_probability = objective
            .is_some_and(|node| plan_nodes::reads_field(node, shape.plan(), "probability"));
        let dense = time_source.is_some_and(|source| {
            matches!(source.source(), filament_checked::model::temporal::TimeSourceKind::Dense)
        });
        let elapsed_minimum = elapsed_minimum(objective, &plan, direction, dense, system)?
            .ok_or_else(|| unsupported("continuous-delay objective without an independent extremum proof"))?;
        let timed = time_source.map(|source| {
            fsl_eval::simulation::model::TimedSystem::new(system, source.model())
                .map(fsl_eval::simulation::model::TimedSystem::retaining_plan_predicate_stops)
                .map_err(|_| unsupported("the admitted timed model has no timed plan subject"))
        }).transpose()?;
        let native_timed_guards = timed.as_ref()
            .and_then(fsl_eval::simulation::model::TimedSystem::timed_model)
            .map(|model| model.guards().iter().map(|guard| (
                guard.operation().declaring().clone(),
                guard.operation().declaration().name().to_owned(),
                guard.clause().to_owned(),
            )).collect::<Vec<_>>().into());
        Ok(Self {
            context: input,
            synthesis,
            plan: Cow::Owned(plan),
            types,
            operation_enum,
            time_source,
            has_probability,
            random_parameters: Cow::Owned(random_parameters),
            system,
            operations: operation_indices,
            native_operations: native_operations.into(),
            native_timed_guards,
            direction,
            goal_reads_final_attributes,
            goal_reads_time,
            elapsed_minimum,
            objective_reads_final_attributes,
            objective_reads_probability,
            policies,
            traces: Vec::new(),
            positive_policies,
            canonical_policies,
            timed,
            policy_cache: Vec::new(),
            policy_letters: Vec::new(),
            policy_instances: None,
            trace_ids: Vec::new(),
            last_objective_nan: false,
            fault: None,
        })
    }
}

#[implements("FR-1012-AC-18", "FSpec-FR-808-AC-3")]
fn elapsed_minimum<'a, N: PlanNode<'a>>(
    objective: Option<N>,
    plan: &CheckedPlan,
    direction: Direction,
    dense: bool,
    system: &ModelSystem<'_>,
) -> Result<Option<bool>, PolicyStateError> {
    let Some(node) = objective.filter(|_| dense) else {
        return Ok(Some(false));
    };
    let shape = plan.shape();
    if !plan_nodes::reads_field(node, shape.plan(), "elapsed")
        && !plan_nodes::reads_field(node, shape.step(), "delay")
    {
        return Ok(Some(false));
    }
    Ok((direction == Direction::Minimize
        && super::time_expression::has_elapsed_minimum(node, shape.plan(), shape.step(), system)?)
        .then_some(true))
}

impl<'a, T: PlanTerms<'a>> CheckedPlanReader<'a, T> {
    /// The operation of `step` in the plan value's operation list.
    pub(crate) fn operation(&self, step: &ModelTransition) -> Option<&PlanOperation> {
        self.operations
            .get(step.operation())
            .and_then(|index| self.plan.shape().operations().get(*index))
    }

    /// The original dense native subject selected by the admitted plan.
    pub(crate) fn dense_timed_system(
        &self,
    ) -> Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>> {
        let timed = self.timed.as_ref()?;
        self.time_source.filter(|source| {
            matches!(
                source.source(),
                filament_checked::model::temporal::TimeSourceKind::Dense
            )
        })?;
        Some(timed)
    }

    /// Read the timing comparisons of the plan's admitted Boolean goal.
    ///
    /// # Errors
    /// The originating meter stop or the first unsupported time expression.
    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    pub(crate) fn timed_goal_bounds(&self) -> Result<Vec<(bool, Rational)>, RuleStop> {
        if !self.goal_reads_time {
            return Ok(Vec::new());
        }
        super::time_expression::goal_cuts(
            self.synthesis.goal_node(),
            self.plan.shape().plan(),
            self.plan.shape().step(),
            self.system,
        )
        .map_err(|original| self.policy_stop(original))
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-262-AC-14", "FR-1012-AC-19")]
    #[implements("FR-1012-AC-18", "FSpec-FR-808-AC-2")]
    fn timed_frontier_of_prefix(
        &self,
        prefix: &PlanView<'_>,
    ) -> Result<Vec<fsl_eval::simulation::model::TimedState>, RuleStop> {
        use fsl_eval::simulation::model::advance_native_plan_frontier;
        let Some((timed, first)) = self.timed.as_ref().zip(prefix.states.first()) else {
            return Ok(Vec::new());
        };
        if prefix.steps.len().checked_add(1) != Some(prefix.states.len()) {
            return Ok(Vec::new());
        }
        let initial = fsl_eval::automaton::policy_timed_initial(timed)
            .map_err(|error| self.policy_stop(error))?
            .map_err(RuleStop::NativeConstruction)?;
        let mut frontier = Vec::new();
        for state in initial {
            if self.same_state(state.discrete(), first)? {
                fsl_eval::automaton::grow_policy_storage(
                    &mut frontier, 1, &mut self.system.evaluation_meter(),
                ).map_err(|stop| self.policy_stop(stop))?;
                frontier.push(state);
            }
        }
        for (step, post) in prefix.steps.iter().zip(prefix.states.iter().skip(1)) {
            if frontier.is_empty() {
                break;
            }
            let Some((receiver, arguments)) = step.native_values() else {
                return Ok(Vec::new());
            };
            frontier = advance_native_plan_frontier(
                timed, &frontier, step.invocation(), receiver, arguments, post, step.delay(),
            ).map_err(RuleStop::from)?;
        }
        Ok(frontier)
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-1012-AC-19")]
    fn same_state(&self, left: &ModelSimState, right: &ModelSimState) -> Result<bool, RuleStop> {
        fsl_eval::automaton::policy_states_equal(
            self.system,
            left,
            right,
            &mut self.system.evaluation_meter(),
        )
        .map_err(|error| self.policy_stop(error))
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-1012-AC-19")]
    fn dense_delay(
        &self,
        current: &fsl_eval::simulation::model::TimedState,
        step: &PlanStep,
        post: &ModelSimState,
    ) -> Result<Option<(Rational, Rational, bool)>, RuleStop> {
        let Some(timed) = self.timed.as_ref() else {
            return Ok(None);
        };
        let Some((receiver, arguments)) = step.native_values() else {
            return Ok(None);
        };
        let guards = timed
            .guarded_steps_for_candidate(
                current.discrete(),
                step.invocation(),
                receiver,
                arguments,
                post,
            )
            .map_err(RuleStop::NativeTimed)?;
        let invariants = timed
            .invariants(current.discrete())
            .map_err(RuleStop::NativeTimed)?;
        let urgent = timed
            .is_urgent(current.discrete())
            .map_err(RuleStop::NativeTimed)?;
        let scale = delay_grid_scale(timed.model());
        let mut selected: Option<(Rational, Rational, bool)> = None;
        for guarded in guards {
            if !self.same_state(guarded.post(), post)? {
                continue;
            }
            for part in guarded.parts() {
                let Some((delay, infimum, attained)) =
                    least_delay(part, &invariants, current.clocks(), &scale)
                else {
                    continue;
                };
                if urgent && !delay.is_zero() {
                    continue;
                }
                let Some(delayed) = timed
                    .delay(current, &delay)
                    .map_err(RuleStop::NativeTimed)?
                else {
                    continue;
                };
                let candidates = timed
                    .steps_over_candidates(vec![guarded.clone()], &delayed)
                    .map_err(RuleStop::NativeTimed)?;
                let mut reached = false;
                for (candidate, state) in candidates {
                    if self.same_state(candidate.post(), post)?
                        && self.same_state(state.discrete(), post)?
                    {
                        reached = true;
                        break;
                    }
                }
                if reached && selected.as_ref().is_none_or(|(kept, _, _)| delay < *kept) {
                    selected = Some((delay, infimum, attained));
                }
            }
        }
        Ok(selected)
    }

    /// The plan value of `view`, its steps numbered from `first`.
    fn plan_value(&mut self, view: &PlanView<'_>, first: usize) -> Option<Value> {
        let built = self.build_plan(view, first, None);
        if built.is_none() {
            self.fault
                .get_or_insert_with(|| "a plan value could not be built".to_owned());
        }
        built
    }

    /// Exact goal probability over a plan prefix's support. Each support
    /// member evaluates the authored goal against its own terminal state.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn goal_probability(&mut self, plan: &PlanView<'_>) -> Result<Rational, RuleStop> {
        let scenarios = if plan.scenarios.is_empty() {
            let Some(state) = plan.states.last() else {
                return Ok(Rational::from_integer(Integer::zero()));
            };
            vec![super::types::PlanScenario {
                outcomes: vec![super::types::PlanOutcome {
                    state: state.clone(),
                    probability: Rational::from_integer(Integer::one()),
                    monitors: Vec::new(),
                }],
            }]
        } else {
            plan.scenarios.to_vec()
        };
        let mut worst = None;
        for scenario in &scenarios {
            let mut probability = Rational::from_integer(Integer::zero());
            for outcome in &scenario.outcomes {
                let mut states = plan.states.to_vec();
                let Some(last) = states.last_mut() else {
                    return Ok(probability);
                };
                *last = outcome.state.clone();
                let view = PlanView {
                    states: &states,
                    steps: plan.steps,
                    scenarios: std::slice::from_ref(scenario),
                    probability: None,
                };
                if self.readable(self.goal_reads_final_attributes, &view) {
                    if let Some(value) = self.plan_value(&view, 0) {
                        if matches!(
                            self.evaluate_node(self.synthesis.goal_node(), value)?,
                            Evaluated::Value(Value::Boolean(true))
                        ) {
                            probability = probability.add(&outcome.probability);
                        }
                    }
                }
            }
            worst = Some(worst.map_or(probability.clone(), |kept: Rational| {
                kept.min(probability.clone())
            }));
        }
        Ok(worst.unwrap_or_else(|| Rational::from_integer(Integer::zero())))
    }

    #[implements(
        "FSpec-FR-808-AC-1",
        "FSpec-FR-808-AC-2",
        "FSpec-FR-808-AC-3",
        "FSpec-FR-809-AC-1",
        "FSpec-FR-809-AC-2"
    )]
    #[implements("FR-1036-AC-2", "FSpec-FR-322-AC-467")]
    fn build_plan(
        &self,
        view: &PlanView<'_>,
        first: usize,
        elapsed_endpoint: Option<Rational>,
    ) -> Option<Value> {
        let shape = self.plan.shape();
        let states = view
            .states
            .iter()
            .map(|state| self.state_value(state))
            .collect::<Option<Vec<_>>>()?;
        let mut steps = Vec::with_capacity(view.steps.len());
        for (position, step) in view.steps.iter().enumerate() {
            let next_position = position.checked_add(1)?;
            let step_index = first.checked_add(position)?;
            steps.push(self.step_value(
                step,
                step_index,
                states.get(position)?.clone(),
                states.get(next_position)?.clone(),
            )?);
        }
        let steps = from_admitted(
            CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Composite(shape.step().clone()),
                None,
            ),
            steps,
        );
        let length = Value::Integer(Integer::from(i64::try_from(view.steps.len()).ok()?));
        let mut fields = vec![
            FieldValue::Present(length),
            FieldValue::Present(states.last()?.clone()),
            FieldValue::Present(states.first()?.clone()),
            FieldValue::Present(steps),
        ];
        if let Some(time_source) = self.time_source {
            let elapsed = match elapsed_endpoint {
                Some(endpoint) => endpoint,
                None => self.elapsed(view)?,
            };
            fields.push(FieldValue::Present(Value::Quantity(
                filament_exact::Quantity::new(
                    elapsed,
                    filament_exact::UnitId::declared(time_source.unit_node().clone()),
                ),
            )));
        }
        if self.has_probability {
            fields.push(FieldValue::Present(Value::Rational(
                view.probability
                    .cloned()
                    .unwrap_or_else(|| Rational::from_integer(Integer::one())),
            )));
        }
        Some(from_admitted_slots(
            shape.plan().clone(),
            fields.into_boxed_slice(),
        ))
    }

    /// Exact elapsed time of a timed plan (FSpec FR-808).
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn elapsed(&self, view: &PlanView<'_>) -> Option<Rational> {
        let time_source = self.time_source?;
        view.steps
            .iter()
            .try_fold(Rational::from_integer(Integer::zero()), |sum, step| {
                let duration = match time_source.source() {
                    filament_checked::model::temporal::TimeSourceKind::Dense => {
                        step.delay().clone()
                    }
                    filament_checked::model::temporal::TimeSourceKind::Tick { .. } => {
                        self.timed.as_ref()?.tick_of(step.invocation().operation())
                    }
                };
                Some(sum.add(&duration))
            })
    }

    #[implements(
        "FSpec-FR-808-AC-1",
        "FSpec-FR-808-AC-2",
        "FSpec-FR-808-AC-3",
        "FSpec-FR-809-AC-1",
        "FSpec-FR-809-AC-2"
    )]
    fn step_value(
        &self,
        step: &PlanStep,
        index: usize,
        before: Value,
        after: Value,
    ) -> Option<Value> {
        let shape = self.plan.shape();
        let operation = self.operation(step)?;
        let (native_receiver, native_arguments) = self.invocation_values(step)?;
        let (rank, variant) = self
            .operation_enum
            .variants()
            .enumerate()
            .find(|(_, variant)| variant.case() == operation.name())?;
        let rank = u32::try_from(rank).ok()?;
        let carried = shape.argument_fields();
        let operation_index = self.operations.get(step.operation()).copied()?;
        let random_parameters = self.random_parameters.get(operation_index)?;
        let slots = carried
            .iter()
            .map(|(name, _)| {
                match operation
                    .parameters()
                    .iter()
                    .position(|(parameter, _)| parameter == name)
                {
                    Some(position) if random_parameters.contains(&position) => {
                        Some(FieldValue::Absent)
                    }
                    Some(position) => {
                        Some(FieldValue::Present(native_arguments.get(position)?.clone()))
                    }
                    None => Some(FieldValue::Absent),
                }
            })
            .collect::<Option<Vec<_>>>()?;
        let arguments = from_admitted_slots(shape.arguments().clone(), slots.into_boxed_slice());
        let receiver = if shape.receiver_type().is_some() {
            let reference = native_receiver;
            if !self.types.conforms(
                reference.object_type().clone(),
                operation.declaring().clone(),
            ) {
                return None;
            }
            let value = Value::Reference(reference.clone());
            let handle = shape.receiver_union()?;
            let (_, case) = shape
                .receiver_cases()
                .iter()
                .find(|(ty, _)| ty == operation.declaring())?;
            let CompositeShape::Union(members) = self.types.composite(handle.clone())?.shape()
            else {
                return None;
            };
            let member = members
                .iter()
                .find(|member| member.identifier() == case.as_str())?
                .member()?
                .clone();
            Some(UnionValue::from_admitted(member, vec![value]))
        } else {
            if step.receiver().is_some() {
                return None;
            }
            None
        };
        let mut step_slots = vec![
            FieldValue::Present(Value::Integer(Integer::from(i64::try_from(index).ok()?))),
            FieldValue::Present(Value::Enum(EnumMember::new(variant.clone(), rank))),
            step.outcome_ordinal()
                .map_or(FieldValue::Absent, |ordinal| {
                    FieldValue::Present(Value::Integer(Integer::from(ordinal)))
                }),
            FieldValue::Present(arguments),
            FieldValue::Present(before),
            FieldValue::Present(after),
        ];
        if let Some(receiver) = receiver {
            step_slots.insert(2, FieldValue::Present(receiver));
        }
        if let Some(time_source) = self.time_source {
            step_slots.push(FieldValue::Present(Value::Quantity(
                filament_exact::Quantity::new(
                    step.delay().clone(),
                    filament_exact::UnitId::declared(time_source.unit_node().clone()),
                ),
            )));
        }
        Some(from_admitted_slots(
            shape.step().clone(),
            step_slots.into_boxed_slice(),
        ))
    }

    /// A state as the plan value's state record: each population's objects,
    /// then the attributes of the grammar's object, read when the state has
    /// exactly one.
    fn state_value(&self, state: &ModelSimState) -> Option<Value> {
        let shape = self.plan.shape();
        let types = self.types;
        let declaration = types.composite(shape.state().clone())?;
        let CompositeShape::Record(fields) = declaration.shape() else {
            return None;
        };
        let mut grammar_objects = Vec::new();
        for objects in state.state().populations.values() {
            for object in objects.values() {
                let identity = self.system.type_identity(&object.type_identity)?;
                if types.conforms(identity, shape.grammar().clone()) {
                    grammar_objects.push(object);
                }
            }
        }
        let own = match grammar_objects.as_slice() {
            [object] => Some(*object),
            _ => None,
        };
        let mut slots = Vec::with_capacity(fields.len());
        for field in fields {
            let population = shape
                .populations()
                .iter()
                .find(|population| population.field() == field.name());
            let slot = match population {
                Some(population) => {
                    let record = shape.objects().get(population.object())?;
                    let elements = state
                        .state()
                        .populations
                        .get(population.key())
                        .map(|objects| {
                            objects
                                .values()
                                .map(|object| self.object_value(object, record))
                                .collect::<Option<Vec<_>>>()
                        })
                        .unwrap_or_else(|| Some(Vec::new()))?;
                    FieldValue::Present(from_admitted(
                        CollectionType::new(
                            CollectionKind::Sequence,
                            ValueType::Composite(record.clone()),
                            None,
                        ),
                        elements,
                    ))
                }
                None => own
                    .and_then(|object| self.attribute(object, field.name()))
                    .map_or(FieldValue::Absent, FieldValue::Present),
            };
            slots.push(slot);
        }
        Some(from_admitted_slots(
            shape.state().clone(),
            slots.into_boxed_slice(),
        ))
    }

    fn object_value(
        &self,
        object: &StateObject,
        record: &filament_exact::NodeKey,
    ) -> Option<Value> {
        let declaration = self.types.composite(record.clone())?;
        let CompositeShape::Record(fields) = declaration.shape() else {
            return None;
        };
        let slots = fields
            .iter()
            .map(|field| {
                self.attribute(object, field.name())
                    .map_or(FieldValue::Absent, FieldValue::Present)
            })
            .collect::<Vec<_>>();
        Some(from_admitted_slots(
            record.clone(),
            slots.into_boxed_slice(),
        ))
    }

    /// The value `object` holds for its attribute `name`.
    fn attribute(&self, object: &StateObject, name: &str) -> Option<Value> {
        let declared = self.system.fields_of(&object.type_identity)?;
        let field = declared.iter().find(|field| field.name == name)?;
        object.fields.get(&field.key).cloned()
    }

    fn evaluation_stop(&self, counter: &'static str, value: u64) -> RuleStop {
        match self.system.plan_cancel_cause() {
            Some(cause) => RuleStop::Cancelled(cause),
            None => RuleStop::Accounting { counter, value },
        }
    }

    /// Literal and implicit objective values can return without a charge.
    /// Observe the shared meter's cancellation without consuming its budget.
    fn poll_cancellation(&self) -> Result<(), RuleStop> {
        match self
            .system
            .evaluation_meter()
            .cancel()
            .and_then(filament_exact::Cancel::cause)
        {
            Some(cause) => Err(RuleStop::Cancelled(cause)),
            None => Ok(()),
        }
    }

    #[implements("FR-063-AC-1")]
    #[implements("FSpec-FR-802-AC-7", "FR-1011-AC-2")]
    fn evaluate_node(&mut self, node: T::Node, plan: Value) -> Result<Evaluated, RuleStop> {
        self.poll_cancellation()?;
        let slots = self.synthesis.frame_slots(node).ok_or_else(|| {
            self.fault
                .get_or_insert_with(|| "a plan expression frame extent is invalid".to_owned());
            RuleStop::Cancelled(filament_exact::CancelCause::Requested)
        })?;
        let mut frame = Vec::new();
        self.policy_capacity(&mut frame, slots)?;
        frame.resize(slots, None);
        let Some(slot) = frame.get_mut(self.synthesis.candidate_slot()) else {
            self.fault
                .get_or_insert_with(|| "a plan expression candidate slot is invalid".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        *slot = Some(plan);
        let evaluation = self.synthesis.evaluate(
            &self.context,
            node,
            frame,
            &mut self.system.evaluation_meter(),
        );
        match evaluation {
            Ok(evaluation) => match evaluation.outcome {
                #[cfg(seam_probe)]
                filament_eval::FamilyOutcome::__SeamProbe => Ok(Evaluated::Undefined),
                filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
                    Ok(Evaluated::Value(value))
                }
                filament_eval::FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
                    Err(self.evaluation_stop(incomplete.limit_kind.as_str(), incomplete.limit))
                }
                filament_eval::FamilyOutcome::Evaluated(Outcome::Undefined(_)) => {
                    Ok(Evaluated::Undefined)
                }
                filament_eval::FamilyOutcome::Evaluated(Outcome::Refused(_)) => {
                    self.fault.get_or_insert_with(|| {
                        "a checked plan expression refused evaluation".to_owned()
                    });
                    Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                }
                filament_eval::FamilyOutcome::FamilyEvaluated(
                    filament_eval::FamilyResult::Undefined(_),
                ) => Ok(Evaluated::Undefined),
                filament_eval::FamilyOutcome::FamilyEvaluated(
                    filament_eval::FamilyResult::Incomplete(cause),
                ) => Err(RuleStop::FamilyIncomplete(Box::new(
                    fsl_eval::semantic_incomplete::snapshot(cause),
                ))),
                filament_eval::FamilyOutcome::FamilyEvaluated(
                    filament_eval::FamilyResult::Refused(_),
                ) => {
                    self.fault.get_or_insert_with(|| "a checked plan expression returned a family-owned result unsupported by this adapter".to_owned());
                    Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                }
            },
            Err(fault) => Err(RuleStop::Fault(fault)),
        }
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    #[implements("FR-259-AC-7")]
    fn policy_stop(&self, error: PolicyStateError) -> RuleStop {
        match error {
            PolicyStateError::NativeCopy(original) => RuleStop::NativeCopy(original),
            PolicyStateError::Invalid => RuleStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "plan-policy", "the-original-policy-representation-is-valid",
                ),
            ),
            PolicyStateError::IdentityLimit { value } => RuleStop::IdentityLimit { value },
            PolicyStateError::Cancelled(cause) => RuleStop::Cancelled(cause),
            PolicyStateError::NativeKey(fsl_eval::simulation::model::ModelKeyError::Cancelled(
                cause,
            )) => RuleStop::Cancelled(cause),
            PolicyStateError::NativeKey(fsl_eval::simulation::model::ModelKeyError::Encoding(
                original @ fsl_foundation::diagnostic::EncodingRefusal::Limit(_),
            )) => RuleStop::Temporal(fsl_eval::temporal::TemporalRefusal::Encoding(original)),
            PolicyStateError::NativeKey(fsl_eval::simulation::model::ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
            ))
            | PolicyStateError::NativeKey(fsl_eval::simulation::model::ModelKeyError::Origins(
                fsl_semantics::model::object_environment::ReferenceOriginProjectionError::Allocation {
                    requested,
                },
            ))
            | PolicyStateError::Encoding(filament_canonical::Error::Allocation { requested }) => {
                let stop = fsl_eval::simulation::ExpansionStop::allocation(requested);
                RuleStop::NativeConstruction(stop)
            }
            other => RuleStop::NativePolicy(other),
        }
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn policy_charge(&self, charge: filament_exact::Charge) -> Result<(), RuleStop> {
        let mut meter = self.system.evaluation_meter();
        if let Some(cause) = meter.cancel().and_then(filament_exact::Cancel::cause) {
            return Err(RuleStop::Cancelled(cause));
        }
        meter.charge(charge).map_err(|incomplete| {
            match meter.cancel().and_then(filament_exact::Cancel::cause) {
                Some(cause) => RuleStop::Cancelled(cause),
                None => self.policy_stop(PolicyStateError::Accounting(incomplete)),
            }
        })?;
        if let Some(cause) = meter.cancel().and_then(filament_exact::Cancel::cause) {
            return Err(RuleStop::Cancelled(cause));
        }
        Ok(())
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn policy_capacity<V>(&mut self, values: &mut Vec<V>, extra: usize) -> Result<(), RuleStop> {
        let grown = {
            let mut meter = self.system.evaluation_meter();
            fsl_eval::automaton::grow_policy_storage(values, extra, &mut meter)
        };
        grown.map_err(|error| self.policy_stop(error))
    }

    fn compiled_policy(&mut self, index: usize) -> Result<StepPolicy, RuleStop> {
        while self.policy_cache.len() <= index {
            let policy = self
                .policies
                .get(self.policy_cache.len())
                .and_then(|node| StepPolicy::new(node.clause()))
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            let mut cache = std::mem::take(&mut self.policy_cache);
            self.policy_capacity(&mut cache, 1)?;
            cache.push(policy);
            self.policy_cache = cache;
        }
        self.policy_cache
            .get(index)
            .copied()
            .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
    }

    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    fn prepared_policy_letters(
        &mut self,
        index: usize,
        node: ClauseSource<'a>,
    ) -> Result<PreparedClauseLetters<'a, 'a>, RuleStop> {
        self.policy_charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::ModelCandidate)
                .work(Integer::from(1_i64)),
        )?;
        if let Some(letters) = self.policy_letters.get_mut(index).and_then(Option::take) {
            return Ok(letters);
        }
        let prepared = match self
            .system
            .prepare_plan_clause_letters(node, &mut self.system.evaluation_meter())
        {
            Ok(letters) => letters,
            Err(fsl_eval::simulation::model::LettersPreparationError::Policy(error)) => {
                return Err(self.policy_stop(error));
            }
            Err(fsl_eval::simulation::model::LettersPreparationError::Admission(error)) => {
                return Err(RuleStop::Letters(error));
            }
        };
        while self.policy_letters.len() <= index {
            let mut cache = std::mem::take(&mut self.policy_letters);
            let admitted = self.policy_capacity(&mut cache, 1).and_then(|()| {
                self.policy_charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::ModelCandidate)
                        .work(Integer::from(1_i64)),
                )
            });
            if admitted.is_ok() {
                cache.push(None);
            }
            self.policy_letters = cache;
            admitted?;
        }
        Ok(prepared)
    }

    #[implements("FR-1012-AC-1", "FR-1012-AC-10", "FR-1012-AC-11", "FSpec-FR-803-AC-8")]
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    #[implements("FSpec-FR-370-AC-23")]
    fn canonical_policy(
        &mut self,
        index: usize,
        previous: Option<&[u8]>,
        state: &ModelSimState,
        close: bool,
    ) -> Result<MonitorStep, RuleStop> {
        if self.policy_instances.is_none() {
            let _ = self.has_empty_policy_instance()?;
        }
        let cached = self.policy_instances.take().ok_or_else(|| {
            RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "plan-policy",
                "native-policy-instances-are-prepared",
            ))
        })?;
        let result = (|| {
            let policy = self.compiled_policy(index)?;
            let node = *self
                .policies
                .get(index)
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            let policy_instances = cached
                .get(index)
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            let instances = policy_instances.as_deref().unwrap_or(&[]);
            let compact_monitor = policy.uses_compact_source_monitor();
            let contexts = if compact_monitor {
                None
            } else {
                let (identity, claim, parameter) = node.monitor_context().ok_or_else(|| {
                    RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                        "plan-policy", "monitor-retains-its-actual-claim-and-binder",
                    ))
                })?;
                let mut contexts = Vec::new();
                self.policy_capacity(&mut contexts, instances.len())?;
                contexts.extend(instances.iter().map(|instance| PolicyContext {
                    node: identity,
                    claim,
                    parameter,
                    instance: &instance.key,
                }));
                Some(contexts)
            };
            let before = if let Some(bytes) = previous {
                let admitted = if compact_monitor {
                    policy.admit_source_monitor(
                        instances.len(),
                        bytes,
                        &mut self.system.evaluation_meter(),
                    )
                } else {
                    match contexts.as_deref() {
                        Some(contexts) => {
                            policy.admit(contexts, bytes, &mut self.system.evaluation_meter())
                        }
                        None => {
                            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                        }
                    }
                };
                admitted.map_err(|error| self.policy_stop(error))?
            } else {
                Vec::new()
            };
            let prepared = self.prepared_policy_letters(index, node)?;
            let letters = prepared.reader();
            let result = (|| {
                letters.begin_position(state)?;
                let mut after = Vec::new();
                self.policy_capacity(&mut after, instances.len())?;
                for (position, instance) in instances.iter().enumerate() {
                    let old = before.get(position).copied();
                    let needs_atom = if close {
                        matches!(
                            old,
                            Some(PolicyState::Bounded(
                                fsl_eval::automaton::BoundedState::Open { remaining: 1.. }
                            ))
                        )
                    } else {
                        policy.reads(old)
                    };
                    let holds = if needs_atom {
                        let reading = letters.atom(
                            policy.atom(),
                            instance,
                            state,
                            &mut self.system.evaluation_meter(),
                        );
                        if let Some(original) = letters.take_use_failure() {
                            return Err(RuleStop::NativeUse(
                                fsl_eval::value::TemporalUseFailure::Use(original),
                            ));
                        }
                        if let Some(original) = letters.take_call_failure() {
                            return Err(RuleStop::NativeUse(
                                fsl_eval::value::TemporalUseFailure::Call(original),
                            ));
                        }
                        match reading {
                            Ok(AtomReading::True) => true,
                            Ok(AtomReading::False) => false,
                            Ok(AtomReading::Undefined(_)) => return Ok(MonitorStep::Reject),
                            Err(AtomStop::Incomplete(incomplete)) => {
                                return Err(
                                    self.policy_stop(PolicyStateError::Accounting(incomplete))
                                )
                            }
                            Err(AtomStop::Encoding(original)) => {
                                return Err(RuleStop::Temporal(
                                    fsl_eval::temporal::TemporalRefusal::Encoding(original),
                                ));
                            }
                            Err(AtomStop::FamilyIncomplete(original)) => {
                                return Err(RuleStop::FamilyIncomplete(original));
                            }
                            Err(AtomStop::Refused(original)) => {
                                return Err(RuleStop::NativeEvaluation(original));
                            }
                            Err(AtomStop::Unobservable(original)) => {
                                return Err(RuleStop::NativeConstruction(original));
                            }
                            Err(AtomStop::Fault(original)) => {
                                return Err(RuleStop::Fault(original))
                            }
                        }
                    } else {
                        false
                    };
                    if close {
                        let Some(old) = old else {
                            self.fault.get_or_insert_with(|| {
                                "a closed policy has an initial state".to_owned()
                            });
                            return Ok(MonitorStep::Reject);
                        };
                        if !policy
                            .terminal(old, holds, &mut self.system.evaluation_meter())
                            .map_err(|error| self.policy_stop(error))?
                        {
                            return Ok(MonitorStep::Reject);
                        }
                    } else {
                        let next = policy
                            .advance(old, holds, &mut self.system.evaluation_meter())
                            .map_err(|error| self.policy_stop(error))?;
                        if policy.rejects(next) {
                            return Ok(MonitorStep::Reject);
                        }
                        after.push(next);
                    }
                }
                if close {
                    return Ok(MonitorStep::Continue(Vec::new()));
                }
                let encoded = if compact_monitor {
                    policy.encode_source_monitor(
                        instances.len(),
                        &after,
                        &mut self.system.evaluation_meter(),
                    )
                } else {
                    match contexts.as_deref() {
                        Some(contexts) => {
                            policy.encode(contexts, &after, &mut self.system.evaluation_meter())
                        }
                        None => {
                            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                        }
                    }
                }
                .map_err(|error| self.policy_stop(error))?;
                Ok(MonitorStep::Continue(encoded))
            })();
            drop(letters);
            *self
                .policy_letters
                .get_mut(index)
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))? =
                Some(prepared);
            result
        })();
        self.policy_instances = Some(cached);
        result
    }

    /// The states a policy monitor has read.
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn prefix(&mut self, monitor: &[u8]) -> Result<Vec<ModelSimState>, RuleStop> {
        let prefix = <[u8; 8]>::try_from(monitor).ok().and_then(|id| {
            self.traces
                .get(usize::try_from(u64::from_le_bytes(id)).ok()?)
        });
        let Some(prefix) = prefix else {
            self.fault
                .get_or_insert_with(|| "a policy monitor id is unknown".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        let result = fsl_eval::automaton::copy_policy_trace(
            self.system,
            prefix,
            &mut self.system.evaluation_meter(),
        );
        result.map_err(|error| self.policy_stop(error))
    }

    #[implements("FR-1012-AC-19")]
    fn policy_temporal_stop(&self, stop: RuleStop) -> RuleStop {
        let RuleStop::Temporal(refusal) = stop else {
            return stop;
        };
        match refusal {
            fsl_eval::temporal::TemporalRefusal::Fault(fault) => RuleStop::Fault(fault),
            fsl_eval::temporal::TemporalRefusal::NativeConstruction(outcome) => match *outcome {
                fsl_eval::simulation::model::ClauseOutcome::Incomplete(incomplete) => {
                    self.policy_stop(PolicyStateError::Accounting(incomplete))
                }
                fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(cause) => {
                    RuleStop::FamilyIncomplete(cause)
                }
                other => RuleStop::Temporal(
                    fsl_eval::temporal::TemporalRefusal::NativeConstruction(Box::new(other)),
                ),
            },
            other => RuleStop::Temporal(other),
        }
    }

    #[implements("FR-1012-AC-15", "FR-1012-AC-19", "FR-1011-AC-2")]
    fn history_reading(
        &mut self,
        policy: usize,
        states: &[ModelSimState],
        stamps: &[Rational],
        closed: bool,
    ) -> Result<bool, RuleStop> {
        use fsl_eval::temporal::TemporalOutcome;
        if self.is_dense_policy(policy) {
            return if closed {
                Err(fsl_eval::automaton::AutomatonError::Invariant {
                    invariant: "checker-dense-terminal-policy-uses-independent-schedule-proof",
                }.into())
            } else {
                Ok(true)
            };
        }
        if self.policy_instances.is_none() {
            let _ = self.has_empty_policy_instance()?;
        }
        let cached = self.policy_instances.take().ok_or_else(|| {
            RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "plan-policy",
                "native-policy-instances-are-prepared",
            ))
        })?;
        let result = (|| {
            let node = self.policies.get(policy).copied().ok_or_else(|| {
                RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "plan-policy",
                    "selected-policy-is-admitted",
                ))
            })?;
            let instances = cached
                .get(policy)
                .and_then(Option::as_deref)
                .ok_or_else(|| {
                    RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                        "plan-policy",
                        "selected-policy-has-native-reference-instances",
                    ))
                })?;
            let prepared = self.prepared_policy_letters(policy, node)?;
            let outcome = if node.clause().profile() == TemporalProfile::Timed {
                use crate::certificate::automaton::plan_word::{self, PlanClock};
                let timed = self.timed.as_ref().ok_or(PolicyStateError::Invalid)?;
                let period = timed.tick_period().ok_or(PolicyStateError::Invalid)?;
                let mut counts = Vec::new();
                let mut meter = self.system.evaluation_meter();
                fsl_eval::automaton::grow_policy_storage(&mut counts, stamps.len(), &mut meter)?;
                let mut count = 0u64;
                counts.push(count);
                for pair in stamps.windows(2) {
                    meter.charge(filament_exact::Charge::new(filament_exact::ChargePoint::TemporalVisit))
                        .map_err(PolicyStateError::Accounting)?;
                    count = count.checked_add(u64::from(pair[0] != pair[1])).ok_or(PolicyStateError::Invalid)?;
                    counts.push(count);
                }
                drop(meter);
                plan_word::read(self.system, &prepared, instances, states, PlanClock::Ticks { counts: &counts, period }, closed)
            } else if node.clause().profile() == TemporalProfile::EventPositionFalseExtension
                && crate::certificate::automaton::plan_event_window(node.clause()).is_some() {
                super::event_window::read(&prepared, instances, states, closed, &mut self.system.evaluation_meter())
            } else if node.clause().profile() == TemporalProfile::EventPositionFalseExtension {
                use crate::certificate::automaton::plan_word::{self, PlanClock};
                plan_word::read(self.system, &prepared, instances, states, PlanClock::Positions, closed)
            } else {
                read_prepared_plan_clause::<RuleStop>(&prepared, instances, states, closed, &mut self.system.evaluation_meter())
            };
            if let Some(slot) = self.policy_letters.get_mut(policy) {
                *slot = Some(prepared);
            }
            let outcome = outcome.map_err(|stop| self.policy_temporal_stop(stop))?;
            match outcome {
                TemporalOutcome::Holds => Ok(true),
                TemporalOutcome::Violated { .. } => Ok(false),
                TemporalOutcome::Undefined(_)
                | TemporalOutcome::InsufficientData(_)
                | TemporalOutcome::Pending => Ok(!closed),
                TemporalOutcome::Incomplete(incomplete) => {
                    Err(self.policy_stop(PolicyStateError::Accounting(incomplete)))
                }
                TemporalOutcome::FamilyIncomplete(cause) => Err(RuleStop::FamilyIncomplete(cause)),
                TemporalOutcome::FamilyIncompleteShared(cause) => {
                    Err(RuleStop::SharedFamilyIncomplete(cause))
                }
                other => Err(RuleStop::TemporalOutcome(other)),
            }
        })();
        self.policy_instances = Some(cached);
        result
    }

    /// Policy `policy` after reading `state` following `prefix`: rejected
    /// when every continuation violates the clause (FSpec FR-803), else the
    /// id of the prefix it has now read.
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn advance(
        &mut self,
        policy: usize,
        mut prefix: Vec<ModelSimState>,
        mut stamps: Vec<Rational>,
        state: &ModelSimState,
        elapsed: &Rational,
    ) -> Result<MonitorStep, RuleStop> {
        if self.reads_policy_time(policy) {
            fsl_eval::automaton::append_policy_stamp(self.system, &mut stamps, elapsed, &mut self.system.evaluation_meter())
                .map_err(|error| self.policy_stop(error))?;
        }
        let appended = fsl_eval::automaton::append_policy_state(
            self.system,
            &mut prefix,
            state,
            &mut self.system.evaluation_meter(),
        );
        appended.map_err(|error| self.policy_stop(error))?;
        if !self.history_reading(policy, &prefix, &stamps, false)? {
            return Ok(MonitorStep::Reject);
        }
        let retained = fsl_eval::automaton::retain_policy_trace(
            self.system,
            policy,
            prefix,
            stamps,
            &mut self.traces,
            &mut self.trace_ids,
            &mut self.system.evaluation_meter(),
        );
        retained
            .map(MonitorStep::Continue)
            .map_err(|error| self.policy_stop(error))
    }

    fn reads_policy_time(&self, policy: usize) -> bool {
        !self.is_dense_policy(policy)
            && self.policies.get(policy).is_some_and(|node| node.clause().profile() == TemporalProfile::Timed)
    }

    fn policy_stamps(&self, policy: usize, monitor: &[u8]) -> Result<Vec<Rational>, RuleStop> {
        if !self.reads_policy_time(policy) {
            return Ok(Vec::new());
        }
        fsl_eval::automaton::copy_policy_stamps(self.system, policy, monitor, &self.trace_ids, &mut self.system.evaluation_meter())
            .map_err(|error| self.policy_stop(error))
    }

    #[implements("FSpec-FR-802-AC-7")]
    fn step_cost_value(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<Value>, RuleStop> {
        self.poll_cancellation()?;
        let Some(body) = self.synthesis.objective_node() else {
            return Ok(Some(Value::Integer(Integer::one())));
        };
        let Some(next_index) = index.checked_add(1) else {
            return Ok(None);
        };
        let (Some(states), Some(steps)) = (
            plan.states.get(index..=next_index),
            plan.steps.get(index..=index),
        ) else {
            return Ok(None);
        };
        let one = PlanView {
            states,
            steps,
            scenarios: &[],
            probability: None,
        };
        if !self.readable(self.objective_reads_final_attributes, &one) {
            return Ok(None);
        }
        let Some(value) = self.plan_value(&one, index) else {
            return Ok(None);
        };
        Ok(
            match self.evaluate_node(plan_nodes::step_sum_node(body), value)? {
                Evaluated::Value(value) => Some(value),
                Evaluated::Undefined => None,
            },
        )
    }

    /// The exact value of an objective evaluation.
    fn exact(value: &Value) -> Option<Rational> {
        match value {
            Value::Integer(value) => Some(Rational::from_integer(value.clone())),
            Value::Rational(value) => Some(value.clone()),
            Value::Decimal(value) => Some(value.representation().to_rational()),
            Value::Quantity(value) => Some(value.magnitude().clone()),
            Value::Float(value) if !value.is_nan() => Some(Rational::from_integer(Integer::from(
                value.total_order_key(),
            ))),
            _ => None,
        }
    }

    fn invocation_values<'s>(
        &self,
        step: &'s PlanStep,
    ) -> Option<(&'s filament_exact::ObjectReference, &'s [Value])> {
        let operation = self.operation(step)?;
        let (receiver, arguments) = step.native_values()?;
        let types = self.types;
        if !types.conforms(
            receiver.object_type().clone(),
            operation.declaring().clone(),
        ) || arguments.len() != operation.parameters().len()
            || !operation
                .parameters()
                .iter()
                .zip(arguments)
                .all(|((_, declared), value)| match (declared, value) {
                    (ValueType::Reference(target), Value::Reference(reference)) => {
                        types.conforms(reference.object_type().clone(), target.clone())
                    }
                    _ => declared.admits(value),
                })
        {
            return None;
        }
        Some((receiver, arguments))
    }

    /// The state-attribute reads need exactly one object of the grammar's
    /// type in the state they read; without one, the evaluation is undefined.
    fn readable(&self, reads_attributes: bool, view: &PlanView<'_>) -> bool {
        if !reads_attributes {
            return true;
        }
        let types = self.types;
        let grammar = self.plan.shape().grammar().clone();
        view.states.iter().all(|state| {
            let count = state
                .state()
                .populations
                .values()
                .flat_map(|objects| objects.values())
                .filter(|object| {
                    self.system
                        .type_identity(&object.type_identity)
                        .is_some_and(|identity| types.conforms(identity, grammar.clone()))
                })
                .count();
            count == 1
        })
    }
}

#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn delay_grid_scale(model: &CheckedTimedModel) -> BigInt {
    let mut scale = BigInt::one();
    let mut parts = Vec::new();
    for guard in model.guards() {
        parts.extend(guard.parts());
    }
    while let Some(part) = parts.pop() {
        for constraint in part.clocks() {
            scale = scale.lcm(constraint.bound().denominator().as_big());
        }
        for family in part.families() {
            parts.extend(family.parts());
        }
    }
    for invariant in model.invariants() {
        for constraint in invariant.bounds() {
            scale = scale.lcm(constraint.bound().denominator().as_big());
        }
    }
    for resets in model.resets() {
        for reset in resets.resets() {
            scale = scale.lcm(reset.value().denominator().as_big());
        }
    }
    scale
}

#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn least_delay(
    guard: &[fsl_eval::simulation::model::PlaceConstraint],
    invariants: &[fsl_eval::simulation::model::PlaceConstraint],
    clocks: &fsl_eval::simulation::model::ClockValuation,
    grid_scale: &BigInt,
) -> Option<(Rational, Rational, bool)> {
    let zero = Rational::from_integer(Integer::zero());
    let mut lower = (zero.clone(), true);
    let mut upper: Option<(Rational, bool)> = None;
    let mut equal: Option<Rational> = None;
    for constraint in guard.iter().chain(invariants) {
        let clock = clocks.get(constraint.place())?;
        let delay = constraint.bound().sub(clock);
        match constraint.op() {
            ClockOp::Greater => update_lower(&mut lower, delay, false),
            ClockOp::GreaterOrEqual => update_lower(&mut lower, delay, true),
            ClockOp::Less => update_upper(&mut upper, delay, false),
            ClockOp::LessOrEqual => update_upper(&mut upper, delay, true),
            ClockOp::Equal => match &equal {
                Some(previous) if previous != &delay => return None,
                Some(_) => {}
                None => equal = Some(delay),
            },
        }
    }
    if lower.0 < zero {
        lower = (zero.clone(), true);
    }
    let (candidate, infimum, attained) = if let Some(equal) = equal {
        if equal < zero {
            return None;
        }
        (equal.clone(), equal, true)
    } else if lower.1 {
        (lower.0.clone(), lower.0.clone(), true)
    } else {
        let denominator = std::ops::Mul::mul(grid_scale, BigInt::from(2_i32));
        let midpoint = Rational::new(Integer::from(1_i64), Integer::from_big(denominator)).ok()?;
        (lower.0.add(&midpoint), lower.0.clone(), false)
    };
    if candidate < lower.0 || (candidate == lower.0 && !lower.1) {
        return None;
    }
    if upper
        .as_ref()
        .is_some_and(|(bound, closed)| candidate > *bound || (candidate == *bound && !closed))
    {
        return None;
    }
    Some((candidate, infimum, attained))
}

#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn update_lower(lower: &mut (Rational, bool), value: Rational, closed: bool) {
    if value > lower.0 {
        *lower = (value, closed);
    } else if value == lower.0 {
        lower.1 &= closed;
    }
}

#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn update_upper(upper: &mut Option<(Rational, bool)>, value: Rational, closed: bool) {
    match upper {
        Some((bound, is_closed)) if value < *bound => *upper = Some((value, closed)),
        Some((bound, is_closed)) if value == *bound => *is_closed &= closed,
        None => *upper = Some((value, closed)),
        _ => {}
    }
}

impl<'a, T: PlanTerms<'a>> PlanRules for CheckedPlanReader<'a, T> {
    fn has_fixed_word_policy(&self) -> bool {
        self.policies.iter().enumerate().any(|(policy, node)| {
            self.reads_policy_time(policy)
                || (node.clause().profile() == TemporalProfile::EventPositionFalseExtension
                    && crate::certificate::automaton::plan_event_window(node.clause()).is_none())
        })
    }

    fn dense_policy_bounds(&self) -> impl Iterator<Item = &Rational> {
        use filament_checked::model::temporal::{CheckedInterval, FormulaNode};
        self.policies.iter().flat_map(|node| {
            node.clause().formula().nodes().iter().filter_map(|node| {
                match node {
                    FormulaNode::Unary { interval: Some(CheckedInterval::Timed(interval)), .. }
                    | FormulaNode::Binary { interval: Some(CheckedInterval::Timed(interval)), .. } => Some(interval),
                    _ => None,
                }
            }).flat_map(|interval| std::iter::once(interval.lower()).chain(interval.upper()))
        })
    }

    fn is_dense_policy(&self, policy: usize) -> bool {
        self.dense_timed_system().is_some()
            && self.policies.get(policy).is_some_and(|node| node.clause().profile() == TemporalProfile::Timed)
    }

    fn dense_policy_quiescent(&self, states: &[&ModelSimState]) -> Result<bool, RuleStop> {
        let timed = self.dense_timed_system().ok_or(PolicyStateError::Invalid)?;
        let last = states.last().copied().ok_or(PolicyStateError::Invalid)?;
        fsl_eval::automaton::policy_plan_quiescence(timed, last)?
            .map_err(RuleStop::NativeTimed)
    }

    fn dense_policy_instances(&mut self, policy: usize) -> Result<usize, RuleStop> {
        if self.policy_instances.is_none() {
            let _ = self.has_empty_policy_instance()?;
        }
        self.policy_instances.as_ref().and_then(|instances| instances.get(policy))
            .and_then(Option::as_ref).map(Vec::len)
            .ok_or_else(|| self.policy_stop(PolicyStateError::Invalid))
    }

    fn dense_policy_bad(
        &mut self,
        owner: &mut super::timed_regions::PlanZones<'_, '_>,
        policy: usize,
        instance: usize,
        states: &[&ModelSimState],
        cell: &crate::certificate::zone::Zone<Integer>,
        prefix: bool,
    ) -> Result<Vec<crate::certificate::zone::Zone<Integer>>, RuleStop> {
        let cached = self.policy_instances.take().ok_or(PolicyStateError::Invalid)?;
        let result = (|| {
            let instance = cached.get(policy).and_then(Option::as_ref).and_then(|over| over.get(instance))
                .ok_or(PolicyStateError::Invalid)?;
            let node = self.policies.get(policy).copied().ok_or(PolicyStateError::Invalid)?;
            let prepared = self.prepared_policy_letters(policy, node)?;
            let result = crate::certificate::automaton::dense_plan::bad_schedules(owner, &prepared, instance, states, cell, prefix);
            self.policy_letters[policy] = Some(prepared);
            result
        })();
        self.policy_instances = Some(cached);
        match result {
            Err(RuleStop::TemporalOutcome(fsl_eval::temporal::TemporalOutcome::Undefined(_))) if prefix => Ok(Vec::new()),
            result => result.map_err(|stop| self.policy_temporal_stop(stop)),
        }
    }

    fn dense_timed_system(&self) -> Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>> {
        CheckedPlanReader::dense_timed_system(self)
    }

    fn timed_goal_bounds(&self) -> Result<Vec<(bool, Rational)>, RuleStop> {
        CheckedPlanReader::timed_goal_bounds(self)
    }

    fn minimizes_elapsed(&self) -> bool {
        self.elapsed_minimum
    }

    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    fn objective_at_elapsed(
        &mut self,
        plan: &PlanView<'_>,
        endpoint: &Rational,
    ) -> Result<Rational, RuleStop> {
        self.poll_cancellation()?;
        let elapsed = fsl_eval::automaton::copy_policy_delay(
            self.system, endpoint, &mut self.system.evaluation_meter(),
        ).map_err(|stop| self.policy_stop(stop))?;
        if let Some((original, input)) = self.synthesis.objective_node().zip(
            self.build_plan(plan, 0, Some(elapsed)),
        ) {
            if let Evaluated::Value(Value::Quantity(value)) = self.evaluate_node(original, input)? {
                return fsl_eval::automaton::copy_policy_delay(
                    self.system, value.magnitude(), &mut self.system.evaluation_meter(),
                ).map_err(|stop| self.policy_stop(stop));
            }
        }
        Err(fsl_eval::automaton::AutomatonError::Invariant {
            invariant: "admitted-elapsed-affine-objective-has-an-exact-endpoint",
        }.into())
    }
    type StepKey = (
        Option<Rational>,
        usize,
        Option<filament_exact::ObjectReference>,
        Vec<ArgumentKey>,
    );

    fn direction(&self) -> Direction {
        self.direction
    }

    #[implements("FR-1012-AC-20")]
    fn step_key(&mut self, step: &PlanStep) -> Result<Self::StepKey, RuleStop> {
        let delay = if self.timed.is_some() {
            let copied = fsl_eval::automaton::copy_policy_delay(
                self.system,
                step.delay(),
                &mut self.system.evaluation_meter(),
            );
            Some(copied.map_err(|error| self.policy_stop(error))?)
        } else {
            None
        };
        let operation = self.operations.get(step.operation()).copied();
        let values = match step.scheduled_identity() {
            Some(identity) => Some((&identity.receiver, identity.arguments.as_slice())),
            None => self.invocation_values(step),
        };
        let key = operation
            .zip(values)
            .and_then(|(operation, (receiver, arguments))| {
                Some((
                    delay,
                    operation,
                    Some(receiver.clone()),
                    arguments
                        .iter()
                        .map(ArgumentKey::of)
                        .collect::<Option<Vec<_>>>()?,
                ))
            });
        key.ok_or_else(|| {
            self.fault.get_or_insert_with(|| {
                "a native plan step has no admitted typed invocation values".to_owned()
            });
            RuleStop::Cancelled(filament_exact::CancelCause::Requested)
        })
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-262-AC-14")]
    fn prepare_step(
        &mut self,
        prefix: &PlanView<'_>,
        step: &PlanStep,
        post: &ModelSimState,
    ) -> Result<Option<PlanStep>, RuleStop> {
        if self.timed.is_none() {
            return Ok(Some(step.clone()));
        }
        let Some(source) = self.time_source else {
            self.fault
                .get_or_insert_with(|| "a timed subject has no plan time source".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        let timed = match source.source() {
            filament_checked::model::temporal::TimeSourceKind::Tick { .. } => {
                let Some(timed) = self.timed.as_ref() else {
                    self.fault.get_or_insert_with(|| {
                        "a timed plan has no resolved timed source".to_owned()
                    });
                    return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
                };
                let elapsed = fsl_eval::automaton::policy_tick_duration(
                    timed,
                    step.invocation().operation(),
                    &mut self.system.evaluation_meter(),
                );
                let elapsed = elapsed.map_err(|error| self.policy_stop(error))?;
                Some((Rational::from_integer(Integer::zero()), elapsed, true))
            }
            filament_checked::model::temporal::TimeSourceKind::Dense => {
                if self.dense_timed_system().is_some() {
                    return Ok(Some(step.clone()));
                }
                let frontier = self.timed_frontier_of_prefix(prefix)?;
                if frontier.is_empty() {
                    self.fault
                        .get_or_insert_with(|| "a timed plan prefix cannot be replayed".to_owned());
                    return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
                }
                let mut best = None;
                for current in &frontier {
                    if let Some(candidate) = self.dense_delay(current, step, post)? {
                        if best.as_ref().is_none_or(|kept: &(Rational, Rational, bool)| {
                            candidate.0 < kept.0
                        }) {
                            best = Some(candidate);
                        }
                    }
                }
                best
            }
        };
        Ok(timed.map(|(delay, infimum, attained)| {
            step.clone().with_timed_objective(delay, infimum, attained)
        }))
    }

    fn native_operations(&self) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        Some(self.native_operations.clone())
    }

    fn native_timed_guards(
        &self,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>> {
        self.native_timed_guards.clone()
    }

    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn probabilistic(&self) -> bool {
        self.has_probability
    }

    fn policy_states(&mut self) -> Result<Vec<Vec<u8>>, RuleStop> {
        let mut states = Vec::new();
        if self.positive_policies {
            self.policy_capacity(&mut states, self.policies.len())?;
        } else {
            states.reserve_exact(self.policies.len());
        }
        Ok(states)
    }

    fn compare_policy_states(
        &mut self,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
    ) -> Result<std::cmp::Ordering, RuleStop> {
        if !self.positive_policies || self.policies.is_empty() {
            return Ok(left.cmp(right));
        }
        StepPolicy::compare_states(left, right, &mut self.system.evaluation_meter())
            .map_err(|error| self.policy_stop(error))
    }

    fn policy_count(&self) -> usize {
        self.policies.len()
    }

    #[implements("FR-1012-AC-11")]
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn has_empty_policy_instance(&mut self) -> Result<bool, RuleStop> {
        if let Some(instances) = &self.policy_instances {
            return Ok(instances
                .iter()
                .any(|instances| instances.as_ref().is_some_and(|items| items.is_empty())));
        }

        let mut policy_instances = Vec::new();
        let mut has_empty = false;
        for index in 0..self.policies.len() {
            let Some(policy) = self.policies.get(index).copied() else {
                return Err(RuleStop::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "plan-policy",
                        "selected-policy-is-admitted",
                    ),
                ));
            };
            if self.is_dense_policy(index) {
                let timed = self.dense_timed_system().ok_or(PolicyStateError::Invalid)?;
                let cancel = self.system.plan_cancel_handle().unwrap_or_default();
                let scale = fsl_eval::automaton::plan_clock_scale(timed, self.dense_policy_bounds())?;
                let mut owner = super::timed_regions::PlanZones {
                    system: self.system, cancel: &cancel, scale: &scale, cut: 0,
                };
                crate::certificate::automaton::dense_plan::validate(policy.clause(), &mut owner)?;
            } else if policy.clause().profile() == TemporalProfile::Timed {
                crate::certificate::automaton::plan_word::validate_ticks(
                    policy.clause(),
                    &mut self.system.evaluation_meter(),
                )?;
            }
            let over = &policy.clause().over().1;
            let instances = if matches!(over, ValueType::Reference(_)) {
                let instances = self
                    .system
                    .instances_with_meter(over, &mut self.system.evaluation_meter())
                    .map_err(|error| self.policy_stop(error))?;
                has_empty |= instances.is_empty();
                Some(instances)
            } else {
                None
            };
            self.policy_capacity(&mut policy_instances, 1)?;
            policy_instances.push(instances);
        }
        self.policy_instances = Some(policy_instances);
        Ok(has_empty)
    }

    #[implements(
        "FSpec-FR-803-AC-1",
        "FSpec-FR-803-AC-2",
        "FSpec-FR-803-AC-3",
        "FSpec-FR-803-AC-8"
    )]
    fn policy_start(
        &mut self,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        if self.canonical_policies {
            if let Some(letters) = self.policy_letters.get_mut(policy) {
                *letters = None;
            }
            self.canonical_policy(policy, None, state, false)
        } else {
            self.advance(policy, Vec::new(), Vec::new(), state, &Rational::from_integer(Integer::zero()))
        }
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
    fn policy_elapsed<'step>(
        &mut self,
        policy: usize,
        step: &'step PlanStep,
    ) -> Result<Cow<'step, Rational>, RuleStop> {
        let reads_time = self
            .policies
            .get(policy)
            .is_some_and(|node| node.clause().profile() == TemporalProfile::Timed);
        if !reads_time
            || !matches!(
                self.time_source.map(|source| source.source()),
                Some(filament_checked::model::temporal::TimeSourceKind::Tick { .. })
            )
        {
            return Ok(Cow::Borrowed(step.delay()));
        }
        let timed = self.timed.as_ref().ok_or_else(|| {
            RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "plan-policy",
                "timed-policy-retains-original-time-source",
            ))
        })?;
        let elapsed = fsl_eval::automaton::policy_tick_duration(
            timed,
            step.invocation().operation(),
            &mut self.system.evaluation_meter(),
        );
        elapsed
            .map(Cow::Owned)
            .map_err(|error| self.policy_stop(error))
    }

    #[implements(
        "FSpec-FR-803-AC-1",
        "FSpec-FR-803-AC-2",
        "FSpec-FR-803-AC-3",
        "FSpec-FR-803-AC-8"
    )]
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-1")]
    fn policy_advance(
        &mut self,
        policy: usize,
        monitor: &[u8],
        elapsed: &Rational,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        if self.canonical_policies {
            return self.canonical_policy(policy, Some(monitor), state, false);
        }
        let prefix = self.prefix(monitor)?;
        let stamps = self.policy_stamps(policy, monitor)?;
        self.advance(policy, prefix, stamps, state, elapsed)
    }

    #[implements(
        "FSpec-FR-803-AC-2",
        "FSpec-FR-803-AC-3",
        "FSpec-FR-803-AC-5",
        "FSpec-FR-803-AC-8"
    )]
    #[implements("FR-1012-AC-15")]
    fn policy_accepts(
        &mut self,
        policy: usize,
        monitor: &[u8],
        plan: &PlanView<'_>,
        last: &ModelSimState,
    ) -> Result<bool, RuleStop> {
        if self.canonical_policies {
            return Ok(matches!(
                self.canonical_policy(policy, Some(monitor), last, true)?,
                MonitorStep::Continue(_)
            ));
        }
        let states = self.prefix(monitor)?;
        if plan.steps.len().checked_add(1) != Some(states.len()) {
            return Err(RuleStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "plan-policy",
                    "the-policy-history-matches-the-original-completed-plan",
                ),
            ));
        }
        let stamps = self.policy_stamps(policy, monitor)?;
        if self.reads_policy_time(policy) {
            let timed = self.timed.as_ref().ok_or(PolicyStateError::Invalid)?;
            let original_last = states.last().ok_or(PolicyStateError::Invalid)?;
            if !fsl_eval::automaton::policy_plan_quiescence(timed, original_last)
                .map_err(|error| self.policy_stop(error))?.map_err(RuleStop::NativeTimed)? {
                return Ok(false);
            }
        }
        self.history_reading(policy, &states, &stamps, true)
    }

    fn goal(&mut self, plan: &PlanView<'_>) -> Result<bool, RuleStop> {
        let probability = self.goal_probability(plan)?;
        if self.objective_reads_probability {
            Ok(probability > Rational::from_integer(Integer::zero()))
        } else {
            Ok(probability == Rational::from_integer(Integer::one()))
        }
    }

    fn step_cost(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<Rational>, RuleStop> {
        Ok(self
            .step_cost_value(plan, index)?
            .as_ref()
            .and_then(Self::exact))
    }

    fn step_cost_typed(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<StepTotal>, RuleStop> {
        Ok(self.step_cost_value(plan, index)?.and_then(|value| {
            Self::exact(&value).map(|exact| StepTotal {
                value: exact,
                carried: Some(value),
            })
        }))
    }

    #[implements("FSpec-FR-802-AC-7")]
    fn extend_step_sum(
        &mut self,
        plan: &PlanView<'_>,
        total: &StepTotal,
        cost: &StepTotal,
    ) -> Result<Option<StepTotal>, RuleStop> {
        use fsl_eval::value::collections::{self, ValueCollectionHalt as Halt};
        let Some(index) = plan.steps.len().checked_sub(1) else {
            return Ok(None);
        };
        let Some(summand) = cost.carried.clone() else {
            self.fault
                .get_or_insert_with(|| "an exact step cost lost its admitted payload".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        if index > 0 && total.carried.is_none() {
            self.fault
                .get_or_insert_with(|| "a typed step total lost its admitted payload".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        }
        let value_type = self
            .synthesis
            .objective_node()
            .map(|body| plan_nodes::step_sum_node(body).value_type().clone())
            .unwrap_or(ValueType::Integer);
        let added = collections::sum_exact(
            &value_type,
            total.carried.clone(),
            summand,
            &mut self.system.evaluation_meter(),
        );
        let retained = match added {
            Some(Ok((value, _loss))) => {
                collections::retain_accumulator(value, &mut self.system.evaluation_meter())
                    .map_err(Halt::from)
            }
            Some(Err(stop)) => Err(stop),
            None => Err(Halt::Fault("exact-step-total-has-an-exact-family")),
        };
        match retained {
            Ok(value) => {
                let Some(exact) = Self::exact(&value) else {
                    self.fault.get_or_insert_with(|| {
                        "a retained step total has no numeric value".to_owned()
                    });
                    return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
                };
                Ok(Some(StepTotal {
                    value: exact,
                    carried: Some(value),
                }))
            }
            Err(Halt::Stop(ValueStop::Incomplete(incomplete))) => {
                Err(self.evaluation_stop(incomplete.limit_kind.as_str(), incomplete.limit))
            }
            Err(Halt::Stop(ValueStop::Undefined(_)) | Halt::SumSeedOutOfDomain) => Ok(None),
            Err(Halt::Stop(ValueStop::Refused(_)) | Halt::Fault(_) | Halt::OnlyNotOne { .. }) => {
                self.fault.get_or_insert_with(|| {
                    "a checked objective addition refused its evaluation contract".to_owned()
                });
                Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
            }
        }
    }

    fn add_objective_values(
        &mut self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Option<Rational>, RuleStop> {
        match filament_exact::evaluate_rational_arithmetic(
            filament_exact::RationalArithmetic::Add(left, right),
            None,
            &mut self.system.evaluation_meter(),
        ) {
            Outcome::Completed(value) => Ok(Some(value)),
            Outcome::Incomplete(incomplete) => {
                Err(self.evaluation_stop(incomplete.limit_kind.as_str(), incomplete.limit))
            }
            Outcome::Undefined(_) => Ok(None),
            Outcome::Refused(_) => {
                self.fault.get_or_insert_with(|| {
                    "a checked objective addition refused evaluation".to_owned()
                });
                Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
            }
        }
    }

    #[implements("FSpec-FR-802-AC-7")]
    fn objective_offset(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        self.poll_cancellation()?;
        let Some(body) = self.synthesis.objective_node() else {
            return Ok(Some(Rational::from_integer(Integer::zero())));
        };
        let root = body;
        if plan_nodes::step_sum_node(root).same_node(root) {
            return Ok(Some(Rational::from_integer(Integer::zero())));
        }
        let right = match root.kind() {
            NodeKind::Arithmetic(Arithmetic::Add, _, right)
            | NodeKind::Rational {
                operator: filament_exact::ArithmeticOperator::Add,
                right,
                ..
            }
            | NodeKind::Decimal {
                operator: filament_exact::ArithmeticOperator::Add,
                right,
                ..
            } => *right,
            _ => return Ok(None),
        };
        let Some(value) = self.plan_value(plan, 0) else {
            return Ok(None);
        };
        Ok(match self.evaluate_node(root.at(right), value)? {
            Evaluated::Value(value) => Self::exact(&value),
            Evaluated::Undefined => None,
        })
    }

    fn step_sum_objective(
        &mut self,
        plan: &PlanView<'_>,
        _total: &Rational,
    ) -> Result<Option<Rational>, RuleStop> {
        self.objective(plan)
    }

    #[implements(
        "FSpec-FR-802-AC-5",
        "FSpec-FR-808-AC-1",
        "FSpec-FR-808-AC-2",
        "FSpec-FR-808-AC-3"
    )]
    #[implements("FR-1012-AC-19", "FSpec-FR-802-AC-6")]
    fn objective(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        self.poll_cancellation()?;
        self.last_objective_nan = false;
        let Some(body) = self.synthesis.objective_node() else {
            return Ok(Some(Rational::from_integer(Integer::from(plan.length()))));
        };
        if !self.readable(self.objective_reads_final_attributes, plan) {
            return Ok(None);
        }
        let probability = self.goal_probability(plan)?;
        let mut plan = *plan;
        plan.probability = Some(&probability);
        let Some(value) = self.plan_value(&plan, 0) else {
            return Ok(None);
        };
        Ok(match self.evaluate_node(body, value)? {
            Evaluated::Value(Value::Float(value)) if value.is_nan() => {
                self.last_objective_nan = true;
                None
            }
            Evaluated::Value(value) => Self::exact(&value),
            Evaluated::Undefined => None,
        })
    }

    #[implements("FSpec-FR-802-AC-5")]
    fn objective_evaluation(
        &mut self,
        plan: &PlanView<'_>,
    ) -> Result<super::types::ObjectiveEvaluation, RuleStop> {
        Ok(match self.objective(plan)? {
            Some(value) => ObjectiveEvaluation::Value(value),
            None if self.last_objective_nan => ObjectiveEvaluation::NaN,
            None => ObjectiveEvaluation::Undefined,
        })
    }
}
