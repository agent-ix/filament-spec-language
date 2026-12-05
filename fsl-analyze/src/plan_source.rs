// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-800 to FR-803: the goal, objective and policy rules of a plan
//! synthesis written in FSL source, evaluated over the checked package.
//!
//! [`SourcePlan`] is the [`PlanRules`] of one checked `synthesis` declaration
//! whose grammar is a model object type. The declaration's `satisfies` block
//! and objective were typed over the plan value (`fsl_semantics`'s
//! `CheckedPlan`); here the plan the search is judging is written as that
//! value (`length`, `final`, `initial`, `steps`) and the checked bodies are
//! evaluated over it under one evaluation meter. An evaluation that is
//! undefined does not reach the goal and ranks no plan (FSpec FR-800, FR-802);
//! one the meter denies stops the search `incomplete` (FSpec FR-801).

use std::collections::BTreeMap;

use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::node::{Arithmetic, NodeKind, Visit};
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
use fsl_eval::simulation::model::{read_clause, ClauseReading, PreparedClauseLetters};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, NoClaimInstances};
use fsl_eval::simulation::{ConflictingIdentity, NotSimulated};
use fsl_eval::temporal::AtomReading;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    CheckedNode, CheckedPlan, CheckedSynthesis, PlanOperation, TemporalClauseNode,
};
use fsl_semantics::model::state::StateObject;
use fsl_semantics::CheckedBody;
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::One;

use crate::plan_search::{
    Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanRules, PlanStep, PlanView,
    RuleStop, StepTotal,
};

#[implements("FR-090-AC-27")]
fn plan_incomplete_stop(
    cause: &dyn filament_semantic_value::incomplete::IncompleteCoded,
    meter: &mut filament_exact::Meter,
) -> RuleStop {
    match fsl_eval::semantic_incomplete::snapshot(cause, meter) {
        Ok(snapshot) => RuleStop::FamilyIncomplete(snapshot),
        Err(fsl_eval::semantic_incomplete::SnapshotFailure::Incomplete(incomplete)) => {
            RuleStop::MeterIncomplete(incomplete)
        }
        Err(fsl_eval::semantic_incomplete::SnapshotFailure::Allocation { requested }) => {
            RuleStop::NativeConstruction(
                fsl_eval::simulation::expansion::ExpansionStop::allocation(requested),
            )
        }
    }
}

/// Why a checked synthesis cannot be judged as a plan.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PlanSourceError {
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
pub enum ArgumentKey {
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
pub struct SourcePlan<'a> {
    package: &'a CheckedPackage,
    synthesis: &'a CheckedSynthesis,
    plan: &'a CheckedPlan,
    system: &'a ModelSystem<'a>,
    limits: ScalarLimits,
    /// The index in the plan value's operation list of each operation text a
    /// transition carries.
    operations: BTreeMap<String, usize>,
    native_operations: std::sync::Arc<[(filament_exact::EffectiveId, String)]>,
    native_timed_guards: Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>>,
    direction: Direction,
    kind: ObjectiveKind,
    merges: bool,
    goal_reads_final_attributes: bool,
    objective_reads_final_attributes: bool,
    objective_reads_elapsed: bool,
    objective_reads_probability: bool,
    /// The temporal clauses the plan must satisfy, in the request's order
    /// (FSpec FR-803).
    policies: Vec<&'a TemporalClauseNode>,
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
    policy_instances: Option<Vec<Option<std::sync::Arc<[ModelInstance]>>>>,
    trace_ids: BTreeMap<(usize, Vec<Vec<u8>>), usize>,
    /// Whether the last objective read produced a NaN, kept separate from an
    /// ordinary undefined objective for FR-802 result accounting.
    last_objective_nan: bool,
    fault: Option<String>,
}

impl<'a> SourcePlan<'a> {
    /// Whether a checked model-step policy can be read over a positive-length
    /// plan prefix and its terminal stutter. Model compatibility is admitted
    /// separately against the plan grammar.
    #[ix_trace_rs::string_edge]
    #[implements(
        "FSpec-FR-803-AC-1",
        "FSpec-FR-803-AC-2",
        "FSpec-FR-803-AC-3",
        "FSpec-FR-803-AC-5"
    )]
    pub fn supports_positive_policy(node: &TemporalClauseNode) -> bool {
        node.clause().clock() == "model-steps"
            && fsl_semantics::evaluator::temporal_profile(node.clause().profile())
                == TemporalProfile::InfiniteTrace
    }

    /// The rules of `synthesis` over `system`, evaluating under `limits`.
    ///
    /// # Errors
    /// [`PlanSourceError`] when the declaration is not a plan synthesis,
    /// the model has an operation its plan value does not list, or a policy's
    /// subject gives one key two types.
    #[implements(
        "FR-1012-AC-14",
        "FSpec-FR-803-AC-1",
        "FSpec-FR-803-AC-2",
        "FSpec-FR-803-AC-3",
        "FSpec-FR-803-AC-5",
        "FSpec-FR-803-AC-8",
        "FSpec-FR-802-AC-3",
        "FSpec-FR-808-AC-1",
        "FSpec-FR-808-AC-2",
        "FSpec-FR-808-AC-3"
    )]
    #[implements("FSpec-FR-804-AC-7", "FSpec-FR-806-AC-9")]
    pub fn new(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        system: &'a ModelSystem<'a>,
        policies: Vec<&'a TemporalClauseNode>,
        limits: ScalarLimits,
    ) -> Result<Self, PlanSourceError> {
        let plan = synthesis
            .plan()
            .ok_or_else(|| PlanSourceError::NotAPlan(synthesis.name().to_owned()))?;
        let positive_length =
            !matches!(synthesis.domain(), ValueType::Int(domain) if domain.upper().is_zero());
        let positive_policies = policies
            .iter()
            .all(|node| Self::supports_positive_policy(node));
        let canonical_policies = positive_policies
            && policies
                .iter()
                .all(|node| StepPolicy::new(&node.clause().evaluator_view()).is_some());
        if positive_length && !positive_policies {
            return Err(PlanSourceError::UnsupportedForm {
                form:
                    "positive-length source policy outside the infinite-trace model-steps adapter"
                        .to_owned(),
                location: synthesis.satisfies().root().location().clone(),
            });
        }
        system.share_evaluation_meter(limits);
        let shape = plan.shape();
        let mut operations = BTreeMap::new();
        for (declaring, name, text) in system.operations() {
            let index = shape
                .operations
                .iter()
                .position(|operation| operation.declaring == declaring && operation.name == name)
                .ok_or_else(|| PlanSourceError::UnknownOperation(name.to_owned()))?;
            operations.insert(text.to_owned(), index);
        }
        for operation in &shape.operations {
            let declaration = plan
                .scope()
                .operations()
                .declared_by(operation.declaring.clone())
                .iter()
                .find(|declaration| declaration.name() == operation.name)
                .ok_or_else(|| PlanSourceError::UnknownOperation(operation.name.clone()))?;
            if let Some(result) = declaration.result() {
                if !system
                    .has_complete_native_result_domain(
                        package,
                        &operation.declaring,
                        &operation.name,
                        result,
                    )
                    .map_err(PlanSourceError::Native)?
                {
                    let profile = synthesis
                        .profile_identity()
                        .ok_or_else(|| {
                            PlanSourceError::UnknownOperation("synthesis profile".to_owned())
                        })?
                        .to_owned();
                    return Err(PlanSourceError::UnsupportedResultDomain {
                        operation: operation.name.clone(),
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
                                    &operation.declaring,
                                    &operation.name,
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
            .operations
            .iter()
            .map(|operation| (operation.declaring.clone(), operation.name.clone()))
            .collect::<Vec<_>>()
            .into();
        let direction = match synthesis.objective_direction() {
            Some("maximize") => Direction::Maximize,
            _ => Direction::Minimize,
        };
        let plan_key = shape.plan.clone();
        let objective_reads_elapsed = plan.shape().time_source.is_some()
            && synthesis
                .objective()
                .is_none_or(|body| reads_field(body, &plan_key, "elapsed"));
        let kind = match synthesis.objective() {
            None if plan.shape().time_source.is_some() => ObjectiveKind::General,
            None => ObjectiveKind::StepSum,
            Some(body) if is_step_sum(body, &plan_key) => ObjectiveKind::StepSum,
            Some(_) => ObjectiveKind::General,
        };
        // FSpec FR-801: prefixes with equal nodes merge unless the goal, or
        // an objective that is no per-step sum, reads `steps`.
        let merges = plan.shape().time_source.is_none()
            && !reads_field(synthesis.satisfies(), &plan_key, "steps")
            && (kind == ObjectiveKind::StepSum
                || synthesis
                    .objective()
                    .is_none_or(|body| !reads_field(body, &plan_key, "steps")));
        let attributes = |body: &CheckedBody| {
            shape
                .inline
                .iter()
                .any(|name| reads_field(body, &shape.state, name))
        };
        let goal_reads_final_attributes = attributes(synthesis.satisfies());
        let objective_reads_final_attributes = synthesis.objective().is_some_and(attributes);
        let objective_reads_probability = synthesis
            .objective()
            .is_some_and(|body| reads_field(body, &plan_key, "probability"));
        if goal_reads_final_attributes || objective_reads_final_attributes {
            use fsl_eval::simulation::TransitionSystem;
            let unique = system
                .try_initial()
                .map_err(PlanSourceError::Native)?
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
                                    plan.scope()
                                        .types()
                                        .conforms(identity, shape.grammar.clone())
                                })
                        })
                        .count()
                        == 1
                });
            let deletes = shape.operations.iter().any(|operation| {
                plan.scope()
                    .operations()
                    .declared_by(operation.declaring.clone())
                    .iter()
                    .find(|declaration| declaration.name() == operation.name)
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
                    synthesis.objective().expect("objective attribute read")
                };
                return Err(PlanSourceError::UnsupportedForm {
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
                return Err(PlanSourceError::ConflictingIdentity(conflict));
            }
        }

        let timed = match &plan.shape().time_source {
            Some(source) => Some(
                fsl_eval::simulation::model::TimedSystem::new(system, &source.model).map_err(
                    |_| PlanSourceError::UnsupportedForm {
                        form: "the admitted timed model has no timed plan subject".to_owned(),
                        location: synthesis.satisfies().root().location().clone(),
                    },
                )?,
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
                            guard.operation().declaring.clone(),
                            guard.operation().declaration.name().to_owned(),
                            guard.clause().to_owned(),
                        )
                    })
                    .collect::<Vec<_>>()
                    .into()
            });

        Ok(Self {
            package,
            synthesis,
            plan,
            system,
            limits,
            operations,
            native_operations,
            native_timed_guards,
            direction,
            kind,
            merges,
            goal_reads_final_attributes,
            objective_reads_final_attributes,
            objective_reads_elapsed,
            objective_reads_probability,
            policies,
            traces: Vec::new(),
            positive_policies,
            canonical_policies,
            timed,
            policy_cache: Vec::new(),
            policy_letters: Vec::new(),
            policy_instances: None,
            trace_ids: BTreeMap::new(),
            last_objective_nan: false,
            fault: None,
        })
    }

    /// The first internal fault an evaluation raised, if any: a plan the
    /// rules could not judge is a method failure, never an answer.
    pub fn fault(&self) -> Option<&str> {
        self.fault.as_deref()
    }

    /// The operation of `step` in the plan value's operation list.
    pub fn operation(&self, step: &ModelTransition) -> Option<&PlanOperation> {
        self.operations
            .get(step.operation())
            .and_then(|index| self.plan.shape().operations.get(*index))
    }

    /// The name of the operation `step` invokes.
    pub fn operation_name(&self, step: &ModelTransition) -> Option<&str> {
        self.operation(step)
            .map(|operation| operation.name.as_str())
    }

    /// The timed value-form delay carried by a plan step, when the grammar is
    /// timed (FSpec FR-808).
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub fn timed_delay(&self, step: &PlanStep) -> Option<(Rational, &str)> {
        let source = self.plan.shape().time_source.as_ref()?;
        Some((step.delay().clone(), source.unit.as_str()))
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-262-AC-14")]
    fn timed_state_of_prefix(
        &self,
        prefix: &PlanView<'_>,
    ) -> Result<Option<fsl_eval::simulation::model::TimedState>, fsl_eval::simulation::ExpansionStop>
    {
        let Some(timed) = self.timed.as_ref() else {
            return Ok(None);
        };
        let Some(first) = prefix.states.first() else {
            return Ok(None);
        };
        let Some(mut current) = timed
            .initial()?
            .into_iter()
            .find(|state| self.same_state(state.discrete(), first))
        else {
            return Ok(None);
        };
        for (index, step) in prefix.steps.iter().enumerate() {
            let Some((receiver, arguments)) = step.native_values() else {
                return Ok(None);
            };
            let Some(delayed) = timed.delay(&current, step.delay()).ok().flatten() else {
                return Ok(None);
            };
            let Some((_, reached)) = timed
                .steps_for_candidate(
                    &delayed,
                    step.invocation(),
                    receiver,
                    arguments,
                    &prefix.states[index + 1],
                )
                .ok()
                .and_then(|states| {
                    states.into_iter().find(|(candidate, reached)| {
                        self.same_state(candidate.post(), &prefix.states[index + 1])
                            && self.same_state(reached.discrete(), &prefix.states[index + 1])
                    })
                })
            else {
                return Ok(None);
            };
            current = reached;
        }
        Ok(Some(current))
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn same_state(&self, left: &ModelSimState, right: &ModelSimState) -> bool {
        let limits = filament_semantic_value::identity_limits::IdentityLimits::default();
        self.system
            .state_key(left, limits)
            .ok()
            .zip(self.system.state_key(right, limits).ok())
            .is_some_and(|((left, _), (right, _))| left == right)
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn dense_delay(
        &self,
        current: &fsl_eval::simulation::model::TimedState,
        step: &PlanStep,
        post: &ModelSimState,
    ) -> Option<(Rational, Rational, bool)> {
        let timed = self.timed.as_ref()?;
        let (receiver, arguments) = step.native_values()?;
        let guards = timed
            .guarded_steps_for_candidate(
                current.discrete(),
                step.invocation(),
                receiver,
                arguments,
                post,
            )
            .ok()?;
        let invariants = match timed.invariants(current.discrete()) {
            Ok(invariants) => invariants,
            Err(_) => return None,
        };
        let urgent = match timed.is_urgent(current.discrete()) {
            Ok(urgent) => urgent,
            Err(_) => return None,
        };
        let scale = delay_grid_scale(timed.model());
        let mut selected: Option<(Rational, Rational, bool)> = None;
        for guarded in guards {
            if !self.same_state(guarded.post(), post) {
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
                let delayed = timed.delay(current, &delay).ok()?;
                let Some(delayed) = delayed else {
                    continue;
                };
                let reached = timed
                    .steps_over_candidates(vec![guarded.clone()], &delayed)
                    .ok()?
                    .into_iter()
                    .any(|(candidate, state)| {
                        self.same_state(candidate.post(), post)
                            && self.same_state(state.discrete(), post)
                    });
                if reached && selected.as_ref().is_none_or(|(kept, _, _)| delay < *kept) {
                    selected = Some((delay, infimum, attained));
                }
            }
        }
        selected
    }

    /// The plan value of `view`, its steps numbered from `first`.
    fn plan_value(&mut self, view: &PlanView<'_>, first: usize) -> Option<Value> {
        let built = self.build_plan(view, first);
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
            vec![crate::plan_search::PlanScenario {
                outcomes: vec![crate::plan_search::PlanOutcome {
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
                            self.evaluate(self.synthesis.satisfies(), value)?,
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
    fn build_plan(&self, view: &PlanView<'_>, first: usize) -> Option<Value> {
        let shape = self.plan.shape();
        let states = view
            .states
            .iter()
            .map(|state| self.state_value(state))
            .collect::<Option<Vec<_>>>()?;
        let mut steps = Vec::with_capacity(view.steps.len());
        for (position, step) in view.steps.iter().enumerate() {
            steps.push(self.step_value(
                step,
                first + position,
                states.get(position)?.clone(),
                states.get(position + 1)?.clone(),
            )?);
        }
        let steps = from_admitted(
            CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Composite(shape.step.clone()),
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
        if let Some(time_source) = &shape.time_source {
            let elapsed = self.elapsed(view)?;
            fields.push(FieldValue::Present(Value::Quantity(
                filament_exact::Quantity::new(
                    elapsed,
                    filament_exact::UnitId::declared(time_source.unit_node.clone()),
                ),
            )));
        }
        if shape.probability.is_some() {
            fields.push(FieldValue::Present(Value::Rational(
                view.probability
                    .cloned()
                    .unwrap_or_else(|| Rational::from_integer(Integer::one())),
            )));
        }
        Some(from_admitted_slots(
            shape.plan.clone(),
            fields.into_boxed_slice(),
        ))
    }

    /// Exact elapsed time of a timed plan (FSpec FR-808).
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn elapsed(&self, view: &PlanView<'_>) -> Option<Rational> {
        let time_source = self.plan.shape().time_source.as_ref()?;
        view.steps
            .iter()
            .try_fold(Rational::from_integer(Integer::zero()), |sum, step| {
                let duration = match &time_source.source {
                    fsl_semantics::source::TimeSourceKind::Dense => step.delay().clone(),
                    fsl_semantics::source::TimeSourceKind::Tick { .. } => {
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
        let member = shape
            .operation_enum
            .members
            .iter()
            .find(|member| member.case() == operation.name)?;
        let rank = u32::try_from(member.position()).ok()?;
        let carried = shape.argument_fields();
        let slots = carried
            .iter()
            .map(|(name, _)| {
                match operation
                    .parameters
                    .iter()
                    .position(|(parameter, _)| parameter == name)
                {
                    Some(position) if operation.random_parameters.contains(&position) => {
                        Some(FieldValue::Absent)
                    }
                    Some(position) => {
                        Some(FieldValue::Present(native_arguments.get(position)?.clone()))
                    }
                    None => Some(FieldValue::Absent),
                }
            })
            .collect::<Option<Vec<_>>>()?;
        let arguments = from_admitted_slots(shape.arguments.clone(), slots.into_boxed_slice());
        let receiver = if shape.receiver_type.is_some() {
            let reference = native_receiver;
            if !self
                .plan
                .scope()
                .types()
                .conforms(reference.object_type().clone(), operation.declaring.clone())
            {
                return None;
            }
            let value = Value::Reference(reference.clone());
            if let Some(handle) = &shape.receiver_union {
                let (_, case) = shape
                    .receiver_cases
                    .iter()
                    .find(|(ty, _)| ty == &operation.declaring)?;
                let CompositeShape::Union(members) =
                    self.plan.scope().types().composite(handle.clone())?.shape()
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
                return None;
            }
        } else {
            if step.receiver().is_some() {
                return None;
            }
            None
        };
        let mut step_slots = vec![
            FieldValue::Present(Value::Integer(Integer::from(i64::try_from(index).ok()?))),
            FieldValue::Present(Value::Enum(EnumMember::new(member.variant(), rank))),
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
        if let Some(time_source) = &shape.time_source {
            step_slots.push(FieldValue::Present(Value::Quantity(
                filament_exact::Quantity::new(
                    step.delay().clone(),
                    filament_exact::UnitId::declared(time_source.unit_node.clone()),
                ),
            )));
        }
        Some(from_admitted_slots(
            shape.step.clone(),
            step_slots.into_boxed_slice(),
        ))
    }

    /// A state as the plan value's state record: each population's objects,
    /// then the attributes of the grammar's object, read when the state has
    /// exactly one.
    fn state_value(&self, state: &ModelSimState) -> Option<Value> {
        let shape = self.plan.shape();
        let types = self.plan.scope().types();
        let declaration = types.composite(shape.state.clone())?;
        let CompositeShape::Record(fields) = declaration.shape() else {
            return None;
        };
        let mut grammar_objects = Vec::new();
        for objects in state.state().populations.values() {
            for object in objects.values() {
                let identity = self.system.type_identity(&object.type_identity)?;
                if types.conforms(identity, shape.grammar.clone()) {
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
                .populations
                .iter()
                .find(|population| population.field == field.name());
            let slot = match population {
                Some(population) => {
                    let record = shape.objects.get(&population.object)?;
                    let elements = state
                        .state()
                        .populations
                        .get(&population.key)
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
            shape.state.clone(),
            slots.into_boxed_slice(),
        ))
    }

    fn object_value(
        &self,
        object: &StateObject,
        record: &filament_exact::NodeKey,
    ) -> Option<Value> {
        let declaration = self.plan.scope().types().composite(record.clone())?;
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

    fn evaluate(&mut self, body: &CheckedBody, plan: Value) -> Result<Evaluated, RuleStop> {
        self.evaluate_node(body.root(), plan)
    }

    fn evaluate_node(&mut self, node: CheckedNode<'_>, plan: Value) -> Result<Evaluated, RuleStop> {
        self.poll_cancellation()?;
        let mut meter = self.system.evaluation_meter();
        let evaluation = fsl_eval::value::evaluate_plan_node(
            self.package,
            self.plan.scope(),
            node,
            vec![Some(plan)],
            &mut meter,
        );
        match evaluation {
            Ok(evaluation) => match evaluation.outcome {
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
                ) => Err(plan_incomplete_stop(cause.as_ref(), &mut meter)),
                filament_eval::FamilyOutcome::FamilyEvaluated(
                    filament_eval::FamilyResult::Refused(_),
                ) => {
                    self.fault.get_or_insert_with(|| "a checked plan expression returned a family-owned result unsupported by this adapter".to_owned());
                    Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                }
            },
            Err(_fault) => {
                self.fault.get_or_insert_with(|| {
                    "a checked plan expression violated its evaluation contract".to_owned()
                });
                Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
            }
        }
    }

    fn policy_stop(&mut self, error: PolicyStateError) -> RuleStop {
        match error {
            PolicyStateError::Accounting(incomplete) => {
                self.evaluation_stop(incomplete.limit_kind.as_str(), incomplete.limit)
            }
            PolicyStateError::IdentityLimit { value } => RuleStop::IdentityLimit { value },
            PolicyStateError::Cancelled(cause) => RuleStop::Cancelled(cause),
            other => {
                self.fault.get_or_insert_with(|| other.to_string());
                RuleStop::Cancelled(filament_exact::CancelCause::Requested)
            }
        }
    }

    fn policy_charge(&self, charge: filament_exact::Charge) -> Result<(), RuleStop> {
        let mut meter = self.system.evaluation_meter();
        if let Some(cause) = meter.cancel().and_then(filament_exact::Cancel::cause) {
            return Err(RuleStop::Cancelled(cause));
        }
        meter.charge(charge).map_err(|incomplete| {
            match meter.cancel().and_then(filament_exact::Cancel::cause) {
                Some(cause) => RuleStop::Cancelled(cause),
                None => self.evaluation_stop(incomplete.limit_kind.as_str(), incomplete.limit),
            }
        })?;
        if let Some(cause) = meter.cancel().and_then(filament_exact::Cancel::cause) {
            return Err(RuleStop::Cancelled(cause));
        }
        Ok(())
    }

    fn policy_capacity<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), RuleStop> {
        use filament_exact::{Charge, ChargePoint};
        let needed = values
            .len()
            .checked_add(extra)
            .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
        if needed > values.capacity() {
            let bytes = needed
                .checked_mul(std::mem::size_of::<T>())
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            self.policy_charge(
                Charge::new(ChargePoint::ModelCandidate)
                    .work(Integer::zero())
                    .results(u64::try_from(bytes).map_err(|_| {
                        RuleStop::Cancelled(filament_exact::CancelCause::Requested)
                    })?),
            )?;
            values
                .try_reserve_exact(needed - values.len())
                .map_err(|_| RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
        }
        Ok(())
    }

    fn compiled_policy(&mut self, index: usize) -> Result<StepPolicy, RuleStop> {
        while self.policy_cache.len() <= index {
            let policy = self
                .policies
                .get(self.policy_cache.len())
                .and_then(|node| StepPolicy::new(&node.clause().evaluator_view()))
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            let mut cache = std::mem::take(&mut self.policy_cache);
            self.policy_capacity(&mut cache, 1)?;
            cache.push(policy);
            self.policy_cache = cache;
        }
        Ok(self.policy_cache[index])
    }

    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    fn prepared_policy_letters(
        &mut self,
        index: usize,
        node: &'a TemporalClauseNode,
    ) -> Result<Option<PreparedClauseLetters<'a, 'a>>, RuleStop> {
        self.policy_charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::ModelCandidate)
                .work(Integer::from(1_i64)),
        )?;
        if let Some(letters) = self.policy_letters.get_mut(index).and_then(Option::take) {
            return Ok(Some(letters));
        }
        let prepared = match self
            .system
            .prepare_clause_letters_with_meter(node, &mut self.system.evaluation_meter())
        {
            Ok(letters) => letters,
            Err(fsl_eval::simulation::model::LettersPreparationError::Policy(error)) => {
                return Err(self.policy_stop(error));
            }
            Err(fsl_eval::simulation::model::LettersPreparationError::Admission(error)) => {
                self.fault.get_or_insert_with(|| error.to_string());
                return Ok(None);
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
        Ok(Some(prepared))
    }

    #[implements("FR-1012-AC-1", "FR-1012-AC-10", "FR-1012-AC-11", "FSpec-FR-803-AC-8")]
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
        let policy = self.compiled_policy(index)?;
        let node = self.policies[index];
        let policy_instances = self
            .policy_instances
            .as_ref()
            .and_then(|instances| instances.get(index))
            .cloned()
            .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
        let instances = policy_instances.as_deref().unwrap_or(&[]);
        let compact_monitor = policy.uses_compact_source_monitor();
        let identity = (!compact_monitor).then(|| node.identity());
        let parameter = (!compact_monitor).then(|| node.over());
        let contexts = if compact_monitor {
            None
        } else {
            let identity = identity
                .as_ref()
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            let parameter = parameter
                .as_ref()
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            let mut contexts = Vec::new();
            self.policy_capacity(&mut contexts, instances.len())?;
            contexts.extend(instances.iter().map(|instance| PolicyContext {
                node: identity,
                claim: node.claim(),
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
        let Some(prepared) = self.prepared_policy_letters(index, node)? else {
            return Ok(MonitorStep::Reject);
        };
        let mut letters = None;
        let result = (|| {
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
                    match letters.get_or_insert_with(|| prepared.reader()).atom(
                        policy.atom(),
                        instance,
                        state,
                        &mut self.system.evaluation_meter(),
                    ) {
                        Ok(AtomReading::True) => true,
                        Ok(AtomReading::False) => false,
                        Ok(AtomReading::Undefined(_)) => return Ok(MonitorStep::Reject),
                        Err(AtomStop::Incomplete(incomplete)) => {
                            return Err(self
                                .evaluation_stop(incomplete.limit_kind.as_str(), incomplete.limit))
                        }
                        Err(error) => {
                            self.fault.get_or_insert_with(|| format!("{error:?}"));
                            return Ok(MonitorStep::Reject);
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
        self.policy_letters[index] = Some(prepared);
        result
    }

    /// The states a policy monitor has read.
    fn prefix(&mut self, monitor: &[u8]) -> Result<Vec<ModelSimState>, RuleStop> {
        <[u8; 8]>::try_from(monitor)
            .ok()
            .and_then(|id| {
                self.traces
                    .get(usize::try_from(u64::from_le_bytes(id)).ok()?)
            })
            .cloned()
            .ok_or_else(|| {
                self.fault
                    .get_or_insert_with(|| "a policy monitor id is unknown".to_owned());
                RuleStop::Cancelled(filament_exact::CancelCause::Requested)
            })
    }

    /// Policy `policy` after reading `state` following `prefix`: rejected
    /// when every continuation violates the clause (FSpec FR-803), else the
    /// id of the prefix it has now read.
    fn advance(
        &mut self,
        policy: usize,
        mut prefix: Vec<ModelSimState>,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        prefix.push(state.clone());
        let Some(&node) = self.policies.get(policy) else {
            return Ok(MonitorStep::Reject);
        };
        match read_clause(
            self.system,
            node,
            &prefix,
            false,
            &mut self.system.evaluation_meter(),
        ) {
            Ok(ClauseReading::Violated) => return Ok(MonitorStep::Reject),
            Ok(ClauseReading::Incomplete { counter, value }) => {
                return Err(self.evaluation_stop(counter, value));
            }
            Ok(ClauseReading::Holds | ClauseReading::Undecided) => {}
            Err(error) => {
                self.fault.get_or_insert_with(|| error.to_string());
                return Ok(MonitorStep::Reject);
            }
        }
        let keys = prefix
            .iter()
            .map(|read| {
                self.system
                    .state_key(
                        read,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .map(|(key, _)| key)
            })
            .collect::<Result<Vec<_>, _>>();
        let Ok(keys) = keys else {
            self.fault
                .get_or_insert_with(|| "a policy prefix has no state key".to_owned());
            return Ok(MonitorStep::Reject);
        };
        let next = self.traces.len();
        let id = *self.trace_ids.entry((policy, keys)).or_insert(next);
        if id == next {
            self.traces.push(prefix);
        }
        Ok(MonitorStep::Continue(
            u64::try_from(id).unwrap_or(u64::MAX).to_le_bytes().to_vec(),
        ))
    }

    fn step_cost_value(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<Value>, RuleStop> {
        self.poll_cancellation()?;
        let Some(body) = self.synthesis.objective() else {
            return Ok(Some(Value::Integer(Integer::one())));
        };
        let (Some(states), Some(steps)) = (
            plan.states.get(index..=index + 1),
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
            match self.evaluate_node(step_sum_node(body.root()), value)? {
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
        let types = self.plan.scope().types();
        if !types.conforms(receiver.object_type().clone(), operation.declaring.clone())
            || arguments.len() != operation.parameters.len()
            || !operation
                .parameters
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
        let types = self.plan.scope().types();
        let grammar = self.plan.shape().grammar.clone();
        view.states.iter().all(|state| {
            let mut count = 0_usize;
            for objects in state.state().populations.values() {
                for object in objects.values() {
                    if self
                        .system
                        .type_identity(&object.type_identity)
                        .is_some_and(|identity| types.conforms(identity, grammar.clone()))
                    {
                        count += 1;
                    }
                }
            }
            count == 1
        })
    }
}

#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn delay_grid_scale(model: &fsl_semantics::check::TimedModel) -> BigInt {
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
        let denominator = grid_scale * 2;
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

/// Whether `body` reads the field `field` of the record `record`.
fn reads_field(body: &CheckedBody, record: &filament_exact::NodeKey, field: &str) -> bool {
    let mut pending = vec![body.root()];
    while let Some(node) = pending.pop() {
        if matches!(
            node.kind(),
            NodeKind::Field { field: read, .. }
                if read.name() == field && &read.declaration() == record
        ) {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

/// Whether `body` is a sum over the plan's steps whose term reads only the
/// step it is evaluated for (FSpec FR-802 "Classification").
fn is_step_sum(body: &CheckedBody, plan: &filament_exact::NodeKey) -> bool {
    let root = step_sum_node(body.root());
    if !matches!(
        root.value_type(),
        ValueType::Integer | ValueType::Int(_) | ValueType::Rational(_) | ValueType::Decimal(_)
    ) {
        return false;
    }
    if matches!(
        root.kind(),
        NodeKind::Field { field, .. } if field.name() == "length" && &field.declaration() == plan
    ) {
        return true;
    }
    let NodeKind::Query {
        visit: Visit::Sum,
        source,
        body: term,
        ..
    } = root.kind()
    else {
        return false;
    };
    let source = root.at(*source);
    let reads_steps = matches!(
        source.kind(),
        NodeKind::Field { field, .. } if field.name() == "steps" && &field.declaration() == plan
    );
    if !reads_steps {
        return false;
    }
    let mut pending = vec![root.at(*term)];
    while let Some(node) = pending.pop() {
        let reads_plan = match node.kind() {
            NodeKind::Local(_) => node.value_type() == &ValueType::Composite(plan.clone()),
            NodeKind::Field { field, .. } => &field.declaration() == plan,
            _ => false,
        };
        if reads_plan {
            return false;
        }
        pending.extend(node.children());
    }
    true
}

/// Split only a root sum plus constant. The explicit `sum<N>` expression
/// grammar also reaches this classifier and admits nonconstant additions.
fn step_sum_node(root: CheckedNode<'_>) -> CheckedNode<'_> {
    let (left, right) = match root.kind() {
        NodeKind::Arithmetic(Arithmetic::Add, left, right)
        | NodeKind::Rational {
            operator: filament_exact::ArithmeticOperator::Add,
            left,
            right,
            ..
        }
        | NodeKind::Decimal {
            operator: filament_exact::ArithmeticOperator::Add,
            left,
            right,
            ..
        } => (root.at(*left), root.at(*right)),
        _ => return root,
    };
    if matches!(
        left.kind(),
        NodeKind::Query {
            visit: Visit::Sum,
            ..
        }
    ) && constant_offset(right)
    {
        left
    } else {
        root
    }
}

fn constant_offset(mut node: CheckedNode<'_>) -> bool {
    loop {
        match node.kind() {
            NodeKind::Literal(literal) => {
                return matches!(
                    &literal.0,
                    Value::Integer(_) | Value::Rational(_) | Value::Decimal(_)
                );
            }
            NodeKind::Negate(inner)
            | NodeKind::RationalNegate(inner, _)
            | NodeKind::DecimalNegate(inner, _)
            | NodeKind::Coerce(inner, _) => node = node.at(*inner),
            _ => return false,
        }
    }
}

impl PlanRules for SourcePlan<'_> {
    type StepKey = (
        usize,
        Option<filament_exact::ObjectReference>,
        Vec<ArgumentKey>,
    );

    fn direction(&self) -> Direction {
        self.direction
    }

    fn objective_kind(&self) -> ObjectiveKind {
        self.kind
    }

    fn merges_prefixes(&self) -> bool {
        self.merges
    }

    fn step_key(&mut self, step: &PlanStep) -> Result<Self::StepKey, RuleStop> {
        let operation = self.operations.get(step.operation()).copied();
        let values = match step.scheduled_identity() {
            Some(identity) => Some((&identity.receiver, identity.arguments.as_slice())),
            None => self.invocation_values(step),
        };
        let key = operation
            .zip(values)
            .and_then(|(operation, (receiver, arguments))| {
                Some((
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
        let Some(source) = self.plan.shape().time_source.as_ref() else {
            self.fault
                .get_or_insert_with(|| "a timed subject has no plan time source".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        let timed = match &source.source {
            fsl_semantics::source::TimeSourceKind::Tick { .. } => {
                let Some(timed) = self.timed.as_ref() else {
                    self.fault.get_or_insert_with(|| {
                        "a timed plan has no resolved timed source".to_owned()
                    });
                    return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
                };
                let elapsed = timed.tick_of(step.invocation().operation());
                Some((Rational::from_integer(Integer::zero()), elapsed, true))
            }
            fsl_semantics::source::TimeSourceKind::Dense => {
                let current = self
                    .timed_state_of_prefix(prefix)
                    .map_err(RuleStop::NativeConstruction)?;
                let Some(current) = current else {
                    self.fault
                        .get_or_insert_with(|| "a timed plan prefix cannot be replayed".to_owned());
                    return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
                };
                self.dense_delay(&current, step, post)
            }
        };
        Ok(timed.map(|(delay, infimum, attained)| {
            step.clone().with_timed_objective(delay, infimum, attained)
        }))
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn objective_bound(&self, plan: &PlanView<'_>) -> Option<(Rational, bool)> {
        if !self.objective_reads_elapsed {
            return None;
        }
        let mut sum = Rational::from_integer(Integer::zero());
        let mut attained = true;
        for step in plan.steps {
            let (bound, step_attained) = step.objective_bound()?;
            sum = sum.add(bound);
            attained &= step_attained;
        }
        Some((sum, attained))
    }

    fn native_operations(&self) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        Some(self.native_operations.clone())
    }

    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn probabilistic(&self) -> bool {
        self.plan.shape().probability.is_some()
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    fn native_timed_guards(
        &self,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>> {
        self.native_timed_guards.clone()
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

    fn copy_policy_states(&mut self, monitors: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, RuleStop> {
        if !self.positive_policies || monitors.is_empty() {
            return Ok(monitors.to_vec());
        }
        StepPolicy::copy_states(monitors, &mut self.system.evaluation_meter())
            .map_err(|error| self.policy_stop(error))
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

    fn push_policy_index(&mut self, bucket: &mut Vec<usize>, node: usize) -> Result<(), RuleStop> {
        if self.positive_policies && !self.policies.is_empty() {
            self.policy_charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::ModelCandidate)
                    .work(Integer::from(1_i64)),
            )?;
            self.policy_capacity(bucket, 1)?;
        }
        bucket.push(node);
        Ok(())
    }

    fn policy_count(&self) -> usize {
        self.policies.len()
    }

    #[implements("FR-1012-AC-11")]
    fn has_empty_policy_instance(&mut self) -> Result<bool, RuleStop> {
        if let Some(instances) = &self.policy_instances {
            return Ok(instances
                .iter()
                .any(|instances| instances.as_ref().is_some_and(|items| items.is_empty())));
        }

        let mut policy_instances = Vec::new();
        let mut has_empty = false;
        for index in 0..self.policies.len() {
            let over = self.policies[index].clause().over().1.clone();
            let instances = if matches!(over, ValueType::Reference(_)) {
                let instances = self
                    .system
                    .instances_with_meter(&over, &mut self.system.evaluation_meter())
                    .map_err(|error| self.policy_stop(error))?;
                has_empty |= instances.is_empty();
                Some(instances.into())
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
            self.advance(policy, Vec::new(), state)
        }
    }

    #[implements(
        "FSpec-FR-803-AC-1",
        "FSpec-FR-803-AC-2",
        "FSpec-FR-803-AC-3",
        "FSpec-FR-803-AC-8"
    )]
    fn policy_advance(
        &mut self,
        policy: usize,
        monitor: &[u8],
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        if self.canonical_policies {
            return self.canonical_policy(policy, Some(monitor), state, false);
        }
        let prefix = self.prefix(monitor)?;
        self.advance(policy, prefix, state)
    }

    #[implements(
        "FSpec-FR-803-AC-2",
        "FSpec-FR-803-AC-3",
        "FSpec-FR-803-AC-5",
        "FSpec-FR-803-AC-8"
    )]
    fn policy_accepts(
        &mut self,
        policy: usize,
        monitor: &[u8],
        last: &ModelSimState,
    ) -> Result<bool, RuleStop> {
        if self.canonical_policies {
            return Ok(matches!(
                self.canonical_policy(policy, Some(monitor), last, true)?,
                MonitorStep::Continue(_)
            ));
        }
        let states = self.prefix(monitor)?;
        let Some(&node) = self.policies.get(policy) else {
            return Ok(false);
        };
        Ok(
            match read_clause(
                self.system,
                node,
                &states,
                true,
                &mut self.system.evaluation_meter(),
            ) {
                Ok(ClauseReading::Holds) => true,
                Ok(ClauseReading::Incomplete { counter, value }) => {
                    return Err(self.evaluation_stop(counter, value));
                }
                Ok(ClauseReading::Violated | ClauseReading::Undecided) => false,
                Err(error) => {
                    self.fault.get_or_insert_with(|| error.to_string());
                    false
                }
            },
        )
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

    fn extend_step_sum(
        &mut self,
        plan: &PlanView<'_>,
        total: &StepTotal,
        cost: &StepTotal,
    ) -> Result<Option<StepTotal>, RuleStop> {
        use fsl_eval::value::collections::{self, Halt};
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
            .objective()
            .map(|body| step_sum_node(body.root()).value_type().clone())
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

    fn objective_offset(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        self.poll_cancellation()?;
        let Some(body) = self.synthesis.objective() else {
            return Ok(Some(Rational::from_integer(Integer::zero())));
        };
        let root = body.root();
        if step_sum_node(root).id() == root.id() {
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
    fn objective(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        self.poll_cancellation()?;
        self.last_objective_nan = false;
        let Some(body) = self.synthesis.objective() else {
            return Ok(self.elapsed(plan).or_else(|| {
                Some(Rational::from_integer(Integer::from(
                    i64::try_from(plan.length()).unwrap_or(i64::MAX),
                )))
            }));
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
        Ok(match self.evaluate(body, value)? {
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
    ) -> Result<crate::plan_search::ObjectiveEvaluation, RuleStop> {
        Ok(match self.objective(plan)? {
            Some(value) => ObjectiveEvaluation::Value(value),
            None if self.last_objective_nan => ObjectiveEvaluation::NaN,
            None => ObjectiveEvaluation::Undefined,
        })
    }

    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    fn begin_replay(&mut self) {
        self.policy_letters = Vec::new();
        self.system.begin_plan_replay(self.limits);
    }
}

#[cfg(test)]
mod projection_tests {
    use super::*;
    use filament_exact::{LimitKind, Meter, ScalarLimits};
    use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use ix_trace_rs::trace;

    struct FieldCause;

    impl IncompleteCoded for FieldCause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "missing-required-artifact")
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("member", "sender")?;
            Ok(Some(()))
        }
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn plan_source_snapshot_preserves_funded_fields() {
        let mut meter = Meter::new(crate::test_support::scalar_limits());
        let RuleStop::FamilyIncomplete(snapshot) = plan_incomplete_stop(&FieldCause, &mut meter)
        else {
            panic!("funded plan projection preserves the incomplete fields");
        };
        assert_eq!(
            snapshot.fields,
            Some([("member".to_owned(), "sender".to_owned())].into())
        );
        assert!(meter.consumed(LimitKind::ProjectionBytes) > 0);
    }

    #[trace("FR-090-AC-27", "FSpec-FR-461-AC-17")]
    #[test]
    fn plan_source_projection_exhaustion_stays_typed() {
        let mut meter = Meter::new(ScalarLimits {
            projection_bytes: 0,
            ..crate::test_support::scalar_limits()
        });
        let RuleStop::MeterIncomplete(incomplete) = plan_incomplete_stop(&FieldCause, &mut meter)
        else {
            panic!("projection exhaustion remains a typed plan meter incomplete");
        };
        assert_eq!(incomplete.limit_kind, LimitKind::ProjectionBytes);
        assert_eq!(incomplete.limit, 0);
    }
}
