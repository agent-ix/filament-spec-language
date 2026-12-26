// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-800 to FR-803: the goal, objective and policy rules of a plan
//! synthesis written in FSL source, evaluated over the checked package.
//!
//! [`CheckedPlanReader`] is the [`PlanRules`] of one checked `synthesis` declaration
//! whose grammar is a model object type. The declaration's `satisfies` block
//! and objective were typed over the plan value (`fsl_semantics`'s
//! `CheckedPlan`); here the plan the search is judging is written as that
//! value (`length`, `final`, `initial`, `steps`) and the checked bodies are
//! evaluated over it under the route's execution context. An evaluation that is
//! undefined does not reach the goal and ranks no plan (FSpec FR-800, FR-802);
//! one a bound stops ends the search `incomplete` (FSpec FR-801).

mod dense_words;
mod timed_admission;

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::timed::CheckedTimeSourceRef;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_eval::context::EvalContext;
use fsl_eval::value::plan_nodes::{self, PlanNode};
use fsl_eval::value::PlanTerms;
use std::borrow::Cow;
use std::collections::BTreeMap;

use filament_checked::model::plan::CheckedPlan;
use filament_checked::model::plan::PlanOperation;
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::node::{Arithmetic, NodeKind};
use filament_checked::CheckedBody;
use filament_exact::{
    form_collection, from_admitted_slots, CollectionKind, CollectionType, EffectiveId, EnumMember,
    FieldValue, Integer, IntegerArithmetic, ObjectId, ObjectReference, OriginalDeclarationKey,
    Outcome, Rational, RationalArithmetic, SemanticStop, Stop, UnionValue, UniverseId, Value,
    ValueType,
};
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{PolicyContext, PolicyState, PolicyStateError, StepPolicy};
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::model_subject::{AtomStop, ModelLetters};
use fsl_eval::simulation::model::{read_prepared_plan_clause, ClauseSource, PreparedClauseLetters};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, NoClaimInstances};
use fsl_eval::simulation::{ConflictingIdentity, NotSimulated};
use fsl_eval::temporal::AtomReading;
use fsl_eval::value::plan_is_step_sum as is_step_sum;
use fsl_eval::value::plan_reads_field as reads_field;
use fsl_package::CheckedPackage;
use fsl_semantics::check::CheckedSynthesis;
use fsl_semantics::model::state::StateObject;
use ix_trace_rs::implements;

use super::exact_ops;
use super::types::{
    Direction, Lent, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanRules, PlanStep,
    PlanView, RuleStop, StepTotal,
};

/// Poll the caller's bounds at a plan-check traversal point.
pub(super) fn admit_visit(
    exec: &EvalContext<'_>,
) -> Result<(), Box<fsl_foundation::stop_record::StopRecord>> {
    exec.poll()
}

/// Why a checked synthesis cannot be judged as a plan.
#[derive(Debug, thiserror::Error)]
pub enum PlanReaderError {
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
    Native(fsl_eval::simulation::ExpansionFailure),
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
    /// The route's bounds, storage or cancellation stopped construction. It
    /// establishes nothing about the plan.
    #[error("plan reader construction stopped")]
    Stopped(Stop),
}

impl From<Stop> for PlanReaderError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// One step argument in its canonical value order (FSpec FR-804).
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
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
    fn of(value: &Value, exec: &EvalContext<'_>) -> Result<Option<Self>, Stop> {
        Ok(Some(match value {
            Value::Boolean(value) => Self::Boolean(*value),
            Value::Integer(value) => Self::Integer(exact_ops::copy_integer(value, exec)?),
            Value::Reference(value) => Self::Reference(value.clone()),
            Value::Enum(value) => Self::Enum(value.rank()),
            _ => return Ok(None),
        }))
    }

    fn checked_copy(&self, exec: &EvalContext<'_>) -> Result<Self, Stop> {
        Ok(match self {
            Self::Boolean(value) => Self::Boolean(*value),
            Self::Integer(value) => Self::Integer(exact_ops::copy_integer(value, exec)?),
            Self::Reference(value) => Self::Reference(copy_object_reference(value, exec)?),
            Self::Enum(value) => Self::Enum(*value),
        })
    }
}

/// The canonical FR-804 key of an admitted step. The key deliberately has no
/// `Clone` implementation: callers that retain another copy use
/// [`PlanRules::copy_step_key`] with their route context.
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedPlanStepKey {
    delay: Option<Rational>,
    operation: usize,
    receiver: ObjectReference,
    arguments: Vec<ArgumentKey>,
}

fn copy_text(
    value: &str,
    exec: &EvalContext<'_>,
) -> Result<(String, filament_exact::StorageLease), Stop> {
    exec.bounds().poll()?;
    let bytes = u64::try_from(value.len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        })
    })?;
    exec.bounds()
        .check(filament_exact::LimitKind::TextInputBytes, bytes)?;
    let lease = exec.builder().reserve(bytes)?;
    let mut copied = String::new();
    copied.try_reserve_exact(value.len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: value.len(),
        })
    })?;
    copied.push_str(value);
    Ok((copied, lease))
}

#[implements("NFR-011-AC-4")]
fn copy_object_reference(
    value: &ObjectReference,
    exec: &EvalContext<'_>,
) -> Result<ObjectReference, Stop> {
    let bounds = exec.bounds();
    let storage = exec.builder();
    let universe = UniverseId::construct(value.universe().root_type().clone(), bounds, storage)?;
    let links = value.object_type().owner_chain().iter().map(|part| {
        bounds.poll()?;
        let (package, _package_storage) = copy_text(part.package(), exec)?;
        let (node, _node_storage) = copy_text(part.node(), exec)?;
        OriginalDeclarationKey::construct(package, node, bounds, storage)
    });
    let object_type = EffectiveId::from_chain(links, bounds, storage)?;
    let object_type = object_type.expect("an effective id has at least one owner-chain entry");
    let (object, _object_storage) = copy_text(value.object().as_str(), exec)?;
    let object = ObjectId::construct(object, bounds, storage)?;
    ObjectReference::construct(universe, object_type, object, bounds, storage)
}

/// What one checked body evaluated to.
enum Evaluated {
    Value(Value),
    Undefined,
}

/// The `PlanRules` of one checked plan synthesis.
pub struct CheckedPlanReader<'a, T: PlanTerms<'a> = (&'a CheckedBody, Option<&'a CheckedBody>)> {
    synthesis: T,
    context: T::Context,
    plan: PlanHandle<'a>,
    types: &'a TypeEnvironment,
    operation_enum: &'a filament_exact::EnumShape,
    time_source: Option<&'a CheckedTimeSourceRef>,
    has_probability: bool,
    random_parameters: Cow<'a, [Vec<usize>]>,
    /// The model over which these original terms are evaluated.
    system: &'a ModelSystem<'a>,
    /// The index in the plan value's operation list of each operation text a
    /// transition carries.
    operations: BTreeMap<String, usize>,
    native_operations: std::sync::Arc<[(filament_exact::EffectiveId, String)]>,
    native_timed_guards: Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>>,
    direction: Direction,
    kind: ObjectiveKind,
    merges: bool,
    goal_reads_final_attributes: bool,
    goal_reads_time: bool,
    objective_reads_final_attributes: bool,
    objective_is_elapsed: bool,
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
    timed_policies: Option<PreparedTimedPolicies>,
    trace_ids: fsl_eval::automaton::PolicyTraceIndex,
    /// Whether the last objective read produced a NaN, kept separate from an
    /// ordinary undefined objective for FR-802 result accounting.
    last_objective_nan: bool,
    fault: Option<String>,
}

struct PreparedTimedPolicies {
    programs: Vec<Option<fsl_eval::automaton::TimedClaim>>,
}

impl<'a> CheckedPlanReader<'a> {
    /// Admit a step policy for this plan's possible lengths and native clause profile.
    #[ix_trace_rs::string_edge]
    #[implements(
        "FR-1012-AC-15",
        "FR-1012-AC-21",
        "FR-1012-AC-22",
        "FR-1012-AC-23",
        "FR-1012-AC-24"
    )]
    pub fn admits_policy(
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        positive: bool,
        time_source: Option<&CheckedTimeSourceRef>,
    ) -> bool {
        match clause.profile() {
            TemporalProfile::Timed => {
                clause.clock() == "model-time"
                    && clause.fairness().is_empty()
                    && time_source.is_some()
            }
            TemporalProfile::InfiniteTrace => !positive || clause.clock() == "model-steps",
            TemporalProfile::EventPositionFalseExtension => {
                clause.clock() == "model-steps"
                    && {
                        use filament_checked::model::temporal::{CheckedInterval, FormulaNode};
                        use filament_semantic_value::bound::TemporalUpper;
                        clause.fairness().is_empty() && clause.formula().nodes().iter().all(|node| match node {
                        FormulaNode::Aggregate => false,
                        FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
                            matches!(interval, Some(CheckedInterval::Steps(window)) if matches!(window.upper(), TemporalUpper::Finite(_)))
                        }
                        _ => true,
                    })
                    }
            }
            _ => !positive,
        }
    }

    /// The rules of `synthesis` over `system`, evaluating under `exec`.
    ///
    /// # Errors
    /// [`PlanReaderError`] when the declaration is not a plan synthesis,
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
    #[implements("FR-1012-AC-15")]
    #[implements("FR-1012-AC-19", "FSpec-FR-802-AC-6")]
    #[ix_trace_rs::string_edge]
    pub fn new(
        package: &'a CheckedPackage,
        synthesis: &'a CheckedSynthesis,
        system: &'a ModelSystem<'a>,
        policies: Vec<&'a CheckedTemporalClauseNode>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self, PlanReaderError> {
        exec.bounds().poll()?;
        let plan = synthesis
            .plan()
            .ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?;
        let facts = synthesis
            .plan_facts()
            .ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?;
        let positive_length =
            !matches!(synthesis.domain(), ValueType::Int(domain) if domain.upper().is_zero());
        let mut positive_policies = true;
        for node in &policies {
            exec.bounds().poll()?;
            if !Self::admits_policy(node.clause(), true, facts.time_source()) {
                positive_policies = false;
                break;
            }
        }
        let mut canonical_policies = positive_policies;
        if canonical_policies {
            for node in &policies {
                exec.bounds().poll()?;
                if StepPolicy::new(node.clause()).is_none() {
                    canonical_policies = false;
                    break;
                }
            }
        }
        for node in &policies {
            exec.bounds().poll()?;
            if !Self::admits_policy(node.clause(), positive_length, facts.time_source()) {
                return Err(PlanReaderError::UnsupportedForm {
                    form: "positive-length policy requires a supported clock and plan profile"
                        .to_owned(),
                    location: synthesis.satisfies().root().location().clone(),
                });
            }
        }
        let shape = plan.shape();
        let mut operations = BTreeMap::new();
        for (declaring, name, text) in system.operations() {
            exec.bounds().poll()?;
            let mut index = None;
            for (at, operation) in shape.operations().iter().enumerate() {
                exec.bounds().poll()?;
                if operation.declaring() == &declaring && operation.name() == name {
                    index = Some(at);
                    break;
                }
            }
            let index = index.ok_or_else(|| PlanReaderError::UnknownOperation(name.to_owned()))?;
            operations.insert(text.to_owned(), index);
        }
        validate_finite_result_domains(
            package,
            synthesis,
            system,
            shape,
            facts.scope().operations(),
            exec,
        )?;
        let mut native_operations = Vec::with_capacity(shape.operations().len());
        for operation in shape.operations() {
            exec.bounds().poll()?;
            native_operations.push((operation.declaring().clone(), operation.name().to_owned()));
        }
        let native_operations = native_operations.into();
        let direction = match synthesis.objective_direction() {
            Some("maximize") => Direction::Maximize,
            _ => Direction::Minimize,
        };
        let plan_key = shape.plan().clone();
        let objective_is_elapsed = facts.time_source().is_some()
            && synthesis
                .objective()
                .is_some_and(|body| plan_nodes::is_field(body.root(), &plan_key, "elapsed"));
        let kind = match synthesis.objective() {
            None => ObjectiveKind::StepSum,
            Some(body) if is_step_sum(body, &plan_key) => ObjectiveKind::StepSum,
            Some(_) => ObjectiveKind::General,
        };
        // FSpec FR-801: prefixes with equal nodes merge unless the goal, or
        // an objective that is no per-step sum, reads `steps`.
        let merges = facts.time_source().is_none()
            && !reads_field(synthesis.satisfies(), &plan_key, "steps")
            && (kind == ObjectiveKind::StepSum
                || synthesis
                    .objective()
                    .is_none_or(|body| !reads_field(body, &plan_key, "steps")));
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
            .is_some_and(|body| reads_field(body, &plan_key, "probability"));
        if goal_reads_final_attributes || objective_reads_final_attributes {
            let unique = one_grammar_object(system, facts.scope().types(), shape.grammar(), exec)?;
            let mut deletes = false;
            for operation in shape.operations() {
                exec.bounds().poll()?;
                for declaration in facts
                    .scope()
                    .operations()
                    .declared_by(operation.declaring().clone())
                {
                    exec.bounds().poll()?;
                    if declaration.name() == operation.name() {
                        let effect = declaration.effect();
                        deletes = !effect.deletes.is_empty()
                            || effect.deletes_receiver
                            || !effect.deletes_arguments.is_empty();
                        break;
                    }
                }
                if deletes {
                    break;
                }
            }
            if !unique || deletes {
                let body = if goal_reads_final_attributes {
                    synthesis.satisfies()
                } else {
                    synthesis
                        .objective()
                        .ok_or_else(|| PlanReaderError::UnsupportedForm {
                            form: "final-attribute objective projection requires an objective"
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
            exec.bounds().poll()?;
            if let Err(NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(
                conflict,
            ))) = system.claim_instances(&node.clause().over().1, exec.bounds(), exec.builder())
            {
                return Err(PlanReaderError::ConflictingIdentity(conflict));
            }
        }

        let timed = match facts.time_source() {
            Some(source) => Some(
                fsl_eval::simulation::model::TimedSystem::new(system, source.model(), exec)
                    .map_err(|refusal| {
                        timed_subject_refusal(refusal).unwrap_or_else(|| {
                            PlanReaderError::UnsupportedForm {
                                form: "the admitted timed model has no timed plan subject"
                                    .to_owned(),
                                location: synthesis.satisfies().root().location().clone(),
                            }
                        })
                    })?
                    .retaining_plan_predicate_stops(),
            ),
            None => None,
        };
        let native_timed_guards = if let Some(model) = timed
            .as_ref()
            .and_then(fsl_eval::simulation::model::TimedSystem::timed_model)
        {
            let mut guards = Vec::with_capacity(model.guards().len());
            for guard in model.guards() {
                exec.bounds().poll()?;
                guards.push((
                    guard.operation().declaring().clone(),
                    guard.operation().declaration().name().to_owned(),
                    guard.clause().to_owned(),
                ));
            }
            Some(guards.into())
        } else {
            None
        };

        let types = facts.scope().types();
        let operation_enum = operation_enum(types, plan.shape().step(), exec)?
            .ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?;
        let native_time_source = if let Some(source) = facts.time_source() {
            let mut found = None;
            for native in package.checked().time_sources() {
                exec.bounds().poll()?;
                if native.model_node() == source.model_node() {
                    found = Some(native);
                    break;
                }
            }
            Some(found.ok_or_else(|| PlanReaderError::NotAPlan(synthesis.name().to_owned()))?)
        } else {
            None
        };
        let goal = synthesis.satisfies().root();
        let goal_reads_time = plan_nodes::reads_field(goal, shape.plan(), "elapsed")
            || plan_nodes::reads_field(goal, shape.step(), "delay");
        let has_probability = facts.probability().is_some();
        if native_time_source.is_some_and(|source| {
            matches!(
                source.source(),
                filament_checked::model::temporal::TimeSourceKind::Dense
            )
        }) {
            if let Some(body) = synthesis.objective() {
                let root = body.root();
                let reads_continuous_time = plan_nodes::reads_field(root, shape.plan(), "elapsed")
                    || plan_nodes::reads_field(root, shape.step(), "delay");
                if reads_continuous_time
                    && !(direction == Direction::Minimize
                        && plan_nodes::elapsed_objective_increases(root, shape.plan()))
                {
                    return Err(PlanReaderError::UnsupportedForm {
                        form: "continuous-delay objective without an independent extremum proof"
                            .to_owned(),
                        location: root.location().clone(),
                    });
                }
            }
        }
        Ok(Self {
            context: (
                package,
                facts.scope().scope_view(exec.bounds(), exec.builder())?,
            ),
            types,
            operation_enum,
            time_source: native_time_source,
            has_probability,
            random_parameters: Cow::Borrowed(facts.all_random_parameters()),
            synthesis: (synthesis.satisfies(), synthesis.objective()),
            plan: PlanHandle::Borrowed(plan),
            system,
            operations,
            native_operations,
            native_timed_guards,
            direction,
            kind,
            merges,
            goal_reads_final_attributes,
            goal_reads_time,
            objective_reads_final_attributes,
            objective_is_elapsed,
            objective_reads_probability,
            policies: policies.into_iter().map(ClauseSource::Source).collect(),
            traces: Vec::new(),
            positive_policies,
            canonical_policies,
            timed,
            policy_cache: Vec::new(),
            policy_letters: Vec::new(),
            policy_instances: None,
            timed_policies: None,
            trace_ids: Vec::new(),
            last_objective_nan: false,
            fault: None,
        })
    }
}

impl<'a> CheckedPlanReader<'a, &'a fsl_package::BareSynthesis> {
    /// Bind the original projected terms, independently admitted shape and native model.
    #[implements("FR-1012-AC-15", "FR-1012-AC-18")]
    #[ix_trace_rs::string_edge]
    #[allow(clippy::too_many_arguments)]
    pub fn in_package(
        input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
        synthesis: &'a fsl_package::BareSynthesis,
        declaration: &str,
        plan: CheckedPlan,
        system: &'a ModelSystem<'a>,
        policies: Vec<ClauseSource<'a>>,
        time_source: Option<&'a CheckedTimeSourceRef>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self, PlanReaderError> {
        exec.bounds().poll()?;
        if !synthesis.belongs_to(input.package()) {
            return Err(PlanReaderError::NotAPlan(declaration.to_owned()));
        }
        let unsupported = |form: &str| PlanReaderError::PackageUnsupported(form.to_owned());
        let mut positive_policies = true;
        for policy in &policies {
            exec.bounds().poll()?;
            if !CheckedPlanReader::admits_policy(policy.clause(), true, time_source) {
                positive_policies = false;
                break;
            }
        }
        let positive_length = !synthesis.domain().upper().is_zero();
        for policy in &policies {
            exec.bounds().poll()?;
            if !CheckedPlanReader::admits_policy(policy.clause(), positive_length, time_source) {
                return Err(unsupported(
                    "positive-length policy requires a supported clock and plan profile",
                ));
            }
        }
        let mut canonical_policies = positive_policies;
        if canonical_policies {
            for policy in &policies {
                exec.bounds().poll()?;
                if StepPolicy::new(policy.clause()).is_none() {
                    canonical_policies = false;
                    break;
                }
            }
        }
        let shape = plan.shape();
        let operations = system.operations();
        let mut operation_indices = BTreeMap::new();
        let mut random_parameters = Vec::new();
        let mut native_operations = Vec::new();
        let mut deletes = false;
        for (index, operation) in shape.operations().iter().enumerate() {
            exec.bounds().poll()?;
            let mut identity = None;
            for (owner, name, candidate) in &operations {
                exec.bounds().poll()?;
                if operation.declaring() == owner && operation.name() == *name {
                    identity = Some(candidate);
                    break;
                }
            }
            let identity = identity
                .ok_or_else(|| PlanReaderError::UnknownOperation(operation.name().to_owned()))?;
            operation_indices.insert((*identity).to_owned(), index);
            let mut positions = Vec::new();
            for position in system.random_parameter_positions(identity) {
                exec.bounds().poll()?;
                positions.push(position);
            }
            random_parameters.push(positions);
            native_operations.push((operation.declaring().clone(), operation.name().to_owned()));
            let mut signature = None;
            for declared in system
                .input()
                .operations
                .declared_by(operation.declaring().clone())
            {
                exec.bounds().poll()?;
                if declared.name() == operation.name() {
                    signature = Some(declared);
                    break;
                }
            }
            let signature = signature
                .ok_or_else(|| PlanReaderError::UnknownOperation(operation.name().to_owned()))?;
            let effect = signature.effect();
            deletes |= !effect.deletes.is_empty()
                || effect.deletes_receiver
                || !effect.deletes_arguments.is_empty();
            if let Some(result) = signature.result() {
                if !system
                    .has_native_result_domain(result, exec)
                    .map_err(PlanReaderError::Native)?
                    && system
                        .finite_package_result_values(
                            operation.declaring(),
                            operation.name(),
                            result,
                            exec,
                        )
                        .map_err(|original| PlanReaderError::PackageInput(Box::new(original)))?
                        .is_none()
                {
                    return Err(unsupported(&format!(
                        "operation {} has no complete result domain",
                        operation.name()
                    )));
                }
            }
        }
        let mut has_probability = false;
        for positions in &random_parameters {
            exec.bounds().poll()?;
            if !positions.is_empty() {
                has_probability = true;
                break;
            }
        }
        let types = input.refinement_world().types();
        let operation_enum = operation_enum(types, shape.step(), exec)?
            .ok_or_else(|| PlanReaderError::NotAPlan(declaration.to_owned()))?;
        let direction = if synthesis
            .objective()
            .is_some_and(|objective| objective.maximizes())
        {
            Direction::Maximize
        } else {
            Direction::Minimize
        };
        let goal = synthesis.goal_node();
        let objective = synthesis.objective_node();
        let attributes = |node| {
            shape
                .inline()
                .iter()
                .any(|name| plan_nodes::reads_field(node, shape.state(), name))
        };
        let goal_reads_final_attributes = attributes(goal);
        let objective_reads_final_attributes = objective.is_some_and(attributes);
        if goal_reads_final_attributes || objective_reads_final_attributes {
            let unique = one_grammar_object(system, types, shape.grammar(), exec)?;
            if !unique || deletes {
                return Err(unsupported(
                    "ambiguous grammar-object state-field projection",
                ));
            }
        }
        for policy in &policies {
            exec.bounds().poll()?;
            if let Err(NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(
                conflict,
            ))) =
                system.claim_instances(&policy.clause().over().1, exec.bounds(), exec.builder())
            {
                return Err(PlanReaderError::ConflictingIdentity(conflict));
            }
        }
        let goal_reads_time = plan_nodes::reads_field(goal, shape.plan(), "elapsed")
            || plan_nodes::reads_field(goal, shape.step(), "delay");
        let objective_reads_probability = objective
            .is_some_and(|node| plan_nodes::reads_field(node, shape.plan(), "probability"));
        let objective_is_elapsed = time_source.is_some()
            && objective.is_some_and(|node| plan_nodes::is_field(node, shape.plan(), "elapsed"));
        let dense = time_source.is_some_and(|source| {
            matches!(
                source.source(),
                filament_checked::model::temporal::TimeSourceKind::Dense
            )
        });
        if dense
            && objective.is_some_and(|node| {
                plan_nodes::reads_field(node, shape.plan(), "elapsed")
                    || plan_nodes::reads_field(node, shape.step(), "delay")
            })
            && !(direction == Direction::Minimize
                && objective.is_some_and(|node| {
                    plan_nodes::elapsed_objective_increases(node, shape.plan())
                }))
        {
            return Err(unsupported(
                "continuous-delay objective without an independent extremum proof",
            ));
        }
        let timed = time_source
            .map(|source| {
                fsl_eval::simulation::model::TimedSystem::new(system, source.model(), exec)
                    .map(fsl_eval::simulation::model::TimedSystem::retaining_plan_predicate_stops)
                    .map_err(|refusal| {
                        timed_subject_refusal(refusal).unwrap_or_else(|| {
                            unsupported("the admitted timed model has no timed plan subject")
                        })
                    })
            })
            .transpose()?;
        let native_timed_guards = if let Some(model) = timed
            .as_ref()
            .and_then(fsl_eval::simulation::model::TimedSystem::timed_model)
        {
            let mut guards = Vec::with_capacity(model.guards().len());
            for guard in model.guards() {
                exec.bounds().poll()?;
                guards.push((
                    guard.operation().declaring().clone(),
                    guard.operation().declaration().name().to_owned(),
                    guard.clause().to_owned(),
                ));
            }
            Some(guards.into())
        } else {
            None
        };
        let kind = match objective {
            None => ObjectiveKind::StepSum,
            Some(node) if plan_nodes::is_step_sum(node, shape.plan()) => ObjectiveKind::StepSum,
            Some(_) => ObjectiveKind::General,
        };
        let merges = time_source.is_none()
            && !plan_nodes::reads_field(goal, shape.plan(), "steps")
            && (kind == ObjectiveKind::StepSum
                || objective
                    .is_none_or(|node| !plan_nodes::reads_field(node, shape.plan(), "steps")));
        Ok(Self {
            context: input,
            synthesis,
            plan: PlanHandle::Owned(Box::new(plan)),
            types,
            operation_enum,
            time_source,
            has_probability,
            random_parameters: Cow::Owned(random_parameters),
            system,
            kind,
            merges,
            objective_is_elapsed,
            operations: operation_indices,
            native_operations: native_operations.into(),
            native_timed_guards,
            direction,
            goal_reads_final_attributes,
            goal_reads_time,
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
            timed_policies: None,
            trace_ids: Vec::new(),
            last_objective_nan: false,
            fault: None,
        })
    }
}

/// The step record's `operation` enum shape, admitted against the route.
fn operation_enum<'t>(
    types: &'t TypeEnvironment,
    step: &filament_exact::NodeKey,
    exec: &EvalContext<'_>,
) -> Result<Option<&'t filament_exact::EnumShape>, Stop> {
    let Some(declaration) = types.composite(step, exec.bounds(), exec.builder())? else {
        return Ok(None);
    };
    let CompositeShape::Record(fields) = declaration.shape() else {
        return Ok(None);
    };
    Ok(fields
        .iter()
        .find(|field| field.name() == "operation")
        .and_then(|field| match field.value_type() {
            ValueType::Enum(shape) => Some(shape),
            _ => None,
        }))
}

/// Whether every initial state holds exactly one object of the grammar type.
fn one_grammar_object(
    system: &ModelSystem<'_>,
    types: &TypeEnvironment,
    grammar: &filament_exact::EffectiveId,
    exec: &mut EvalContext<'_>,
) -> Result<bool, PlanReaderError> {
    use fsl_eval::simulation::TransitionSystem;
    let initial = system.try_initial(exec).map_err(PlanReaderError::Native)?;
    for state in initial.iter() {
        let mut count = 0_usize;
        for object in state
            .state()
            .populations
            .values()
            .flat_map(|objects| objects.values())
        {
            let Some(identity) = system.type_identity(&object.type_identity) else {
                continue;
            };
            if types.conforms(&identity, grammar, exec.bounds(), exec.builder())? {
                count = count.saturating_add(1);
            }
        }
        if count != 1 {
            return Ok(false);
        }
    }
    Ok(true)
}

impl<'a, T: PlanTerms<'a>> CheckedPlanReader<'a, T> {
    /// The first internal fault an evaluation raised, if any: a plan the
    /// rules could not judge is a method failure, never an answer.
    pub fn fault(&self) -> Option<&str> {
        self.fault.as_deref()
    }

    /// The operation of `step` in the plan value's operation list.
    pub fn operation(&self, step: &ModelTransition) -> Option<&PlanOperation> {
        self.operations
            .get(step.operation())
            .and_then(|index| self.plan.shape().operations().get(*index))
    }

    /// The name of the operation `step` invokes.
    pub fn operation_name(&self, step: &ModelTransition) -> Option<&str> {
        self.operation(step).map(|operation| operation.name())
    }

    /// The timed value-form delay carried by a plan step, when the grammar is
    /// timed (FSpec FR-808).
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub fn timed_delay<'s>(&'s self, step: &'s PlanStep) -> Option<(&'s Rational, &'s str)> {
        let source = self.time_source?;
        Some((step.delay(), source.unit()))
    }

    /// The original dense native subject selected by the admitted plan.
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    pub fn dense_timed_system(&self) -> Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>> {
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
    /// The originating bound stop or the first unsupported time expression.
    #[implements("FR-1012-AC-19")]
    pub fn timed_goal_bounds(
        &self,
        exec: &EvalContext<'_>,
    ) -> Result<Vec<(bool, Rational)>, RuleStop> {
        if !self.goal_reads_time {
            return Ok(Vec::new());
        }
        plan_nodes::plan_time_boundaries(
            self.synthesis.goal_node(),
            self.plan.shape().plan(),
            self.plan.shape().step(),
            exec,
        )
        .map_err(|original| self.policy_stop(original, exec))?
        .ok_or_else(|| RuleStop::NativePolicy(PolicyStateError::UnsupportedGoalComparison))
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-262-AC-14", "FR-1012-AC-19")]
    #[implements("FR-1012-AC-17", "FSpec-FR-808-AC-2")]
    fn timed_frontier_of_prefix(
        &self,
        prefix: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<fsl_eval::simulation::model::TimedState>, RuleStop> {
        use fsl_eval::simulation::model::advance_native_plan_frontier;
        let Some((timed, first)) = self.timed.as_ref().zip(prefix.states.first()) else {
            return Ok(Vec::new());
        };
        if prefix.steps.len().checked_add(1) != Some(prefix.states.len()) {
            return Ok(Vec::new());
        }
        let initial = fsl_eval::automaton::policy_timed_initial(timed, exec)
            .map_err(|error| self.policy_stop(error, exec))?
            .map_err(|original| RuleStop::NativeConstruction(Box::new(original)))?;
        let mut frontier = Vec::new();
        for state in initial {
            if self.same_state(state.discrete(), first, exec)? {
                fsl_eval::automaton::grow_policy_storage(&mut frontier, 1, exec)
                    .map_err(|stop| self.policy_stop(stop, exec))?;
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
                timed,
                &frontier,
                step.invocation(),
                (receiver, arguments),
                post,
                step.delay(),
                exec,
            )
            .map_err(RuleStop::from)?;
        }
        Ok(frontier)
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-1012-AC-19")]
    fn same_state(
        &self,
        left: &ModelSimState,
        right: &ModelSimState,
        exec: &EvalContext<'_>,
    ) -> Result<bool, RuleStop> {
        fsl_eval::automaton::policy_states_equal(self.system, left, right, exec)
            .map_err(|error| self.policy_stop(error, exec))
    }

    #[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-1012-AC-19")]
    fn dense_delay(
        &self,
        current: &fsl_eval::simulation::model::TimedState,
        step: &PlanStep,
        post: &ModelSimState,
        exec: &mut EvalContext<'_>,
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
                exec,
            )
            .map_err(RuleStop::NativeTimed)?;
        let invariants = timed
            .invariants(current.discrete(), exec)
            .map_err(RuleStop::NativeTimed)?;
        let urgent = timed
            .is_urgent(current.discrete(), exec)
            .map_err(RuleStop::NativeTimed)?;
        let scale = fsl_eval::automaton::plan_clock_scale(timed, [], exec)
            .map_err(|error| self.policy_stop(error, exec))?;
        let mut selected: Option<(Rational, Rational, bool)> = None;
        for guarded in guards {
            if !self.same_state(guarded.post(), post, exec)? {
                continue;
            }
            for part in guarded.parts() {
                let Some((delay, infimum, attained)) =
                    least_delay(part, &invariants, current.clocks(), &scale, exec)
                        .map_err(|stop| RuleStop::from_stop(exec, stop))?
                else {
                    continue;
                };
                if urgent && !delay.is_zero() {
                    continue;
                }
                let Some(delayed) = timed
                    .delay(current, &delay, exec)
                    .map_err(RuleStop::NativeTimed)?
                else {
                    continue;
                };
                let candidates = timed
                    .steps_over_candidates(vec![guarded.clone()], &delayed, exec)
                    .map_err(RuleStop::NativeTimed)?;
                let mut reached = false;
                for (candidate, state) in candidates {
                    if self.same_state(candidate.post(), post, exec)?
                        && self.same_state(state.discrete(), post, exec)?
                    {
                        reached = true;
                        break;
                    }
                }
                let earlier = match &selected {
                    Some((kept, _, _)) => exact_ops::order(&delay, kept, exec)
                        .map_err(|stop| RuleStop::from_stop(exec, stop))?
                        .is_lt(),
                    None => true,
                };
                if reached && earlier {
                    selected = Some((delay, infimum, attained));
                }
            }
        }
        Ok(selected)
    }

    /// The plan value of `view`, its steps numbered from `first`.
    fn plan_value(
        &mut self,
        view: &PlanView<'_>,
        first: usize,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Value>, RuleStop> {
        let built = self.build_plan(view, first, None, exec)?;
        if built.is_none() {
            self.fault
                .get_or_insert_with(|| "a plan value could not be built".to_owned());
        }
        Ok(built)
    }

    /// Exact goal probability over a plan prefix's support. Each support
    /// member evaluates the authored goal against its own terminal state.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn goal_probability(
        &mut self,
        plan: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Rational, RuleStop> {
        let Some((terminal, prefix)) = plan.states.split_last() else {
            return self.whole(&Integer::zero(), exec);
        };
        if plan.scenarios.is_empty() {
            let one = self.whole(&Integer::one(), exec)?;
            return self.supported_goal(plan, prefix, terminal, &one, &[], exec);
        }
        let mut worst: Option<Rational> = None;
        for scenario in plan.scenarios {
            let mut probability = self.whole(&Integer::zero(), exec)?;
            for outcome in &scenario.outcomes {
                let held = self.supported_goal(
                    plan,
                    prefix,
                    &outcome.state,
                    &outcome.probability,
                    std::slice::from_ref(scenario),
                    exec,
                )?;
                probability =
                    exact_ops::rational(RationalArithmetic::Add(&probability, &held), exec)
                        .map_err(|stop| RuleStop::from_stop(exec, stop))?;
            }
            worst = Some(match worst {
                Some(kept)
                    if exact_ops::order(&kept, &probability, exec)
                        .map_err(|stop| RuleStop::from_stop(exec, stop))?
                        .is_le() =>
                {
                    kept
                }
                _ => probability,
            });
        }
        match worst {
            Some(worst) => Ok(worst),
            None => self.whole(&Integer::zero(), exec),
        }
    }

    /// `weight` when the authored goal holds on `prefix` followed by
    /// `terminal`, else zero. The states are bounded copies.
    fn supported_goal(
        &mut self,
        plan: &PlanView<'_>,
        prefix: &[ModelSimState],
        terminal: &ModelSimState,
        weight: &Rational,
        scenarios: &[super::types::PlanScenario],
        exec: &mut EvalContext<'_>,
    ) -> Result<Rational, RuleStop> {
        let mut states = Vec::new();
        self.reserve(&mut states, prefix.len().saturating_add(1), exec)?;
        for state in prefix.iter().chain(std::iter::once(terminal)) {
            states.push(self.copy_state(state, exec)?);
        }
        let view = PlanView {
            states: &states,
            steps: plan.steps,
            scenarios,
            probability: None,
        };
        if self.readable(self.goal_reads_final_attributes, &view, exec)? {
            if let Some(value) = self.plan_value(&view, 0, exec)? {
                if matches!(
                    self.evaluate_node(self.synthesis.goal_node(), value, exec)?,
                    Evaluated::Value(Value::Boolean(true))
                ) {
                    return self.copy_rational(weight, exec);
                }
            }
        }
        self.whole(&Integer::zero(), exec)
    }

    /// A bounded copy of `state` under the route's bounds and builder.
    fn copy_state(
        &self,
        state: &ModelSimState,
        exec: &EvalContext<'_>,
    ) -> Result<ModelSimState, RuleStop> {
        self.system
            .clone_state_with_budget(state, self.system.identity_limits(), exec)
            .map_err(|error| self.policy_stop(PolicyStateError::NativeKey(error), exec))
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
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Value>, RuleStop> {
        let shape = self.plan.shape();
        let mut states = Vec::new();
        self.reserve(&mut states, view.states.len(), exec)?;
        for state in view.states {
            let Some(value) = self.state_value(state, exec)? else {
                return Ok(None);
            };
            states.push(value);
        }
        let mut steps = Vec::new();
        self.reserve(&mut steps, view.steps.len(), exec)?;
        for (position, step) in view.steps.iter().enumerate() {
            let (Some(next_position), Some(step_index)) =
                (position.checked_add(1), first.checked_add(position))
            else {
                return Ok(None);
            };
            let (Some(before), Some(after)) = (states.get(position), states.get(next_position))
            else {
                return Ok(None);
            };
            let before = self.copy_value(before, exec)?;
            let after = self.copy_value(after, exec)?;
            let Some(value) = self.step_value(step, step_index, before, after, exec)? else {
                return Ok(None);
            };
            steps.push(value);
        }
        let steps = self.complete(
            form_collection(
                &CollectionType::new(
                    CollectionKind::Sequence,
                    ValueType::Composite(shape.step().clone()),
                    None,
                ),
                steps,
                exec.bounds(),
                exec.builder(),
            ),
            exec,
        )?;
        let Ok(length) = i64::try_from(view.steps.len()) else {
            return Ok(None);
        };
        let (Some(last), Some(initial)) = (states.last(), states.first()) else {
            return Ok(None);
        };
        let mut fields = Vec::new();
        self.reserve(&mut fields, 6, exec)?;
        fields.push(FieldValue::Present(Value::Integer(Integer::from(length))));
        fields.push(FieldValue::Present(self.copy_value(last, exec)?));
        fields.push(FieldValue::Present(self.copy_value(initial, exec)?));
        fields.push(FieldValue::Present(steps));
        if let Some(time_source) = self.time_source {
            let elapsed = match elapsed_endpoint {
                Some(endpoint) => endpoint,
                None => match self.elapsed(view, exec)? {
                    Some(elapsed) => elapsed,
                    None => return Ok(None),
                },
            };
            fields.push(FieldValue::Present(Value::Quantity(
                filament_exact::Quantity::new(
                    elapsed,
                    filament_exact::UnitId::Declared(time_source.unit_node().clone()),
                ),
            )));
        }
        if self.has_probability {
            let probability = match view.probability {
                Some(probability) => self.copy_rational(probability, exec)?,
                None => self.whole(&Integer::one(), exec)?,
            };
            fields.push(FieldValue::Present(Value::Rational(probability)));
        }
        self.complete(
            from_admitted_slots(
                shape.plan().clone(),
                fields.into_boxed_slice(),
                exec.bounds(),
                exec.builder(),
            ),
            exec,
        )
        .map(Some)
    }

    /// Exact elapsed time of a timed plan (FSpec FR-808).
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn elapsed(
        &self,
        view: &PlanView<'_>,
        exec: &EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        let Some(time_source) = self.time_source else {
            return Ok(None);
        };
        let mut sum = self.whole(&Integer::zero(), exec)?;
        for step in view.steps {
            let duration = match time_source.source() {
                filament_checked::model::temporal::TimeSourceKind::Dense => step.delay(),
                filament_checked::model::temporal::TimeSourceKind::Tick { .. } => {
                    let Some(timed) = self.timed.as_ref() else {
                        return Ok(None);
                    };
                    let tick = timed.tick_of(step.invocation().operation());
                    // A step of any other operation advances no tick time.
                    let Some(tick) = tick else {
                        continue;
                    };
                    tick
                }
            };
            sum = exact_ops::rational(RationalArithmetic::Add(&sum, duration), exec)
                .map_err(|stop| RuleStop::from_stop(exec, stop))?;
        }
        Ok(Some(sum))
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
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Value>, RuleStop> {
        let shape = self.plan.shape();
        let Some(operation) = self.operation(step) else {
            return Ok(None);
        };
        let Some((native_receiver, native_arguments)) = self.invocation_values(step, exec)? else {
            return Ok(None);
        };
        let Some((rank, variant)) = self
            .operation_enum
            .variants()
            .enumerate()
            .find(|(_, variant)| variant.case() == operation.name())
        else {
            return Ok(None);
        };
        let (Ok(rank), Some(operation_index)) = (
            u32::try_from(rank),
            self.operations.get(step.operation()).copied(),
        ) else {
            return Ok(None);
        };
        let Some(random_parameters) = self.random_parameters.get(operation_index) else {
            return Ok(None);
        };
        let carried = shape.argument_fields();
        let mut slots = Vec::new();
        self.reserve(&mut slots, carried.len(), exec)?;
        for (name, _) in carried {
            let slot = match operation
                .parameters()
                .iter()
                .position(|(parameter, _)| parameter == name)
            {
                Some(position) if random_parameters.contains(&position) => FieldValue::Absent,
                Some(position) => {
                    let Some(argument) = native_arguments.get(position) else {
                        return Ok(None);
                    };
                    FieldValue::Present(self.copy_value(argument, exec)?)
                }
                None => FieldValue::Absent,
            };
            slots.push(slot);
        }
        let arguments = self.complete(
            from_admitted_slots(
                shape.arguments().clone(),
                slots.into_boxed_slice(),
                exec.bounds(),
                exec.builder(),
            ),
            exec,
        )?;
        let receiver = if shape.receiver_type().is_some() {
            if !self.conforms(native_receiver.object_type(), operation.declaring(), exec)? {
                return Ok(None);
            }
            let Some(member) = self.receiver_member(operation, exec)? else {
                return Ok(None);
            };
            let value = Value::Reference(native_receiver.clone());
            let mut payload = Vec::new();
            self.reserve(&mut payload, 1, exec)?;
            payload.push(value);
            Some(self.complete(
                UnionValue::construct_admitted(member, payload, exec.bounds(), exec.builder()),
                exec,
            )?)
        } else {
            if step.receiver().is_some() {
                return Ok(None);
            }
            None
        };
        let Ok(index) = i64::try_from(index) else {
            return Ok(None);
        };
        let member = EnumMember::construct(variant.clone(), rank, exec.bounds(), exec.builder())
            .map_err(|stop| RuleStop::from_stop(exec, stop))?;
        let mut step_slots = Vec::new();
        self.reserve(&mut step_slots, 8, exec)?;
        step_slots.push(FieldValue::Present(Value::Integer(Integer::from(index))));
        step_slots.push(FieldValue::Present(Value::Enum(member)));
        if let Some(receiver) = receiver {
            step_slots.push(FieldValue::Present(receiver));
        }
        step_slots.push(
            step.outcome_ordinal()
                .map_or(FieldValue::Absent, |ordinal| {
                    FieldValue::Present(Value::Integer(Integer::from(ordinal)))
                }),
        );
        step_slots.push(FieldValue::Present(arguments));
        step_slots.push(FieldValue::Present(before));
        step_slots.push(FieldValue::Present(after));
        if let Some(time_source) = self.time_source {
            step_slots.push(FieldValue::Present(Value::Quantity(
                filament_exact::Quantity::new(
                    self.copy_rational(step.delay(), exec)?,
                    filament_exact::UnitId::Declared(time_source.unit_node().clone()),
                ),
            )));
        }
        self.complete(
            from_admitted_slots(
                shape.step().clone(),
                step_slots.into_boxed_slice(),
                exec.bounds(),
                exec.builder(),
            ),
            exec,
        )
        .map(Some)
    }

    /// The receiver union member of `operation`'s declaring type.
    fn receiver_member(
        &self,
        operation: &PlanOperation,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<filament_exact::UnionMember>, RuleStop> {
        let shape = self.plan.shape();
        let Some(handle) = shape.receiver_union() else {
            return Ok(None);
        };
        let Some((_, case)) = shape
            .receiver_cases()
            .iter()
            .find(|(ty, _)| ty == operation.declaring())
        else {
            return Ok(None);
        };
        let Some(declaration) = self.composite(handle, exec)? else {
            return Ok(None);
        };
        let CompositeShape::Union(members) = declaration.shape() else {
            return Ok(None);
        };
        Ok(members
            .iter()
            .find(|member| member.identifier() == case.as_str())
            .and_then(|member| member.member())
            .cloned())
    }

    /// Whether `sub` conforms to `sup`, admitted against the route.
    fn conforms(
        &self,
        sub: &filament_exact::EffectiveId,
        sup: &filament_exact::EffectiveId,
        exec: &EvalContext<'_>,
    ) -> Result<bool, RuleStop> {
        self.types
            .conforms(sub, sup, exec.bounds(), exec.builder())
            .map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// The composite declaration `key` names, admitted against the route.
    fn composite(
        &self,
        key: &filament_exact::NodeKey,
        exec: &EvalContext<'_>,
    ) -> Result<Option<&'a filament_semantic_value::declaration::CompositeDeclaration>, RuleStop>
    {
        self.types
            .composite(key, exec.bounds(), exec.builder())
            .map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// A state as the plan value's state record: each population's objects,
    /// then the attributes of the grammar's object, read when the state has
    /// exactly one.
    fn state_value(
        &self,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Value>, RuleStop> {
        let shape = self.plan.shape();
        let Some(declaration) = self.composite(shape.state(), exec)? else {
            return Ok(None);
        };
        let CompositeShape::Record(fields) = declaration.shape() else {
            return Ok(None);
        };
        let mut own = None;
        let mut grammar_objects = 0_usize;
        for objects in state.state().populations.values() {
            for object in objects.values() {
                self.poll_cancellation(exec)?;
                let Some(identity) = self.system.type_identity(&object.type_identity) else {
                    return Ok(None);
                };
                if self.conforms(&identity, shape.grammar(), exec)? {
                    grammar_objects = grammar_objects.saturating_add(1);
                    own = Some(object);
                }
            }
        }
        let own = own.filter(|_| grammar_objects == 1);
        let mut slots = Vec::new();
        self.reserve(&mut slots, fields.len(), exec)?;
        for field in fields {
            let population = shape
                .populations()
                .iter()
                .find(|population| population.field() == field.name());
            let slot = match population {
                Some(population) => {
                    let Some(record) = shape.objects().get(population.object()) else {
                        return Ok(None);
                    };
                    let objects = state.state().populations.get(population.key());
                    let mut elements = Vec::new();
                    self.reserve(
                        &mut elements,
                        objects.map_or(0, |objects| objects.len()),
                        exec,
                    )?;
                    for object in objects.into_iter().flat_map(|objects| objects.values()) {
                        let Some(value) = self.object_value(object, record, exec)? else {
                            return Ok(None);
                        };
                        elements.push(value);
                    }
                    FieldValue::Present(self.complete(
                        form_collection(
                            &CollectionType::new(
                                CollectionKind::Sequence,
                                ValueType::Composite(record.clone()),
                                None,
                            ),
                            elements,
                            exec.bounds(),
                            exec.builder(),
                        ),
                        exec,
                    )?)
                }
                None => match own {
                    Some(object) => self
                        .attribute(object, field.name(), exec)?
                        .map_or(FieldValue::Absent, FieldValue::Present),
                    None => FieldValue::Absent,
                },
            };
            slots.push(slot);
        }
        self.complete(
            from_admitted_slots(
                shape.state().clone(),
                slots.into_boxed_slice(),
                exec.bounds(),
                exec.builder(),
            ),
            exec,
        )
        .map(Some)
    }

    fn object_value(
        &self,
        object: &StateObject,
        record: &filament_exact::NodeKey,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Value>, RuleStop> {
        let Some(declaration) = self.composite(record, exec)? else {
            return Ok(None);
        };
        let CompositeShape::Record(fields) = declaration.shape() else {
            return Ok(None);
        };
        let mut slots = Vec::new();
        self.reserve(&mut slots, fields.len(), exec)?;
        for field in fields {
            slots.push(
                self.attribute(object, field.name(), exec)?
                    .map_or(FieldValue::Absent, FieldValue::Present),
            );
        }
        self.complete(
            from_admitted_slots(
                record.clone(),
                slots.into_boxed_slice(),
                exec.bounds(),
                exec.builder(),
            ),
            exec,
        )
        .map(Some)
    }

    /// A bounded copy of the value `object` holds for its attribute `name`.
    fn attribute(
        &self,
        object: &StateObject,
        name: &str,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Value>, RuleStop> {
        let Some(declared) = self.system.fields_of(&object.type_identity) else {
            return Ok(None);
        };
        let Some(field) = declared.iter().find(|field| field.name == name) else {
            return Ok(None);
        };
        object
            .fields
            .get(&field.key)
            .map(|value| self.copy_value(value, exec))
            .transpose()
    }

    /// A copy of `value` admitted against the route's bounds and builder.
    fn copy_value(&self, value: &Value, exec: &EvalContext<'_>) -> Result<Value, RuleStop> {
        value
            .checked_copy(exec.bounds(), exec.builder())
            .map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// A copy of `value` admitted against the route's bounds and builder.
    fn copy_rational(
        &self,
        value: &Rational,
        exec: &EvalContext<'_>,
    ) -> Result<Rational, RuleStop> {
        exact_ops::copy_rational(value, exec).map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// The whole rational `value`.
    fn whole(&self, value: &Integer, exec: &EvalContext<'_>) -> Result<Rational, RuleStop> {
        exact_ops::whole(value, exec).map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// The completed value of a kernel constructor, or its stop.
    fn complete(&self, outcome: Outcome<Value>, exec: &EvalContext<'_>) -> Result<Value, RuleStop> {
        exact_ops::complete(outcome).map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// Admit `extra` more entries of `values` against the route's builder.
    fn reserve<V>(
        &self,
        values: &mut Vec<V>,
        extra: usize,
        exec: &EvalContext<'_>,
    ) -> Result<(), RuleStop> {
        exact_ops::growth(values, extra, exec).map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// Literal and implicit objective values can return without a visit, so
    /// observe cancellation and the deadline here.
    fn poll_cancellation(&self, exec: &EvalContext<'_>) -> Result<(), RuleStop> {
        exec.poll().map_err(RuleStop::from)
    }

    #[implements("FSpec-FR-802-AC-7", "FR-1011-AC-2")]
    fn evaluate_node(
        &mut self,
        node: T::Node,
        plan: Value,
        exec: &mut EvalContext<'_>,
    ) -> Result<Evaluated, RuleStop> {
        self.poll_cancellation(exec)?;
        let slots = self.synthesis.frame_slots(node).ok_or_else(|| {
            self.fault
                .get_or_insert_with(|| "a plan expression frame extent is invalid".to_owned());
            RuleStop::Cancelled(filament_exact::CancelCause::Requested)
        })?;
        let mut frame = Vec::new();
        self.policy_capacity(&mut frame, slots, exec)?;
        frame.extend(std::iter::repeat_with(|| None).take(slots));
        let Some(slot) = frame.get_mut(self.synthesis.candidate_slot()) else {
            self.fault
                .get_or_insert_with(|| "a plan expression candidate slot is invalid".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        *slot = Some(plan);
        let evaluation = self.synthesis.evaluate(&self.context, node, frame, exec);
        match evaluation {
            Ok(evaluation) => match evaluation.outcome {
                filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
                    Ok(Evaluated::Value(value))
                }
                filament_eval::FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Undefined(_),
                ))) => Ok(Evaluated::Undefined),
                filament_eval::FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Refused(_),
                ))) => {
                    self.fault.get_or_insert_with(|| {
                        "a checked plan expression refused evaluation".to_owned()
                    });
                    Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                }
                filament_eval::FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => {
                    Err(RuleStop::from_stop(exec, stop))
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
    fn policy_stop(&self, error: PolicyStateError, exec: &EvalContext<'_>) -> RuleStop {
        match error {
            PolicyStateError::Invalid => RuleStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "plan-policy", "the-original-policy-representation-is-valid",
                ),
            ),
            PolicyStateError::IdentityLimit { value } => RuleStop::IdentityLimit { value },
            PolicyStateError::Stopped(stop) => RuleStop::from(Box::new(stop)),
            PolicyStateError::NativeKey(fsl_eval::simulation::model::ModelKeyError::Stopped(
                stop,
            )) => RuleStop::from(Box::new(stop)),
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
                let stop = fsl_eval::simulation::ExpansionFailure::allocation(requested);
                RuleStop::NativeConstruction(Box::new(stop))
            }
            other => RuleStop::NativePolicy(other),
        }
    }

    /// Poll the caller's execution context at a policy traversal point.
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn policy_visit(&self, exec: &EvalContext<'_>) -> Result<(), RuleStop> {
        admit_visit(exec).map_err(RuleStop::from)
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn policy_capacity<V>(
        &mut self,
        values: &mut Vec<V>,
        extra: usize,
        exec: &EvalContext<'_>,
    ) -> Result<(), RuleStop> {
        fsl_eval::automaton::grow_policy_storage(values, extra, exec)
            .map_err(|error| self.policy_stop(error, exec))
    }

    fn compiled_policy(
        &mut self,
        index: usize,
        exec: &mut EvalContext<'_>,
    ) -> Result<StepPolicy, RuleStop> {
        while self.policy_cache.len() <= index {
            let policy = self
                .policies
                .get(self.policy_cache.len())
                .and_then(|node| StepPolicy::new(node.clause()))
                .ok_or(RuleStop::Cancelled(filament_exact::CancelCause::Requested))?;
            let mut cache = std::mem::take(&mut self.policy_cache);
            self.policy_capacity(&mut cache, 1, exec)?;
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
        exec: &mut EvalContext<'_>,
    ) -> Result<PreparedClauseLetters<'a, 'a>, RuleStop> {
        self.policy_visit(exec)?;
        if let Some(letters) = self.policy_letters.get_mut(index).and_then(Option::take) {
            return Ok(letters);
        }
        let prepared = match self.system.prepare_plan_clause_letters(node, exec) {
            Ok(letters) => letters,
            Err(fsl_eval::simulation::model::LettersPreparationError::Policy(error)) => {
                return Err(self.policy_stop(error, exec));
            }
            Err(fsl_eval::simulation::model::LettersPreparationError::Admission(error)) => {
                return Err(RuleStop::Letters(error));
            }
        };
        while self.policy_letters.len() <= index {
            let mut cache = std::mem::take(&mut self.policy_letters);
            let admitted = self
                .policy_capacity(&mut cache, 1, exec)
                .and_then(|()| self.policy_visit(exec));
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
        exec: &mut EvalContext<'_>,
    ) -> Result<MonitorStep, RuleStop> {
        if self.policy_instances.is_none() {
            let _ = self.has_empty_policy_instance(exec)?;
        }
        let cached = self.policy_instances.take().ok_or_else(|| {
            RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "plan-policy",
                "native-policy-instances-are-prepared",
            ))
        })?;
        let result = (|| {
            let policy = self.compiled_policy(index, exec)?;
            let node = self
                .policies
                .get(index)
                .copied()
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
                        "plan-policy",
                        "monitor-retains-its-actual-claim-and-binder",
                    ))
                })?;
                let mut contexts = Vec::new();
                self.policy_capacity(&mut contexts, instances.len(), exec)?;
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
                    policy.admit_source_monitor(instances.len(), bytes, exec)
                } else {
                    match contexts.as_deref() {
                        Some(contexts) => policy.admit(contexts, bytes, exec),
                        None => {
                            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                        }
                    }
                };
                admitted.map_err(|error| self.policy_stop(error, exec))?
            } else {
                Vec::new()
            };
            let prepared = self.prepared_policy_letters(index, node, exec)?;
            let letters = prepared.reader();
            let result = (|| {
                letters.begin_position(state, exec)?;
                let mut after = Vec::new();
                self.policy_capacity(&mut after, instances.len(), exec)?;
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
                        let reading = letters.atom(policy.atom(), instance, state, exec);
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
                            Err(AtomStop::Stopped(stop)) => {
                                return Err(RuleStop::from(Box::new(stop)));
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
                                return Err(RuleStop::NativeConstruction(Box::new(original)));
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
                            .terminal(old, holds, exec)
                            .map_err(|error| self.policy_stop(error, exec))?
                        {
                            return Ok(MonitorStep::Reject);
                        }
                    } else {
                        let next = policy
                            .advance(old, holds, exec)
                            .map_err(|error| self.policy_stop(error, exec))?;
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
                    policy.encode_source_monitor(instances.len(), &after, exec)
                } else {
                    match contexts.as_deref() {
                        Some(contexts) => policy.encode(contexts, &after, exec),
                        None => {
                            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
                        }
                    }
                }
                .map_err(|error| self.policy_stop(error, exec))?;
                Ok(MonitorStep::Continue(encoded))
            })();
            drop(letters);
            let Some(policy_letters) = self.policy_letters.get_mut(index) else {
                return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
            };
            *policy_letters = Some(prepared);
            result
        })();
        self.policy_instances = Some(cached);
        result
    }

    /// The states a policy monitor has read.
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn prefix(
        &mut self,
        monitor: &[u8],
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelSimState>, RuleStop> {
        let prefix = <[u8; 8]>::try_from(monitor).ok().and_then(|id| {
            self.traces
                .get(usize::try_from(u64::from_le_bytes(id)).ok()?)
        });
        let Some(prefix) = prefix else {
            self.fault
                .get_or_insert_with(|| "a policy monitor id is unknown".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        let result = fsl_eval::automaton::copy_policy_trace(self.system, prefix, exec);
        result.map_err(|error| self.policy_stop(error, exec))
    }

    #[implements("FR-1012-AC-19")]
    fn policy_temporal_stop(&self, stop: RuleStop) -> RuleStop {
        let RuleStop::Temporal(refusal) = stop else {
            return stop;
        };
        match refusal {
            fsl_eval::temporal::TemporalRefusal::Fault(fault) => RuleStop::Fault(fault),
            fsl_eval::temporal::TemporalRefusal::NativeConstruction(outcome) => match *outcome {
                fsl_eval::simulation::model::ClauseOutcome::KernelStopped(stop) => {
                    RuleStop::from(Box::new(stop))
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
        exec: &mut EvalContext<'_>,
    ) -> Result<bool, RuleStop> {
        use fsl_eval::temporal::TemporalOutcome;
        if self.is_dense_policy(policy) {
            return if closed {
                Err(fsl_eval::automaton::AutomatonError::Invariant {
                    invariant: "dense-terminal-policy-uses-original-schedule-product",
                }
                .into())
            } else {
                Ok(true)
            };
        }
        if self.policy_instances.is_none() {
            let _ = self.has_empty_policy_instance(exec)?;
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
            let prepared = self.prepared_policy_letters(policy, node, exec)?;
            let outcome = if node.clause().profile() == TemporalProfile::Timed {
                let timed = self.timed.as_ref().ok_or(PolicyStateError::Invalid)?;
                let period = if closed {
                    let period = timed.tick_period().ok_or(PolicyStateError::Invalid)?;
                    Some(
                        fsl_eval::automaton::copy_policy_delay(period, exec)
                            .map_err(|error| self.policy_stop(error, exec))?,
                    )
                } else {
                    None
                };
                let trace = fsl_eval::automaton::policy_tick_trace(stamps, period, exec)
                    .map_err(|error| self.policy_stop(error, exec))??;
                fsl_eval::simulation::model::read_prepared_tick_plan_clause::<RuleStop>(
                    &prepared, instances, states, &trace, exec,
                )
            } else {
                read_prepared_plan_clause::<RuleStop>(&prepared, instances, states, closed, exec)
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
                TemporalOutcome::Incomplete(record) => Err(record.into()),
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
        exec: &mut EvalContext<'_>,
    ) -> Result<MonitorStep, RuleStop> {
        if self.reads_policy_time(policy) {
            fsl_eval::automaton::append_policy_stamp(&mut stamps, elapsed, exec)
                .map_err(|error| self.policy_stop(error, exec))?;
        }
        let appended =
            fsl_eval::automaton::append_policy_state(self.system, &mut prefix, state, exec);
        appended.map_err(|error| self.policy_stop(error, exec))?;
        if !self.history_reading(policy, &prefix, &stamps, false, exec)? {
            return Ok(MonitorStep::Reject);
        }
        let retained = fsl_eval::automaton::retain_policy_trace(
            self.system,
            policy,
            prefix,
            stamps,
            &mut self.traces,
            &mut self.trace_ids,
            exec,
        );
        retained
            .map(MonitorStep::Continue)
            .map_err(|error| self.policy_stop(error, exec))
    }

    fn reads_policy_time(&self, policy: usize) -> bool {
        !self.is_dense_policy(policy)
            && self
                .policies
                .get(policy)
                .is_some_and(|node| node.clause().profile() == TemporalProfile::Timed)
    }

    fn policy_stamps(
        &self,
        policy: usize,
        monitor: &[u8],
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<Rational>, RuleStop> {
        if !self.reads_policy_time(policy) {
            return Ok(Vec::new());
        }
        fsl_eval::automaton::copy_policy_stamps(policy, monitor, &self.trace_ids, exec)
            .map_err(|error| self.policy_stop(error, exec))
    }

    #[implements("FSpec-FR-802-AC-7")]
    fn step_cost_value(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Value>, RuleStop> {
        self.poll_cancellation(exec)?;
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
        if !self.readable(self.objective_reads_final_attributes, &one, exec)? {
            return Ok(None);
        }
        let Some(value) = self.plan_value(&one, index, exec)? else {
            return Ok(None);
        };
        Ok(
            match self.evaluate_node(plan_nodes::step_sum_node(body), value, exec)? {
                Evaluated::Value(value) => Some(value),
                Evaluated::Undefined => None,
            },
        )
    }

    /// The exact value of an objective evaluation.
    fn exact(
        &self,
        value: &Value,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        let exact = match value {
            Value::Integer(value) => exact_ops::whole(value, exec),
            Value::Rational(value) => exact_ops::copy_rational(value, exec),
            Value::Decimal(value) => value
                .representation()
                .to_rational(exec.bounds(), exec.builder()),
            Value::Quantity(value) => exact_ops::copy_rational(value.magnitude(), exec),
            Value::Float(value) if !value.is_nan() => {
                exact_ops::whole(&Integer::from(value.total_order_key()), exec)
            }
            _ => return Ok(None),
        };
        exact
            .map(Some)
            .map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    fn invocation_values<'s>(
        &self,
        step: &'s PlanStep,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<(&'s filament_exact::ObjectReference, &'s [Value])>, RuleStop> {
        let (Some(operation), Some((receiver, arguments))) =
            (self.operation(step), step.native_values())
        else {
            return Ok(None);
        };
        if arguments.len() != operation.parameters().len()
            || !self.conforms(receiver.object_type(), operation.declaring(), exec)?
        {
            return Ok(None);
        }
        for ((_, declared), value) in operation.parameters().iter().zip(arguments) {
            let admitted = match (declared, value) {
                (ValueType::Reference(target), Value::Reference(reference)) => {
                    self.conforms(reference.object_type(), target, exec)?
                }
                _ => declared
                    .admits(value, exec.bounds(), exec.builder())
                    .map_err(|stop| RuleStop::from_stop(exec, stop))?,
            };
            if !admitted {
                return Ok(None);
            }
        }
        Ok(Some((receiver, arguments)))
    }

    /// The state-attribute reads need exactly one object of the grammar's
    /// type in the state they read; without one, the evaluation is undefined.
    fn readable(
        &self,
        reads_attributes: bool,
        view: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<bool, RuleStop> {
        if !reads_attributes {
            return Ok(true);
        }
        let grammar = self.plan.shape().grammar();
        for state in view.states {
            let mut count = 0_usize;
            for object in state
                .state()
                .populations
                .values()
                .flat_map(|objects| objects.values())
            {
                self.poll_cancellation(exec)?;
                if let Some(identity) = self.system.type_identity(&object.type_identity) {
                    if self.conforms(&identity, grammar, exec)? {
                        count = count.saturating_add(1);
                    }
                }
            }
            if count != 1 {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// The earliest admitted delay of one guard part under `invariants`: the
/// candidate delay, its infimum, and whether the infimum is attained. An open
/// lower bound takes the midpoint of the first half grid cell above it.
#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn least_delay(
    guard: &[fsl_eval::simulation::model::PlaceConstraint],
    invariants: &[fsl_eval::simulation::model::PlaceConstraint],
    clocks: &fsl_eval::simulation::model::ClockValuation,
    grid_scale: &Integer,
    exec: &EvalContext<'_>,
) -> Result<Option<(Rational, Rational, bool)>, Stop> {
    let mut lower = (exact_ops::whole(&Integer::zero(), exec)?, true);
    let mut upper: Option<(Rational, bool)> = None;
    let mut equal: Option<Rational> = None;
    for constraint in guard.iter().chain(invariants) {
        exec.bounds().poll()?;
        let Some(clock) = clocks.get(constraint.place()) else {
            return Ok(None);
        };
        let delay = exact_ops::rational(
            RationalArithmetic::Subtract(constraint.bound(), clock),
            exec,
        )?;
        match constraint.op() {
            ClockOp::Greater => update_lower(&mut lower, delay, false, exec)?,
            ClockOp::GreaterOrEqual => update_lower(&mut lower, delay, true, exec)?,
            ClockOp::Less => update_upper(&mut upper, delay, false, exec)?,
            ClockOp::LessOrEqual => update_upper(&mut upper, delay, true, exec)?,
            ClockOp::Equal => match &equal {
                Some(previous) if previous != &delay => return Ok(None),
                Some(_) => {}
                None => equal = Some(delay),
            },
        }
    }
    if lower.0.numerator().is_negative() {
        lower = (exact_ops::whole(&Integer::zero(), exec)?, true);
    }
    let (candidate, infimum, attained) = if let Some(equal) = equal {
        if equal.numerator().is_negative() {
            return Ok(None);
        }
        (exact_ops::copy_rational(&equal, exec)?, equal, true)
    } else if lower.1 {
        let infimum = exact_ops::copy_rational(&lower.0, exec)?;
        (exact_ops::copy_rational(&lower.0, exec)?, infimum, true)
    } else {
        let two = Integer::from(2_u64);
        let denominator = exact_ops::integer(IntegerArithmetic::Multiply(grid_scale, &two), exec)?;
        let midpoint = exact_ops::ratio(&Integer::one(), &denominator, exec)?;
        let candidate = exact_ops::rational(RationalArithmetic::Add(&lower.0, &midpoint), exec)?;
        (candidate, exact_ops::copy_rational(&lower.0, exec)?, false)
    };
    match exact_ops::order(&candidate, &lower.0, exec)? {
        core::cmp::Ordering::Less => return Ok(None),
        core::cmp::Ordering::Equal if !lower.1 => return Ok(None),
        _ => {}
    }
    if let Some((bound, closed)) = &upper {
        match exact_ops::order(&candidate, bound, exec)? {
            core::cmp::Ordering::Greater => return Ok(None),
            core::cmp::Ordering::Equal if !closed => return Ok(None),
            _ => {}
        }
    }
    Ok(Some((candidate, infimum, attained)))
}

#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn update_lower(
    lower: &mut (Rational, bool),
    value: Rational,
    closed: bool,
    exec: &EvalContext<'_>,
) -> Result<(), Stop> {
    match exact_ops::order(&value, &lower.0, exec)? {
        core::cmp::Ordering::Greater => *lower = (value, closed),
        core::cmp::Ordering::Equal => lower.1 &= closed,
        core::cmp::Ordering::Less => {}
    }
    Ok(())
}

#[implements("FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn update_upper(
    upper: &mut Option<(Rational, bool)>,
    value: Rational,
    closed: bool,
    exec: &EvalContext<'_>,
) -> Result<(), Stop> {
    let Some((bound, is_closed)) = upper.as_mut() else {
        *upper = Some((value, closed));
        return Ok(());
    };
    match exact_ops::order(&value, bound, exec)? {
        core::cmp::Ordering::Less => *upper = Some((value, closed)),
        core::cmp::Ordering::Equal => *is_closed &= closed,
        core::cmp::Ordering::Greater => {}
    }
    Ok(())
}

impl<'a, T: PlanTerms<'a>> PlanRules for CheckedPlanReader<'a, T> {
    fn dense_timed_system(&self) -> Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>> {
        CheckedPlanReader::dense_timed_system(self)
    }

    fn minimizes_elapsed(&self) -> bool {
        self.direction == Direction::Minimize
            && self.synthesis.objective_node().is_some_and(|node| {
                plan_nodes::elapsed_objective_increases(node, self.plan.shape().plan())
            })
    }

    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    fn objective_at_elapsed(
        &mut self,
        plan: &PlanView<'_>,
        endpoint: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Rational, RuleStop> {
        self.poll_cancellation(exec)?;
        let elapsed = fsl_eval::automaton::copy_policy_delay(endpoint, exec)
            .map_err(|stop| self.policy_stop(stop, exec))?;
        let input = match self.synthesis.objective_node() {
            Some(_) => self.build_plan(plan, 0, Some(elapsed), exec)?,
            None => None,
        };
        if let Some((original, input)) = self.synthesis.objective_node().zip(input) {
            if let Evaluated::Value(Value::Quantity(value)) =
                self.evaluate_node(original, input, exec)?
            {
                return fsl_eval::automaton::copy_policy_delay(value.magnitude(), exec)
                    .map_err(|stop| self.policy_stop(stop, exec));
            }
        }
        Err(fsl_eval::automaton::AutomatonError::Invariant {
            invariant: "admitted-elapsed-affine-objective-has-an-exact-endpoint",
        }
        .into())
    }

    type StepKey = CheckedPlanStepKey;

    #[implements("FR-1012-AC-20")]
    fn compare_step_keys(
        &mut self,
        left: &Self::StepKey,
        right: &Self::StepKey,
        exec: &mut EvalContext<'_>,
    ) -> Result<std::cmp::Ordering, RuleStop> {
        let delay = match (&left.delay, &right.delay) {
            (Some(left), Some(right)) => exact_ops::order(left, right, &*exec)
                .map_err(|stop| RuleStop::from_stop(exec, stop))?,
            (left, right) => left.is_some().cmp(&right.is_some()),
        };
        Ok(delay
            .then_with(|| left.operation.cmp(&right.operation))
            .then_with(|| left.receiver.cmp(&right.receiver))
            .then_with(|| left.arguments.cmp(&right.arguments)))
    }

    fn direction(&self) -> Direction {
        self.direction
    }

    fn objective_kind(&self) -> ObjectiveKind {
        self.kind
    }

    fn merges_prefixes(&self) -> bool {
        self.merges
    }

    #[implements("FR-1012-AC-20")]
    fn step_key(
        &mut self,
        step: &PlanStep,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self::StepKey, RuleStop> {
        let delay = if self.timed.is_some() {
            let copied = fsl_eval::automaton::copy_policy_delay(step.delay(), exec);
            Some(copied.map_err(|error| self.policy_stop(error, exec))?)
        } else {
            None
        };
        let operation = self.operations.get(step.operation()).copied();
        let values = match step.scheduled_identity() {
            Some(identity) => Some((&identity.receiver, identity.arguments.as_slice())),
            None => self.invocation_values(step, exec)?,
        };
        let mut key = None;
        if let Some((operation, (receiver, arguments))) = operation.zip(values) {
            let mut keys = Vec::new();
            exact_ops::growth(&mut keys, arguments.len(), &*exec)
                .map_err(|stop| RuleStop::from_stop(exec, stop))?;
            for argument in arguments {
                match ArgumentKey::of(argument, exec)
                    .map_err(|stop| RuleStop::from_stop(exec, stop))?
                {
                    Some(argument) => keys.push(argument),
                    None => break,
                }
            }
            if keys.len() == arguments.len() {
                key = Some(CheckedPlanStepKey {
                    delay,
                    operation,
                    receiver: copy_object_reference(receiver, exec)
                        .map_err(|stop| RuleStop::from_stop(exec, stop))?,
                    arguments: keys,
                });
            }
        }
        key.ok_or_else(|| {
            self.fault.get_or_insert_with(|| {
                "a native plan step has no admitted typed invocation values".to_owned()
            });
            RuleStop::Cancelled(filament_exact::CancelCause::Requested)
        })
    }

    fn copy_step_key(
        &self,
        key: &Self::StepKey,
        exec: &EvalContext<'_>,
    ) -> Result<Self::StepKey, RuleStop> {
        let delay = key
            .delay
            .as_ref()
            .map(|delay| exact_ops::copy_rational(delay, exec))
            .transpose()
            .map_err(|stop| RuleStop::from_stop(exec, stop))?;
        let receiver = copy_object_reference(&key.receiver, exec)
            .map_err(|stop| RuleStop::from_stop(exec, stop))?;
        let mut arguments = Vec::new();
        exact_ops::growth(&mut arguments, key.arguments.len(), exec)
            .map_err(|stop| RuleStop::from_stop(exec, stop))?;
        for argument in &key.arguments {
            arguments.push(
                argument
                    .checked_copy(exec)
                    .map_err(|stop| RuleStop::from_stop(exec, stop))?,
            );
        }
        Ok(CheckedPlanStepKey {
            delay,
            operation: key.operation,
            receiver,
            arguments,
        })
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-262-AC-14")]
    fn prepare_step(
        &mut self,
        prefix: &PlanView<'_>,
        step: &PlanStep,
        post: &ModelSimState,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<PlanStep>, RuleStop> {
        if self.timed.is_none() {
            return step
                .copy(self.system, &*exec)
                .map(Some)
                .map_err(|error| self.policy_stop(error, exec));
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
                    exec,
                );
                let elapsed = elapsed.map_err(|error| self.policy_stop(error, exec))?;
                Some((self.whole(&Integer::zero(), exec)?, elapsed, true))
            }
            filament_checked::model::temporal::TimeSourceKind::Dense => {
                if self.dense_timed_system().is_some() {
                    return step
                        .copy(self.system, &*exec)
                        .map(Some)
                        .map_err(|error| self.policy_stop(error, exec));
                }
                let frontier = self.timed_frontier_of_prefix(prefix, exec)?;
                if frontier.is_empty() {
                    self.fault
                        .get_or_insert_with(|| "a timed plan prefix cannot be replayed".to_owned());
                    return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
                }
                let mut best = None;
                for current in &frontier {
                    if let Some(candidate) = self.dense_delay(current, step, post, exec)? {
                        let earlier = match &best {
                            Some((kept, _, _)) => exact_ops::order(&candidate.0, kept, &*exec)
                                .map_err(|stop| RuleStop::from_stop(exec, stop))?
                                .is_lt(),
                            None => true,
                        };
                        if earlier {
                            best = Some(candidate);
                        }
                    }
                }
                best
            }
        };
        let Some((delay, infimum, attained)) = timed else {
            return Ok(None);
        };
        let copied = step
            .copy(self.system, &*exec)
            .map_err(|error| self.policy_stop(error, exec))?;
        Ok(Some(copied.with_timed_objective(delay, infimum, attained)))
    }

    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
    fn prepare_replayed_step(
        &mut self,
        prefix: &PlanView<'_>,
        step: &PlanStep,
        post: &ModelSimState,
        delay: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<PlanStep>, RuleStop> {
        if self.timed.is_none() {
            if step.delay() != delay {
                return Ok(None);
            }
            return step
                .copy(self.system, &*exec)
                .map(Some)
                .map_err(|error| self.policy_stop(error, exec));
        }
        let frontier = self.timed_frontier_of_prefix(prefix, exec)?;
        let Some(timed) = self.timed.as_ref() else {
            return Ok(None);
        };
        let Some((receiver, arguments)) = step.native_values() else {
            return Ok(None);
        };
        if fsl_eval::simulation::model::advance_native_plan_frontier(
            timed,
            &frontier,
            step.invocation(),
            (receiver, arguments),
            post,
            delay,
            exec,
        )
        .map_err(RuleStop::from)?
        .is_empty()
        {
            return Ok(None);
        }
        let exact = fsl_eval::automaton::copy_policy_delay(delay, exec)
            .map_err(|error| self.policy_stop(error, exec))?;
        let copied = step
            .copy(self.system, &*exec)
            .map_err(|error| self.policy_stop(error, exec))?;
        Ok(Some(copied.with_delay(exact)))
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-1012-AC-19")]
    fn objective_bound(
        &self,
        plan: &PlanView<'_>,
        exec: &EvalContext<'_>,
    ) -> Result<Option<(Rational, bool)>, RuleStop> {
        if !self.objective_is_elapsed {
            return Ok(None);
        }
        let mut sum = self.whole(&Integer::zero(), exec)?;
        let mut attained = true;
        for step in plan.steps {
            let Some((bound, step_attained)) = step.objective_bound() else {
                return Ok(None);
            };
            sum = exact_ops::rational(RationalArithmetic::Add(&sum, bound), exec)
                .map_err(|stop| RuleStop::from_stop(exec, stop))?;
            attained &= step_attained;
        }
        Ok(Some((sum, attained)))
    }

    fn native_operations(&self) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        Some(self.native_operations.clone())
    }

    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn probabilistic(&self) -> bool {
        self.has_probability
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
    fn native_timed_guards(
        &self,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>> {
        self.native_timed_guards.clone()
    }

    fn policy_states(&mut self, exec: &mut EvalContext<'_>) -> Result<Vec<Vec<u8>>, RuleStop> {
        let mut states = Vec::new();
        self.policy_capacity(&mut states, self.policies.len(), exec)?;
        Ok(states)
    }

    fn copy_policy_states(
        &mut self,
        monitors: &[Vec<u8>],
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<Vec<u8>>, RuleStop> {
        if !self.positive_policies || monitors.is_empty() {
            return super::types::copy_monitors(monitors, &*exec)
                .map_err(|stop| RuleStop::from_stop(exec, stop));
        }
        StepPolicy::copy_states(monitors, exec).map_err(|error| self.policy_stop(error, exec))
    }

    fn compare_policy_states(
        &mut self,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
        exec: &mut EvalContext<'_>,
    ) -> Result<std::cmp::Ordering, RuleStop> {
        if !self.positive_policies || self.policies.is_empty() {
            return Ok(left.cmp(right));
        }
        StepPolicy::compare_states(left, right, exec).map_err(|error| self.policy_stop(error, exec))
    }

    fn push_policy_index(
        &mut self,
        bucket: &mut Vec<usize>,
        node: usize,
        exec: &mut EvalContext<'_>,
    ) -> Result<(), RuleStop> {
        if self.positive_policies && !self.policies.is_empty() {
            self.policy_visit(exec)?;
        }
        self.policy_capacity(bucket, 1, exec)?;
        bucket.push(node);
        Ok(())
    }

    fn policy_count(&self) -> usize {
        self.policies.len()
    }

    #[implements("FR-1012-AC-11")]
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    fn has_empty_policy_instance(&mut self, exec: &mut EvalContext<'_>) -> Result<bool, RuleStop> {
        self.prepare_timed_policies(exec)?;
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
            let over = &policy.clause().over().1;
            let instances = if matches!(over, ValueType::Reference(_)) {
                let instances = self
                    .system
                    .instances_with_context(over, exec)
                    .map_err(|error| self.policy_stop(error, exec))?;
                has_empty |= instances.is_empty();
                Some(instances)
            } else {
                None
            };
            self.policy_capacity(&mut policy_instances, 1, exec)?;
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
        exec: &mut EvalContext<'_>,
    ) -> Result<MonitorStep, RuleStop> {
        if self.canonical_policies {
            if let Some(letters) = self.policy_letters.get_mut(policy) {
                *letters = None;
            }
            self.canonical_policy(policy, None, state, false, exec)
        } else {
            let zero = self.whole(&Integer::zero(), exec)?;
            self.advance(policy, Vec::new(), Vec::new(), state, &zero, exec)
        }
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
    fn policy_elapsed<'step>(
        &mut self,
        policy: usize,
        step: &'step PlanStep,
        exec: &mut EvalContext<'_>,
    ) -> Result<Lent<'step, Rational>, RuleStop> {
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
            return Ok(Lent::Borrowed(step.delay()));
        }
        let timed = self.timed.as_ref().ok_or_else(|| {
            RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "plan-policy",
                "timed-policy-retains-original-time-source",
            ))
        })?;
        let elapsed =
            fsl_eval::automaton::policy_tick_duration(timed, step.invocation().operation(), exec);
        elapsed
            .map(Lent::Owned)
            .map_err(|error| self.policy_stop(error, exec))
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
        exec: &mut EvalContext<'_>,
    ) -> Result<MonitorStep, RuleStop> {
        if self.canonical_policies {
            return self.canonical_policy(policy, Some(monitor), state, false, exec);
        }
        let prefix = self.prefix(monitor, exec)?;
        let stamps = self.policy_stamps(policy, monitor, exec)?;
        self.advance(policy, prefix, stamps, state, elapsed, exec)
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
        exec: &mut EvalContext<'_>,
    ) -> Result<bool, RuleStop> {
        if self.canonical_policies {
            return Ok(matches!(
                self.canonical_policy(policy, Some(monitor), last, true, exec)?,
                MonitorStep::Continue(_)
            ));
        }
        let states = self.prefix(monitor, exec)?;
        if plan.steps.len().checked_add(1) != Some(states.len()) {
            return Err(RuleStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "plan-policy",
                    "the-policy-history-matches-the-original-completed-plan",
                ),
            ));
        }
        let stamps = self.policy_stamps(policy, monitor, exec)?;
        if self.reads_policy_time(policy) {
            let timed = self.timed.as_ref().ok_or(PolicyStateError::Invalid)?;
            let original_last = states.last().ok_or(PolicyStateError::Invalid)?;
            if !fsl_eval::automaton::policy_plan_quiescence(timed, original_last, exec)
                .map_err(|error| self.policy_stop(error, exec))?
                .map_err(RuleStop::NativeTimed)?
            {
                return Ok(false);
            }
        }
        self.history_reading(policy, &states, &stamps, true, exec)
    }

    fn goal(&mut self, plan: &PlanView<'_>, exec: &mut EvalContext<'_>) -> Result<bool, RuleStop> {
        let probability = self.goal_probability(plan, exec)?;
        if self.objective_reads_probability {
            Ok(probability.numerator() > &Integer::zero())
        } else {
            Ok(probability.numerator() == probability.denominator())
        }
    }

    fn step_cost(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        match self.step_cost_value(plan, index, exec)? {
            Some(value) => self.exact(&value, exec),
            None => Ok(None),
        }
    }

    fn step_cost_typed(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<StepTotal>, RuleStop> {
        let Some(value) = self.step_cost_value(plan, index, exec)? else {
            return Ok(None);
        };
        Ok(self.exact(&value, exec)?.map(|exact| {
            fsl_replay_base::plan_certificate::types::vocabulary::retained_step(exact, value)
        }))
    }

    #[implements("FSpec-FR-802-AC-7")]
    fn extend_step_sum(
        &mut self,
        plan: &PlanView<'_>,
        total: &StepTotal,
        cost: &StepTotal,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<StepTotal>, RuleStop> {
        use fsl_eval::value::collections::{self, ValueCollectionHalt as Halt};
        let Some(index) = plan.steps.len().checked_sub(1) else {
            return Ok(None);
        };
        let Some(summand) =
            fsl_replay_base::plan_certificate::types::vocabulary::retained_value(cost)
                .map(|value| self.copy_value(value, exec))
                .transpose()?
        else {
            self.fault
                .get_or_insert_with(|| "an exact step cost lost its admitted payload".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        };
        if index > 0
            && fsl_replay_base::plan_certificate::types::vocabulary::retained_value(total).is_none()
        {
            self.fault
                .get_or_insert_with(|| "a typed step total lost its admitted payload".to_owned());
            return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
        }
        let integer = ValueType::Integer;
        let value_type = match self.synthesis.objective_node() {
            Some(body) => plan_nodes::step_sum_node(body).value_type(),
            None => &integer,
        };
        let carried = fsl_replay_base::plan_certificate::types::vocabulary::retained_value(total)
            .map(|value| self.copy_value(value, exec))
            .transpose()?;
        let added = collections::sum_exact(value_type, carried, summand, exec);
        let retained = match added {
            Some(Ok((value, _loss))) => Ok(value),
            Some(Err(stop)) => Err(stop),
            None => Err(Halt::Fault("exact-step-total-has-an-exact-family")),
        };
        match retained {
            Ok(value) => {
                let Some(exact) = self.exact(&value, exec)? else {
                    self.fault.get_or_insert_with(|| {
                        "a retained step total has no numeric value".to_owned()
                    });
                    return Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested));
                };
                Ok(Some(
                    fsl_replay_base::plan_certificate::types::vocabulary::retained_step(
                        exact, value,
                    ),
                ))
            }
            Err(
                Halt::Stop(Stop::Semantic(SemanticStop::Undefined(_))) | Halt::SumSeedOutOfDomain,
            ) => Ok(None),
            Err(Halt::Stop(Stop::Semantic(_)) | Halt::Fault(_) | Halt::OnlyNotOne { .. }) => {
                self.fault.get_or_insert_with(|| {
                    "a checked objective addition refused its evaluation contract".to_owned()
                });
                Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
            }
            Err(Halt::Stop(stop)) => Err(RuleStop::from_stop(exec, stop)),
        }
    }

    fn add_objective_values(
        &mut self,
        left: &Rational,
        right: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        match filament_exact::evaluate_rational_arithmetic(
            filament_exact::RationalArithmetic::Add(left, right),
            None,
            exec.bounds(),
            exec.builder(),
        ) {
            Outcome::Completed(value) => Ok(Some(value)),
            Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(_))) => Ok(None),
            Outcome::Stopped(Stop::Semantic(_)) => {
                self.fault.get_or_insert_with(|| {
                    "a checked objective addition refused evaluation".to_owned()
                });
                Err(RuleStop::Cancelled(filament_exact::CancelCause::Requested))
            }
            Outcome::Stopped(stop) => Err(RuleStop::from_stop(exec, stop)),
        }
    }

    #[implements("FSpec-FR-802-AC-7")]
    fn objective_offset(
        &mut self,
        plan: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        self.poll_cancellation(exec)?;
        let Some(body) = self.synthesis.objective_node() else {
            return Ok(Some(self.whole(&Integer::zero(), exec)?));
        };
        let root = body;
        if plan_nodes::step_sum_node(root).same_node(root) {
            return Ok(Some(self.whole(&Integer::zero(), exec)?));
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
        let Some(value) = self.plan_value(plan, 0, exec)? else {
            return Ok(None);
        };
        Ok(match self.evaluate_node(root.at(right), value, exec)? {
            Evaluated::Value(value) => self.exact(&value, exec)?,
            Evaluated::Undefined => None,
        })
    }

    fn step_sum_objective(
        &mut self,
        plan: &PlanView<'_>,
        _total: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        self.objective(plan, exec)
    }

    #[implements(
        "FSpec-FR-802-AC-5",
        "FSpec-FR-808-AC-1",
        "FSpec-FR-808-AC-2",
        "FSpec-FR-808-AC-3"
    )]
    #[implements("FR-1012-AC-19", "FSpec-FR-802-AC-6")]
    fn objective(
        &mut self,
        plan: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        self.poll_cancellation(exec)?;
        self.last_objective_nan = false;
        let Some(body) = self.synthesis.objective_node() else {
            return Ok(Some(self.whole(&Integer::from(plan.length()), exec)?));
        };
        if !self.readable(self.objective_reads_final_attributes, plan, exec)? {
            return Ok(None);
        }
        let probability = self.goal_probability(plan, exec)?;
        let mut plan = *plan;
        plan.probability = Some(&probability);
        let Some(value) = self.plan_value(&plan, 0, exec)? else {
            return Ok(None);
        };
        Ok(match self.evaluate_node(body, value, exec)? {
            Evaluated::Value(Value::Float(value)) if value.is_nan() => {
                self.last_objective_nan = true;
                None
            }
            Evaluated::Value(value) => self.exact(&value, exec)?,
            Evaluated::Undefined => None,
        })
    }

    #[implements("FSpec-FR-802-AC-5")]
    fn objective_evaluation(
        &mut self,
        plan: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<super::types::ObjectiveEvaluation, RuleStop> {
        Ok(match self.objective(plan, exec)? {
            Some(value) => ObjectiveEvaluation::Value(value),
            None if self.last_objective_nan => ObjectiveEvaluation::NaN,
            None => ObjectiveEvaluation::Undefined,
        })
    }

    #[implements("FR-1011-AC-2", "FSpec-FR-803-AC-3")]
    fn begin_replay(&mut self) {
        self.policy_letters = Vec::new();
    }
}

/// A timed-subject refusal that is a stop of the route, carried as one; `None`
/// for a model with no timed plan subject.
fn timed_subject_refusal(
    refusal: fsl_eval::simulation::model::TimedSubjectRefusal,
) -> Option<PlanReaderError> {
    use fsl_eval::simulation::model::TimedSubjectRefusal;
    match refusal {
        TimedSubjectRefusal::Construction(stop) => Some(PlanReaderError::Native(stop)),
        TimedSubjectRefusal::Cancelled(cause) => {
            Some(PlanReaderError::Stopped(Stop::Cancelled { cause }))
        }
        _ => None,
    }
}

#[implements("FSpec-FR-804-AC-7", "FSpec-FR-806-AC-9")]
fn validate_finite_result_domains(
    package: &CheckedPackage,
    synthesis: &CheckedSynthesis,
    system: &ModelSystem<'_>,
    shape: &filament_checked::model::plan::PlanShape,
    operations: &filament_checked::model::operation::OperationTable,
    exec: &EvalContext<'_>,
) -> Result<(), PlanReaderError> {
    for operation in shape.operations() {
        let declaration = operations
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
                    exec,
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
                            exact_ops::boxed(
                                result.checked_copy(exec.bounds(), exec.builder())?,
                                exec,
                            )?,
                        ),
                        &Default::default(),
                        None,
                        exec.bounds(),
                        exec.builder(),
                    )?,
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
    Ok(())
}

/// The checked plan a reader evaluates: the caller's, or one the reader owns.
#[derive(Debug)]
enum PlanHandle<'a> {
    Borrowed(&'a CheckedPlan),
    Owned(Box<CheckedPlan>),
}

impl std::ops::Deref for PlanHandle<'_> {
    type Target = CheckedPlan;

    fn deref(&self) -> &CheckedPlan {
        match self {
            Self::Borrowed(plan) => plan,
            Self::Owned(plan) => plan,
        }
    }
}

#[cfg(test)]
mod reference_copy_tests {
    use super::*;
    use filament_exact::{NodeKey, PathSegment};
    use fsl_replay_base::test_support::{
        fixture_bounds, fixture_object_reference, fixture_storage,
    };
    use ix_trace_rs::trace;

    /// The bytes allocated to copy a reference whose type is owned through
    /// `links` declarations.
    fn bytes_to_copy(links: usize) -> u64 {
        let (bounds, storage) = (fixture_bounds(), fixture_storage());
        let keys = (0..links).map(|level| {
            let node = format!("n{level:06}");
            OriginalDeclarationKey::construct("p".to_owned(), node, bounds, storage)
        });
        let object_type = EffectiveId::from_chain(keys, bounds, storage);
        let object_type = object_type.ok().flatten().expect("the chain builds");
        let root = NodeKey::construct(
            "p".to_owned(),
            vec![PathSegment::Text("root".to_owned())],
            0,
            bounds,
            storage,
        )
            .expect("the root type builds");
        let universe = UniverseId::construct(root, bounds, storage).expect("the universe builds");
        let reference = fixture_object_reference(universe, object_type, "object");
        let exec = EvalContext::route_root_with_owner(bounds, storage.clone());
        let mut copied = None;
        let measured = allocation_counter::measure(|| {
            copied = copy_object_reference(&reference, &exec).ok();
        });
        assert_eq!(copied, Some(reference));
        measured.bytes_total
    }

    #[trace("NFR-011-AC-4")]
    #[test]
    fn copying_a_reference_allocates_in_proportion_to_its_owner_chain() {
        let _ = allocation_counter::measure(|| {});
        let (short, long) = (bytes_to_copy(256), bytes_to_copy(1024));
        assert!(long < 6 * short, "{short} bytes became {long}");
    }
}
