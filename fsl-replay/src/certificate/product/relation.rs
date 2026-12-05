// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-163: HP-1 evidence and independent reachable-closure reconstruction.

use std::collections::VecDeque;

use filament_exact::{Cancel, Meter};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    check_model_bounds, ModelRelationDescriptor, ModelRelationTuple, ModelSimState, ModelSystem,
};
use fsl_eval::simulation::{
    ExpansionLimit, StateKey, StateKeyMap, StateKeySet, TransitionSystem, BOUND_POSITIONS,
};
use fsl_eval::value::ModelRelationEvaluation;
use fsl_semantics::check::HyperForm;
use ix_trace_rs::implements;
use serde::{ser::SerializeStruct, Serialize, Serializer};

use super::{
    ModelRelationClosureRequest, ProductClosure, ProductClosureCertificate, ProductClosureCheck,
    ProductClosureRefusal,
};
use crate::shared_wire::{state_key_text, StateLocus, TransitionIdentity};
use crate::{
    CertificateLocus, CertificateRejection, CertificateRule, IncompleteCause, ModelCheckLimit,
    ModelCheckLimits,
};

/// One complete applicable labelled edge, including its observed result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperTransitionEdge {
    /// The actual pre-state's canonical key.
    pub pre_state: StateKey,
    /// Operation, receiver and arguments.
    pub transition: ModelTransition,
    /// The actual post-state's canonical key.
    pub post_state: StateKey,
    /// A typed canonical result; absence means the operation has no result.
    pub result: Option<String>,
}

/// One edge as written, its two states spelled as `K`.
#[derive(Serialize)]
struct EdgeWire<K> {
    pre_state: K,
    transition: TransitionIdentity<'static>,
    post_state: K,
    result: Option<serde_json::Value>,
}

impl HyperTransitionEdge {
    #[implements("FR-163-AC-12")]
    fn wire<K>(&self, state: impl Fn(&StateKey) -> K) -> serde_json::Result<EdgeWire<K>> {
        Ok(EdgeWire {
            pre_state: state(&self.pre_state),
            transition: TransitionIdentity::owned(self.transition.clone()),
            post_state: state(&self.post_state),
            result: self
                .result
                .as_deref()
                .map(serde_json::from_str)
                .transpose()?,
        })
    }
}

/// An HP-1 certificate edge: each state is its bare `StateKey` spelling, as
/// in the closure's `states` (FR-163).
impl Serialize for HyperTransitionEdge {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.wire(state_key_text)
            .map_err(serde::ser::Error::custom)?
            .serialize(serializer)
    }
}

/// Complete applicable edges of one execution, in canonical edge order.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct HyperExecutionEdges {
    /// The declared execution variable.
    pub execution: String,
    /// Every applicable labelled edge, including distinct results.
    pub transitions: Vec<HyperTransitionEdge>,
}

/// The reachable closure of one alias, shared by its execution variables.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct HyperSubjectClosure {
    /// The model alias in its declaring source unit.
    pub alias: String,
    /// Actual state keys, in ascending octet order without duplicates.
    #[serde(serialize_with = "serialize_states")]
    pub states: Vec<StateKey>,
    /// Execution entries in binding order restricted to this alias.
    pub executions: Vec<HyperExecutionEdges>,
}

fn serialize_states<S: Serializer>(states: &[StateKey], serializer: S) -> Result<S::Ok, S::Error> {
    let keys: Vec<_> = states.iter().map(state_key_text).collect();
    keys.serialize(serializer)
}

/// One complete tuple of labelled edges in execution-binding order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperTransitionTuple {
    /// Exactly one edge for every execution variable.
    pub transitions: Vec<HyperTransitionEdge>,
}

/// FSpec FR-331's rejection tuple: unlike a certificate edge, each edge's
/// `pre_state` and `post_state` is a State object `{key}`.
impl Serialize for HyperTransitionTuple {
    #[implements("FR-163-AC-12")]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let transitions = self
            .transitions
            .iter()
            .map(|edge| edge.wire(|key| StateLocus::from(key)))
            .collect::<serde_json::Result<Vec<_>>>()
            .map_err(serde::ser::Error::custom)?;
        let mut object = serializer.serialize_struct("HyperTransitionTuple", 1)?;
        object.serialize_field("transitions", &transitions)?;
        object.end()
    }
}

/// The tuple whose evaluation would exceed this check's own allowance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HyperTupleStop {
    /// The one-based ordinal of the first unpaid tuple.
    pub count: u64,
    /// The complete tuple, which has not been evaluated.
    pub first_unpaid: HyperTransitionTuple,
}

struct Graph {
    initial: StateKeySet,
    states: StateKeyMap<ModelSimState>,
    edges: Vec<HyperTransitionEdge>,
    undefined: Option<StateKey>,
}

fn rejection(rule: CertificateRule, key: &StateKey) -> ProductClosureCheck {
    ProductClosureCheck::Rejected(CertificateRejection {
        rule,
        at: CertificateLocus::HyperState(key.clone()),
    })
}

fn stopped(limit: ModelCheckLimit, value: u64) -> ProductClosureRefusal {
    ProductClosureRefusal::Stopped(IncompleteCause::LimitReached {
        limit,
        value,
        required: None,
    })
}

fn poll(cancel: &Cancel) -> Result<(), ProductClosureRefusal> {
    if cancel.poll() {
        if let Some(source) = cancel.cause() {
            return Err(ProductClosureRefusal::Stopped(IncompleteCause::Cancelled {
                source,
            }));
        }
    }
    Ok(())
}

#[derive(Default)]
struct Counts {
    states: usize,
    edges: usize,
}

impl Counts {
    fn state(&mut self, limits: &ModelCheckLimits) -> Result<(), ProductClosureRefusal> {
        self.states = self
            .states
            .checked_add(1)
            .ok_or(ProductClosureRefusal::Recompute("state-count"))?;
        if self.states > limits.limits.max_states {
            return Err(stopped(
                ModelCheckLimit::MaxStates,
                u64::try_from(limits.limits.max_states)
                    .map_err(|_| ProductClosureRefusal::Input("max-states"))?,
            ));
        }
        Ok(())
    }

    fn edge(&mut self, limits: &ModelCheckLimits) -> Result<(), ProductClosureRefusal> {
        self.edges = self
            .edges
            .checked_add(1)
            .ok_or(ProductClosureRefusal::Recompute("transition-count"))?;
        if self.edges > limits.limits.max_transitions {
            return Err(stopped(
                ModelCheckLimit::MaxTransitions,
                u64::try_from(limits.limits.max_transitions)
                    .map_err(|_| ProductClosureRefusal::Input("max-transitions"))?,
            ));
        }
        Ok(())
    }
}

fn reconstruct(
    system: &ModelSystem<'_>,
    request: &ModelRelationClosureRequest<'_>,
    alias_index: usize,
    limits: &ModelCheckLimits,
    counts: &mut Counts,
    cancel: &Cancel,
) -> Result<Graph, ProductClosureRefusal> {
    let mut graph = Graph {
        initial: StateKeySet::default(),
        states: StateKeyMap::default(),
        edges: Vec::new(),
        undefined: None,
    };
    let mut queue = VecDeque::new();
    let mut initials = StateKeyMap::default();
    for state in system
        .try_initial()
        .map_err(ProductClosureRefusal::NativeConstruction)?
    {
        let (_, key) = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| ProductClosureRefusal::Recompute("state-key"))?;
        if !initials.contains_key(&key) {
            initials.insert(key, state);
        }
    }
    if initials.is_empty() {
        return Err(ProductClosureRefusal::Input("no-initial-state"));
    }
    for (key, state) in initials.iter() {
        poll(cancel)?;
        counts.state(limits)?;
        graph.initial.insert(key.clone());
        graph.states.insert(key.clone(), state.clone());
        queue.push_back(key.clone());
    }
    while let Some(key) = queue.pop_front() {
        poll(cancel)?;
        let state = graph
            .states
            .get(&key)
            .ok_or(ProductClosureRefusal::Recompute("queued-state"))?;
        let expansion = system.relation_successors(state, cancel).map_err(|stop| {
            if stop.allocation_requested.is_some() {
                return ProductClosureRefusal::NativeConstruction(stop);
            }
            if let Some(source) = cancel.cause() {
                return ProductClosureRefusal::Stopped(IncompleteCause::Cancelled { source });
            }
            match stop.limit {
                Some(ExpansionLimit::MaxCandidates) => stopped(
                    ModelCheckLimit::MaxCandidates,
                    request.subjects[alias_index]
                        .simulation
                        .expansion
                        .max_candidates,
                ),
                Some(ExpansionLimit::EvaluationMeter(counter)) => stopped(
                    ModelCheckLimit::EvaluationMeter { counter },
                    crate::meter_bound(&request.meter, counter),
                ),
                None if stop.is_internal_failure() => {
                    ProductClosureRefusal::Recompute("model-expansion")
                }
                None => ProductClosureRefusal::Stopped(IncompleteCause::ResourceExhausted),
            }
        })?;
        if !expansion.findings.is_empty() && graph.undefined.is_none() {
            graph.undefined = Some(key.clone());
        }
        let mut ordered = Vec::new();
        for (labelled, next) in expansion.successors {
            poll(cancel)?;
            let (_, target) = system
                .state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map_err(|_| ProductClosureRefusal::Recompute("successor-key"))?;
            let order = filament_canonical::to_vec(
                &labelled,
                filament_canonical::Limits::new(
                    filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
                ),
            )
            .map_err(|_| ProductClosureRefusal::Recompute("transition-key"))?;
            ordered.push((order, target, labelled, next));
        }
        ordered.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        for (_, target, labelled, next) in ordered {
            counts.edge(limits)?;
            if !graph.states.contains_key(&target) {
                counts.state(limits)?;
                graph.states.insert(target.clone(), next);
                queue.push_back(target.clone());
            }
            graph.edges.push(HyperTransitionEdge {
                pre_state: key.clone(),
                transition: labelled.transition,
                post_state: target,
                result: labelled.result,
            });
        }
    }
    Ok(graph)
}

pub(super) fn check(
    request: &ModelRelationClosureRequest<'_>,
    relation: &ModelRelationDescriptor,
    certificate: &ProductClosureCertificate,
    limits: &ModelCheckLimits,
    cancel: &Cancel,
) -> Result<ProductClosureCheck, ProductClosureRefusal> {
    let ProductClosure::Relation(subjects) = &certificate.closure else {
        return Err(ProductClosureRefusal::Input("relation-closure"));
    };
    if certificate.form != HyperForm::StepRelation
        || !certificate.instance.is_empty()
        || certificate.reduction.is_some()
        || certificate.components.is_some()
        || subjects.len() != relation.aliases().len()
        || request.subjects.len() != subjects.len()
    {
        return Err(ProductClosureRefusal::Input("relation-certificate"));
    }
    for (subject, alias) in subjects.iter().zip(relation.aliases()) {
        if &subject.alias != alias {
            return Err(ProductClosureRefusal::Input("relation-alias-order"));
        }
        let executions: Vec<_> = relation
            .executions()
            .iter()
            .zip(relation.execution_aliases())
            .filter(|(_, owner)| *owner == alias)
            .map(|((name, _), _)| name.as_str())
            .collect();
        if !subject
            .executions
            .iter()
            .map(|execution| execution.execution.as_str())
            .eq(executions)
        {
            return Err(ProductClosureRefusal::Input("relation-execution-order"));
        }
    }
    for subject in subjects {
        for pair in subject.states.windows(2) {
            if pair[0] >= pair[1] {
                return Ok(rejection(CertificateRule::Malformed, &pair[1]));
            }
        }
    }
    let mut systems = Vec::new();
    for (subject, alias) in request.subjects.iter().zip(relation.aliases()) {
        poll(cancel)?;
        let expected = relation
            .model_package_identity(alias)
            .ok_or(ProductClosureRefusal::Input("model-alias"))?;
        let system = ModelSystem::for_model_identity(subject.simulation.clone(), expected)
            .map_err(|_| ProductClosureRefusal::Input("model-subject"))?;
        if system.model() != Some(expected) {
            return Err(ProductClosureRefusal::Input("model-alias"));
        }
        check_model_bounds(&system, BOUND_POSITIONS)
            .map_err(|_| ProductClosureRefusal::Input("model-bounds"))?;
        systems.push(system);
    }
    let mut counts = Counts::default();
    let graphs: Vec<_> = systems
        .iter()
        .enumerate()
        .map(|(index, system)| reconstruct(system, request, index, limits, &mut counts, cancel))
        .collect::<Result<_, _>>()?;
    for (subject, graph) in subjects.iter().zip(&graphs) {
        if let Some(key) = graph
            .initial
            .iter()
            .into_iter()
            .find(|key| subject.states.binary_search(key).is_err())
        {
            return Ok(rejection(CertificateRule::InitialMissing, key));
        }
    }
    for (subject, graph) in subjects.iter().zip(&graphs) {
        let supplied = &subject.states;
        let mut reached = graph.states.keys();
        let mut left = 0;
        while left < supplied.len() || reached.len() > 0 {
            match (supplied.get(left), reached.next()) {
                (Some(given), Some(actual)) if *given == *actual => {
                    left += 1;
                }
                (Some(given), Some(actual)) if given < actual => {
                    return Ok(rejection(CertificateRule::Malformed, given));
                }
                (Some(_), Some(actual)) => {
                    return Ok(rejection(CertificateRule::SuccessorMissing, actual));
                }
                (Some(given), None) => {
                    return Ok(rejection(CertificateRule::Malformed, given));
                }
                (None, Some(actual)) => {
                    return Ok(rejection(CertificateRule::SuccessorMissing, actual));
                }
                (None, None) => break,
            }
        }
    }
    for graph in &graphs {
        if let Some(key) = &graph.undefined {
            return Ok(rejection(CertificateRule::UndefinedMember, key));
        }
    }
    let mut choices = Vec::new();
    let mut owners = Vec::new();
    for ((execution, operation), alias) in relation
        .executions()
        .iter()
        .zip(relation.execution_aliases())
    {
        let owner = relation
            .aliases()
            .iter()
            .position(|known| known == alias)
            .ok_or(ProductClosureRefusal::Input("execution-alias"))?;
        let operation = fsl_semantics::check::operation_text(operation);
        let edges: Vec<_> = graphs[owner]
            .edges
            .iter()
            .filter(|edge| edge.transition.operation() == operation)
            .cloned()
            .collect();
        let supplied = subjects[owner]
            .executions
            .iter()
            .find(|entry| &entry.execution == execution)
            .ok_or(ProductClosureRefusal::Input("execution"))?;
        if supplied.transitions != edges {
            return Err(ProductClosureRefusal::Input("execution-edges"));
        }
        choices.push(edges);
        owners.push(owner);
    }
    if choices.iter().any(Vec::is_empty) {
        return Ok(ProductClosureCheck::Accepted);
    }
    let mut positions = vec![0; choices.len()];
    let mut evaluated = 0_u64;
    loop {
        poll(cancel)?;
        let transitions: Vec<_> = choices
            .iter()
            .zip(&positions)
            .map(|(edges, position)| edges[*position].clone())
            .collect();
        let tuple = HyperTransitionTuple { transitions };
        let ordinal = evaluated
            .checked_add(1)
            .ok_or(ProductClosureRefusal::Recompute("tuple-count"))?;
        if evaluated >= limits.max_relation_tuples {
            return Ok(ProductClosureCheck::Stopped {
                cause: IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::MaxRelationTuples,
                    value: limits.max_relation_tuples,
                    required: None,
                },
                tuple: Some(HyperTupleStop {
                    count: ordinal,
                    first_unpaid: tuple,
                }),
            });
        }
        let observe = |post: bool| -> Result<Vec<_>, ProductClosureRefusal> {
            tuple
                .transitions
                .iter()
                .zip(&owners)
                .map(|(edge, owner)| {
                    let key = if post {
                        &edge.post_state
                    } else {
                        &edge.pre_state
                    };
                    let state = graphs[*owner]
                        .states
                        .get(key)
                        .ok_or(ProductClosureRefusal::Recompute("tuple-state"))?;
                    systems[*owner]
                        .observe(state.state())
                        .map_err(|_| ProductClosureRefusal::Recompute("tuple-observation"))
                })
                .collect()
        };
        let pre = observe(false)?;
        let post = observe(true)?;
        let pre_env: Vec<_> = pre
            .iter()
            .map(|observation| observation.environment())
            .collect();
        let post_env: Vec<_> = post
            .iter()
            .map(|observation| observation.environment())
            .collect();
        let labels: Vec<_> = tuple
            .transitions
            .iter()
            .map(|edge| &edge.transition)
            .collect();
        let results: Vec<_> = tuple
            .transitions
            .iter()
            .map(|edge| edge.result.as_deref())
            .collect();
        let evaluation = request
            .evaluator
            .evaluate_model_relation(
                relation,
                ModelRelationTuple {
                    transitions: &labels,
                    results: &results,
                    pre: &pre_env,
                    post: &post_env,
                },
                &mut Meter::new(request.meter).with_cancel(cancel.clone()),
            )
            .map_err(|_| ProductClosureRefusal::Recompute("relation-body"))?;
        evaluated = ordinal;
        let rule = match evaluation {
            ModelRelationEvaluation::Holds => None,
            ModelRelationEvaluation::Refuted => Some(CertificateRule::ViolatingMember),
            ModelRelationEvaluation::Undefined(_) => Some(CertificateRule::UndefinedMember),
            ModelRelationEvaluation::Undetermined(_) => {
                poll(cancel)?;
                Some(CertificateRule::UndefinedMember)
            }
        };
        if let Some(rule) = rule {
            return Ok(ProductClosureCheck::Rejected(CertificateRejection {
                rule,
                at: CertificateLocus::HyperTransitionTuple(tuple),
            }));
        }
        let mut advanced = false;
        for (position, edges) in positions.iter_mut().zip(&choices).rev() {
            *position += 1;
            if *position < edges.len() {
                advanced = true;
                break;
            }
            *position = 0;
        }
        if !advanced {
            return Ok(ProductClosureCheck::Accepted);
        }
    }
}

#[cfg(test)]
mod written_edge_tests {
    use super::HyperTransitionEdge;
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_eval::simulation::StateKey;
    use ix_trace_rs::trace;

    /// FR-120-AC-40: an HP-1 certificate edge writes a name identity as the
    /// bare name.
    #[trace("TC-471", "FR-120-AC-40")]
    #[test]
    fn an_edge_writes_a_name_identity_as_the_name() {
        let edge = HyperTransitionEdge {
            pre_state: StateKey::from_canonical_bytes(b"1".to_vec()),
            transition: ModelTransition::new(
                r#""tick""#.to_owned(),
                None,
                Vec::new(),
                filament_canonical::Limits::new(u64::MAX),
            )
            .expect("a canonical transition"),
            post_state: StateKey::from_canonical_bytes(b"2".to_vec()),
            result: None,
        };
        let written = serde_json::to_value(&edge).expect("an edge spells");
        assert_eq!(written["transition"]["operation"], "tick");
    }
}
