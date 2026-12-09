// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer construction of hyper closure and fairness evidence.

use filament_checked::model::hyper::CheckedHyperClause;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::hyper::HyperForm;
use fsl_eval::automaton::PropertyAutomaton;
use fsl_eval::fairness::{Analysis, Constraint, EdgeLabel, Graph, Identity, Outcome, Strength};
use fsl_eval::hyper::{ComponentStep, HyperFinding, HyperTransition, Property};
use fsl_eval::simulation::model::ModelSystem;

use ix_trace_rs::implements;

use fsl_replay::{
    Component, ComponentWitness, HyperProductMember, ProductClosure, ProductClosureCertificate,
    ProductClosureRefusal, ProductEvidence, ProductStateKey,
};

/// Produce a certificate from the engine's retained graph, without searching.
/// The result is only evidence to submit to `check_product_closure`.
///
/// # Errors
///
/// Refuses graphs that contain a fair accepting component or invalid edges.
#[implements("FR-163-AC-1")]
pub(super) fn product_certificate(
    evidence: ProductEvidence<'_, '_>,
) -> Result<ProductClosureCertificate, ProductClosureRefusal> {
    let ProductEvidence {
        clause,
        systems,
        instance,
        members,
        edges,
        automaton,
        reduction,
        cancel,
    } = evidence;
    let mut closure: Vec<_> = members.iter().map(|(key, _, _)| key.clone()).collect();
    closure.sort();
    if closure.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(ProductClosureRefusal::Recompute("duplicate-member"));
    }
    let components = if matches!(
        clause.form(),
        Some(HyperForm::Universal | HyperForm::ForallExistsSafety)
    ) {
        let (graph, constraints) = fairness_graph(clause, systems, members, edges, automaton)?;
        let all = graph.vertices().collect();
        let analyses = fsl_eval::fairness::analyze(&graph, &all, &constraints, cancel)
            .map_err(|_| ProductClosureRefusal::Recompute("fairness"))?;
        let keys = members
            .iter()
            .map(|(key, _, _)| key.clone())
            .collect::<Vec<_>>();
        Some(components_of(&graph, &analyses, &keys)?)
    } else {
        None
    };
    Ok(ProductClosureCertificate {
        form: clause
            .form()
            .cloned()
            .ok_or(ProductClosureRefusal::Input("form"))?,
        instance: instance
            .iter()
            .map(|binding| (binding.parameter.clone(), binding.instance.key.clone()))
            .collect(),
        reduction,
        closure: ProductClosure::Product(closure),
        components,
    })
}

#[cfg(test)]
mod tests;

/// What the fairness analysis found for a component, with the analyses of
/// its refinement.
enum Shape<'a, A> {
    Trivial,
    MissingAcceptance(usize),
    UnfairWeak(usize),
    Strong(&'a [usize], &'a [A]),
    Visibility(&'a [usize], &'a [A]),
    Fair,
}

/// A fairness analysis of one component: its states, the edge identities
/// removed above it, and what was found.
trait Refined: Sized {
    fn vertices(&self) -> &[fsl_eval::fairness::Vertex];
    fn removed(&self) -> &BTreeSet<Identity>;
    fn outcome(&self) -> Shape<'_, Self>;
}

impl Refined for Analysis {
    fn vertices(&self) -> &[fsl_eval::fairness::Vertex] {
        self.vertices()
    }

    fn removed(&self) -> &BTreeSet<Identity> {
        self.removed()
    }

    fn outcome(&self) -> Shape<'_, Self> {
        match self.outcome() {
            Outcome::Trivial => Shape::Trivial,
            Outcome::MissingAcceptance { set } => Shape::MissingAcceptance(*set),
            Outcome::UnfairWeak { constraint } => Shape::UnfairWeak(*constraint),
            Outcome::UnfairStrong { constraints, sub } => Shape::Strong(constraints, sub),
            Outcome::UnfairVisibility { constraints, sub } => Shape::Visibility(constraints, sub),
            Outcome::Fair => Shape::Fair,
        }
    }
}

/// The components of one list of analyses, in the order their edges allow.
struct Pass<'a, A> {
    analyses: &'a [A],
    owner: BTreeMap<fsl_eval::fairness::Vertex, usize>,
    listed: BTreeSet<usize>,
    components: Vec<Component<ProductStateKey>>,
    /// The analysis whose nested components are being listed, and how its
    /// witness takes them.
    waiting: Option<(usize, Nested, Vec<u32>)>,
}

#[derive(Clone, Copy)]
enum Nested {
    Strong,
    Visibility,
}

impl<'a, A: Refined> Pass<'a, A> {
    fn new(analyses: &'a [A]) -> Self {
        let mut owner = BTreeMap::new();
        for (index, analysis) in analyses.iter().enumerate() {
            for vertex in analysis.vertices() {
                owner.insert(*vertex, index);
            }
        }
        Self {
            analyses,
            owner,
            listed: BTreeSet::new(),
            components: Vec::new(),
            waiting: None,
        }
    }

    /// The next analysis none of the unlisted ones must precede.
    fn ready(&self, graph: &Graph) -> Result<usize, ProductClosureRefusal> {
        let analyses = self.analyses;
        analyses
            .iter()
            .enumerate()
            .filter(|(index, _)| !self.listed.contains(index))
            .filter(|(index, _)| {
                self.owner.iter().all(|(source, source_owner)| {
                    source_owner == index
                        || self.listed.contains(source_owner)
                        || !graph.edges_from(*source).iter().any(|edge| {
                            fsl_eval::fairness::is_live(edge, analyses[*source_owner].removed())
                                && self.owner.get(&edge.target) == Some(index)
                        })
                })
            })
            .min_by_key(|(_, analysis)| analysis.vertices().first().map(|vertex| vertex.index()))
            .map(|(index, _)| index)
            .ok_or(ProductClosureRefusal::Recompute("component-order"))
    }

    /// List analysis `ready` with its `witness`.
    fn list(
        &mut self,
        ready: usize,
        witness: ComponentWitness<ProductStateKey>,
        keys: &[ProductStateKey],
    ) -> Result<(), ProductClosureRefusal> {
        let mut states = self.analyses[ready]
            .vertices()
            .iter()
            .map(|vertex| {
                keys.get(vertex.index())
                    .cloned()
                    .ok_or(ProductClosureRefusal::Recompute("component-member"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        states.sort();
        self.components.push(Component { states, witness });
        self.listed.insert(ready);
        Ok(())
    }
}

/// The components of `analyses`, nested components included, from an
/// explicit stack of passes so the nesting of the analyses never nests the
/// native stack (FR-356-AC-5).
#[implements("FR-356-AC-5")]
fn components_of<A: Refined>(
    graph: &Graph,
    analyses: &[A],
    keys: &[ProductStateKey],
) -> Result<Vec<Component<ProductStateKey>>, ProductClosureRefusal> {
    let mut stack = vec![Pass::new(analyses)];
    let mut returned: Option<Vec<Component<ProductStateKey>>> = None;
    loop {
        let Some(pass) = stack.last_mut() else {
            return Ok(returned.unwrap_or_default());
        };
        if let Some(sub) = returned.take() {
            let Some((ready, nested, constraints)) = pass.waiting.take() else {
                return Err(ProductClosureRefusal::Recompute("component-order"));
            };
            let witness = match nested {
                Nested::Strong => ComponentWitness::UnfairStrong { constraints, sub },
                Nested::Visibility => ComponentWitness::UnfairVisibility { constraints, sub },
            };
            pass.list(ready, witness, keys)?;
        }
        if pass.listed.len() >= pass.analyses.len() {
            returned = stack.pop().map(|done| done.components);
            if stack.is_empty() {
                return Ok(returned.unwrap_or_default());
            }
            continue;
        }
        let ready = pass.ready(graph)?;
        let analysis = &pass.analyses[ready];
        let index = |value| {
            u32::try_from(value).map_err(|_| ProductClosureRefusal::Recompute("component-index"))
        };
        let (nested, constraints, sub) = match analysis.outcome() {
            Shape::Strong(constraints, sub) => (Nested::Strong, constraints, sub),
            Shape::Visibility(constraints, sub) => (Nested::Visibility, constraints, sub),
            _ => (Nested::Strong, &[][..], &[][..]),
        };
        let witness = match analysis.outcome() {
            Shape::Trivial => ComponentWitness::Trivial,
            Shape::MissingAcceptance(set) => {
                ComponentWitness::MissingAcceptance { set: index(set)? }
            }
            Shape::UnfairWeak(constraint) => ComponentWitness::UnfairWeak {
                constraint: index(constraint)?,
            },
            Shape::Strong(..) | Shape::Visibility(..) => {
                let constraints = constraints
                    .iter()
                    .map(|value| index(*value))
                    .collect::<Result<_, _>>()?;
                pass.waiting = Some((ready, nested, constraints));
                stack.push(Pass::new(sub));
                continue;
            }
            Shape::Fair => {
                return Err(ProductClosureRefusal::Recompute("fair-accepting-component"));
            }
        };
        pass.list(ready, witness, keys)?;
    }
}

#[implements("FR-163-AC-1")]
fn fairness_graph(
    clause: &CheckedHyperClause,
    systems: &[&ModelSystem<'_>],
    members: &[HyperProductMember],
    edges: &[(usize, usize, HyperTransition)],
    automaton: &PropertyAutomaton,
) -> Result<(Graph, Vec<Constraint>), ProductClosureRefusal> {
    use filament_semantic_value::fairness::FairnessGranularity;
    use filament_semantic_value::model_transition::ModelTransition;
    let joints: BTreeSet<&HyperTransition> = edges.iter().map(|(_, _, edge)| edge).collect();
    let joint_ids: BTreeMap<&HyperTransition, Identity> = joints
        .iter()
        .enumerate()
        .map(|(index, joint)| {
            Ok((
                *joint,
                Identity::new(
                    u64::try_from(index)
                        .map_err(|_| ProductClosureRefusal::Recompute("joint-count"))?,
                ),
            ))
        })
        .collect::<Result<_, ProductClosureRefusal>>()?;
    let mut enabled = BTreeSet::<(usize, &ModelTransition)>::new();
    for (_, _, findings) in members {
        for finding in findings {
            if let HyperFinding::Enabled {
                component,
                transitions,
            } = finding
            {
                enabled.extend(
                    transitions
                        .iter()
                        .map(|transition| (*component, transition)),
                );
            }
        }
    }
    let enabled_ids: BTreeMap<(usize, &ModelTransition), Identity> = enabled
        .iter()
        .enumerate()
        .map(|(index, key)| {
            Ok((
                *key,
                Identity::new(
                    u64::try_from(
                        index
                            .checked_add(joint_ids.len())
                            .ok_or(ProductClosureRefusal::Recompute("identity-count"))?,
                    )
                    .map_err(|_| ProductClosureRefusal::Recompute("identity-count"))?,
                ),
            ))
        })
        .collect::<Result<_, ProductClosureRefusal>>()?;
    let mut graph = Graph::new();
    let mut vertices = Vec::new();
    for (_, _, findings) in members {
        let mut enabled = Vec::new();
        for finding in findings {
            if let HyperFinding::Enabled {
                component,
                transitions,
            } = finding
            {
                for transition in transitions {
                    enabled.push(
                        *enabled_ids
                            .get(&(*component, transition))
                            .ok_or(ProductClosureRefusal::Recompute("enabled-identity"))?,
                    );
                }
            }
        }
        vertices.push(graph.add_vertex(enabled));
    }
    for (source, target, transition) in edges {
        let label = if !transition.0.is_empty()
            && transition
                .0
                .iter()
                .all(|step| matches!(step, ComponentStep::Stutter))
        {
            EdgeLabel::Stutter
        } else {
            EdgeLabel::Transition(
                *joint_ids
                    .get(transition)
                    .ok_or(ProductClosureRefusal::Recompute("joint-identity"))?,
            )
        };
        graph
            .add_edge(
                *vertices
                    .get(*source)
                    .ok_or(ProductClosureRefusal::Recompute("edge-source"))?,
                *vertices
                    .get(*target)
                    .ok_or(ProductClosureRefusal::Recompute("edge-target"))?,
                label,
            )
            .map_err(|_| ProductClosureRefusal::Recompute("edge"))?;
    }
    let mut constraints = Vec::new();
    for (component, quantifier) in clause.quantifiers().iter().enumerate() {
        let system = systems
            .get(component)
            .ok_or(ProductClosureRefusal::Input("component-system"))?;
        for constraint in &quantifier.fairness() {
            let operation = constraint.operation();
            let text = system
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or(ProductClosureRefusal::Input("fairness-operation"))?;
            let strength = Strength::from(constraint.kind());
            let mut covered = Vec::new();
            for ((owner, transition), identity) in &enabled_ids {
                if *owner != component || transition.operation() != text {
                    continue;
                }
                let mut identities = vec![*identity];
                identities.extend(joint_ids.iter().filter_map(|(joint, id)|
                    matches!(joint.0.get(component), Some(ComponentStep::Model(taken)) if taken == *transition)
                        .then_some(*id)));
                covered.push(identities);
            }
            match constraint.granularity() {
                FairnessGranularity::Whole => {
                    constraints.push(Constraint::new(strength, covered.into_iter().flatten()))
                }
                FairnessGranularity::Each => constraints.extend(
                    covered
                        .into_iter()
                        .map(|ids| Constraint::new(strength, ids)),
                ),
            }
        }
    }
    if matches!(clause.form(), Some(HyperForm::ForallExistsSafety)) {
        graph.add_acceptance_set(
            members
                .iter()
                .enumerate()
                .filter(|(_, (_, property, _))| {
                    matches!(property, Property::Witnesses(witnesses) if witnesses.members().is_empty())
                })
                .map(|(index, _)| vertices[index]),
        )
            .map_err(|_| ProductClosureRefusal::Recompute("witness-acceptance"))?;
    } else if matches!(clause.form(), Some(HyperForm::Universal)) {
        // Without an acceptance set of the automaton, every live member is
        // accepting.
        let sets = automaton.acceptance_set_count();
        for set in 0..sets.max(1) {
            graph.add_acceptance_set(
                members
                    .iter()
                    .enumerate()
                    .filter(|(_, (_, property, _))| {
                        matches!(property, Property::After(at) if sets == 0 || automaton.is_accepting_in(set, *at))
                    })
                    .map(|(index, _)| vertices[index]),
            )
                .map_err(|_| ProductClosureRefusal::Recompute(
                    if sets == 0 { "live-acceptance" } else { "automaton-acceptance" },
                ))?;
        }
    }
    Ok((graph, constraints))
}
