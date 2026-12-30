// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer construction of hyper closure and fairness evidence.

use filament_checked::model::hyper::CheckedHyperClause;
use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::hyper::HyperForm;
use fsl_eval::automaton::PropertyAutomaton;
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{Analysis, Constraint, EdgeLabel, Graph, Identity, Outcome, Strength};
use fsl_eval::hyper::{ComponentStep, HyperFinding, HyperTransition, Property};
use fsl_eval::simulation::model::ModelSystem;

use ix_trace_rs::implements;

use fsl_replay_base::certificate::product::vocabulary::{HyperProductMember, ProductEvidence};
use fsl_replay_base::model_check::outcome::{
    ProductClosure, ProductClosureCertificate, ProductStateKey,
};
use fsl_replay_base::proof_result::proof_certificate::{Component, ComponentWitness};

use super::{fault, Explored, ModelCheckRefusal, Run};

impl<'a> Run<'_, 'a> {
    pub(super) fn certificates(
        &self,
        explored: &[Explored<'_, '_>],
        ctx: &EvalContext<'_>,
    ) -> Result<
        Vec<fsl_replay_base::model_check::outcome::ProductClosureCertificate>,
        ModelCheckRefusal,
    > {
        // FR-174's key-symmetry proof is uncertified: FR-163's certificate
        // reconstructs copy-swap products, not key orbits or their stabilisers.
        if self.symmetric {
            return Ok(Vec::new());
        }
        let systems = self
            .slots
            .iter()
            .map(|slot| &self.systems[*slot])
            .collect::<Vec<_>>();
        explored
            .iter()
            .map(|run| {
                let members = run
                    .graph
                    .states()
                    .iter()
                    .enumerate()
                    .map(|(index, member)| {
                        let id = run
                            .graph
                            .id_at(index)
                            .expect("certificate indices name retained states");
                        let state = run.state_at(id, ctx)?;
                        let key = (self.encode_product_key)(
                            &run.product.key(&state),
                            self.request.limits.identity,
                        )?;
                        Ok((key, state.property, member.findings.clone()))
                    })
                    .collect::<Result<Vec<_>, ModelCheckRefusal>>()?;
                let edges = run
                    .graph
                    .edges()
                    .iter()
                    .map(|edge| {
                        Ok::<_, ModelCheckRefusal>((
                            edge.source.index(),
                            edge.target.index(),
                            run.graph
                                .transition(edge)
                                .cloned()
                                .ok_or_else(|| fault("a-retained-edge-has-a-transition"))?,
                        ))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                product_certificate(
                    fsl_replay_base::certificate::product::vocabulary::ProductEvidence {
                        clause: self.request.clause,
                        systems: &systems,
                        instance: run.instance,
                        members: &members,
                        edges: &edges,
                        automaton: &run.product.automaton(),
                        reduction: run.reduced.then(|| self.copy.clone()),
                        cancel: self.cancel,
                    },
                )
                .map_err(|_| fault("hyper-product-certificate"))
            })
            .collect()
    }
}

/// A failure to construct producer evidence from the retained product.
#[derive(Debug, thiserror::Error)]
pub(super) enum ConstructionFailure {
    #[error("invalid product evidence input: {0}")]
    Input(&'static str),
    #[error("product evidence reconstruction failed: {0}")]
    Recompute(&'static str),
}

/// Produce a certificate from the engine's retained graph, without searching.
/// The result is only evidence to submit to `check_product_closure`.
///
/// # Errors
///
/// Refuses graphs that contain a fair accepting component or invalid edges.
#[implements("FR-163-AC-1")]
pub(super) fn product_certificate(
    evidence: ProductEvidence<'_, '_>,
) -> Result<ProductClosureCertificate, ConstructionFailure> {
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
        return Err(ConstructionFailure::Recompute("duplicate-member"));
    }
    let components = if matches!(
        clause.form(),
        Some(HyperForm::Universal | HyperForm::ForallExistsSafety)
    ) {
        let (graph, constraints) = fairness_graph(clause, systems, members, edges, automaton)?;
        let all = graph.vertices().collect();
        let analyses = fsl_eval::fairness::analyze(&graph, &all, &constraints, cancel)
            .map_err(|_| ConstructionFailure::Recompute("fairness"))?;
        let keys = members
            .iter()
            .map(|(key, _, _)| key.clone())
            .collect::<Vec<_>>();
        Some(components_of(&graph, &analyses, &keys)?)
    } else {
        None
    };
    Ok(ProductClosureCertificate {
        form: clause.form().ok_or(ConstructionFailure::Input("form"))?,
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
    fn ready(&self, graph: &Graph) -> Result<usize, ConstructionFailure> {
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
            .ok_or(ConstructionFailure::Recompute("component-order"))
    }

    /// List analysis `ready` with its `witness`.
    fn list(
        &mut self,
        ready: usize,
        witness: ComponentWitness<ProductStateKey>,
        keys: &[ProductStateKey],
    ) -> Result<(), ConstructionFailure> {
        let mut states = self.analyses[ready]
            .vertices()
            .iter()
            .map(|vertex| {
                keys.get(vertex.index())
                    .cloned()
                    .ok_or(ConstructionFailure::Recompute("component-member"))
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
) -> Result<Vec<Component<ProductStateKey>>, ConstructionFailure> {
    let mut stack = vec![Pass::new(analyses)];
    let mut returned: Option<Vec<Component<ProductStateKey>>> = None;
    loop {
        let Some(pass) = stack.last_mut() else {
            return Ok(returned.unwrap_or_default());
        };
        if let Some(sub) = returned.take() {
            let Some((ready, nested, constraints)) = pass.waiting.take() else {
                return Err(ConstructionFailure::Recompute("component-order"));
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
            u32::try_from(value).map_err(|_| ConstructionFailure::Recompute("component-index"))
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
                return Err(ConstructionFailure::Recompute("fair-accepting-component"));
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
) -> Result<(Graph, Vec<Constraint>), ConstructionFailure> {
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
                        .map_err(|_| ConstructionFailure::Recompute("joint-count"))?,
                ),
            ))
        })
        .collect::<Result<_, ConstructionFailure>>()?;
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
                            .ok_or(ConstructionFailure::Recompute("identity-count"))?,
                    )
                    .map_err(|_| ConstructionFailure::Recompute("identity-count"))?,
                ),
            ))
        })
        .collect::<Result<_, ConstructionFailure>>()?;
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
                            .ok_or(ConstructionFailure::Recompute("enabled-identity"))?,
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
                    .ok_or(ConstructionFailure::Recompute("joint-identity"))?,
            )
        };
        graph
            .add_edge(
                *vertices
                    .get(*source)
                    .ok_or(ConstructionFailure::Recompute("edge-source"))?,
                *vertices
                    .get(*target)
                    .ok_or(ConstructionFailure::Recompute("edge-target"))?,
                label,
            )
            .map_err(|_| ConstructionFailure::Recompute("edge"))?;
    }
    let mut constraints = Vec::new();
    for (component, quantifier) in clause.quantifiers().iter().enumerate() {
        let system = systems
            .get(component)
            .ok_or(ConstructionFailure::Input("component-system"))?;
        for constraint in quantifier.fairness() {
            let operation = constraint.operation();
            let text = system
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or(ConstructionFailure::Input("fairness-operation"))?;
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
            .map_err(|_| ConstructionFailure::Recompute("witness-acceptance"))?;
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
                .map_err(|_| ConstructionFailure::Recompute(
                    if sets == 0 { "live-acceptance" } else { "automaton-acceptance" },
                ))?;
        }
    }
    Ok((graph, constraints))
}
