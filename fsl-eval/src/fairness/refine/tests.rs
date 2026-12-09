// SPDX-License-Identifier: AGPL-3.0-or-later
//! The filter's explicit-stack loop against the recursive body it replaced,
//! and the witness tree's walk, `Drop`, `Clone`, `PartialEq` and `Debug` at
//! depth and against their derived forms.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;

use super::{analyze, Analysis, FairnessRefinementStep, Filter, Outcome};
use crate::fairness::constraint::{Constraint, Obligation, Strength};
use crate::fairness::error::FairnessError;
use crate::fairness::graph::{EdgeLabel, Graph, GraphView, Identity, Vertex};
use crate::fairness::scc::live_components;

const DEPTH: usize = 100_000;
const DROP_DEPTH: usize = 1_000_000;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("spawns")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// The recursive filter the explicit-stack loop replaced, kept as the
/// oracle: the same `live_components` calls in the same order, so the same
/// charges, the same errors and the same witness tree.
impl<G: GraphView> Filter<'_, G> {
    fn analyze_recursive(
        &self,
        within: &BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
    ) -> Result<Vec<Analysis>, FairnessError> {
        live_components(self.graph, within, removed, self.cancel)?
            .into_iter()
            .map(|component| -> Result<Analysis, FairnessError> {
                let members: BTreeSet<Vertex> = component.vertices().iter().copied().collect();
                let outcome = if component.is_trivial() {
                    Outcome::Trivial
                } else {
                    self.classify_recursive(&members, removed)?
                };
                Ok(Analysis {
                    vertices: component.vertices().to_vec(),
                    outcome,
                    removed: removed.clone(),
                })
            })
            .collect()
    }

    fn classify_recursive(
        &self,
        members: &BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
    ) -> Result<Outcome, FairnessError> {
        let graph = self.graph;
        if let Some(set) = graph
            .acceptance_sets()
            .iter()
            .position(|accepting| accepting.is_disjoint(members))
        {
            return Ok(Outcome::MissingAcceptance { set });
        }
        let taken = |constraint: &Constraint| {
            self.inside(members, removed, |label| constraint.is_taken_by(label))
        };
        for (index, constraint) in self.constraints.iter().enumerate() {
            let unfair = constraint.obligation() == &Obligation::Enablement(Strength::Weak)
                && self.enabled_everywhere(members, constraint)
                && !taken(constraint);
            if unfair {
                return Ok(Outcome::UnfairWeak { constraint: index });
            }
        }
        let strong: Vec<usize> = self
            .constraints
            .iter()
            .enumerate()
            .filter(|(_, constraint)| {
                constraint.obligation() == &Obligation::Enablement(Strength::Strong)
                    && !self.enabled_nowhere(members, constraint)
                    && !taken(constraint)
            })
            .map(|(index, _)| index)
            .collect();
        let visibility = self.failing_visibility(members, removed);
        if strong.is_empty() && visibility.is_empty() {
            return Ok(Outcome::Fair);
        }
        let mut cut = removed.clone();
        for index in &visibility {
            if let Some(Obligation::Visibility { loads }) =
                self.constraints.get(*index).map(Constraint::obligation)
            {
                cut.extend(loads.iter().copied());
            }
        }
        if strong.is_empty() {
            return Ok(Outcome::UnfairVisibility {
                constraints: visibility,
                sub: self.analyze_recursive(members, &cut)?,
            });
        }
        let remaining: BTreeSet<Vertex> = members
            .iter()
            .copied()
            .filter(|vertex| {
                !strong.iter().any(|index| {
                    self.constraints
                        .get(*index)
                        .is_some_and(|constraint| self.enabled_at(*vertex, constraint))
                })
            })
            .collect();
        let refined = self.analyze_recursive(&remaining, &cut)?;
        let still: Vec<usize> = visibility
            .iter()
            .copied()
            .filter(|index| {
                self.constraints.get(*index).is_some_and(|constraint| {
                    self.inside(&remaining, removed, |label| constraint.is_owed_by(label))
                })
            })
            .collect();
        let sub = if still.is_empty() || remaining.is_empty() {
            refined
        } else {
            vec![Analysis {
                vertices: remaining.iter().copied().collect(),
                outcome: Outcome::UnfairVisibility {
                    constraints: still,
                    sub: refined,
                },
                removed: removed.clone(),
            }]
        };
        Ok(Outcome::UnfairStrong {
            constraints: strong,
            sub,
        })
    }
}

/// The derived forms of the two types, kept as the `Debug` and `PartialEq`
/// oracle: same names, same fields, derived impls.
mod derived {
    use std::collections::BTreeSet;

    use crate::fairness::graph::{Identity, Vertex};

    #[derive(Debug, PartialEq)]
    pub(super) enum Outcome {
        Trivial,
        MissingAcceptance {
            set: usize,
        },
        UnfairWeak {
            constraint: usize,
        },
        UnfairVisibility {
            constraints: Vec<usize>,
            sub: Vec<Analysis>,
        },
        UnfairStrong {
            constraints: Vec<usize>,
            sub: Vec<Analysis>,
        },
        Fair,
    }

    #[derive(Debug, PartialEq)]
    pub(super) struct Analysis {
        pub(super) vertices: Vec<Vertex>,
        pub(super) outcome: Outcome,
        pub(super) removed: BTreeSet<Identity>,
    }
}

fn derived_outcome(outcome: &Outcome) -> derived::Outcome {
    let sub = |sub: &[Analysis]| sub.iter().map(derived_analysis).collect();
    match outcome {
        Outcome::Trivial => derived::Outcome::Trivial,
        Outcome::MissingAcceptance { set } => derived::Outcome::MissingAcceptance { set: *set },
        Outcome::UnfairWeak { constraint } => derived::Outcome::UnfairWeak {
            constraint: *constraint,
        },
        Outcome::UnfairVisibility {
            constraints,
            sub: inner,
        } => derived::Outcome::UnfairVisibility {
            constraints: constraints.clone(),
            sub: sub(inner),
        },
        Outcome::UnfairStrong {
            constraints,
            sub: inner,
        } => derived::Outcome::UnfairStrong {
            constraints: constraints.clone(),
            sub: sub(inner),
        },
        Outcome::Fair => derived::Outcome::Fair,
    }
}

fn derived_analysis(analysis: &Analysis) -> derived::Analysis {
    derived::Analysis {
        vertices: analysis.vertices.clone(),
        outcome: derived_outcome(&analysis.outcome),
        removed: analysis.removed.clone(),
    }
}

/// The recursive `fair_components` the walk replaced.
fn fair_recursive(analysis: &Analysis, into: &mut Vec<*const Analysis>) {
    match &analysis.outcome {
        Outcome::Fair => into.push(analysis),
        Outcome::UnfairStrong { sub, .. } | Outcome::UnfairVisibility { sub, .. } => {
            for inner in sub {
                fair_recursive(inner, into);
            }
        }
        Outcome::Trivial | Outcome::MissingAcceptance { .. } | Outcome::UnfairWeak { .. } => {}
    }
}

struct Rng(u64);

impl Rng {
    fn below(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        usize::try_from(self.0 % u64::try_from(bound).expect("fits")).expect("fits")
    }

    fn identity(&mut self) -> Identity {
        Identity::new(u64::try_from(self.below(5)).expect("fits"))
    }

    fn identities(&mut self) -> Vec<Identity> {
        (0..self.below(3)).map(|_| self.identity()).collect()
    }
}

/// A random graph of up to 7 vertices with labelled edges, enabled sets,
/// acceptance sets and a mixed fairness set.
fn random_graph(rng: &mut Rng) -> (Graph, Vec<Constraint>) {
    let mut graph = Graph::new();
    let count = 1 + rng.below(7);
    let vertices: Vec<Vertex> = (0..count)
        .map(|_| {
            let enabled = rng.identities();
            graph.add_vertex(enabled)
        })
        .collect();
    for _ in 0..rng.below(3 * count + 1) {
        let from = vertices[rng.below(count)];
        let to = vertices[rng.below(count)];
        let label = if rng.below(6) == 0 {
            EdgeLabel::Stutter
        } else {
            EdgeLabel::Transition(rng.identity())
        };
        graph
            .add_edge(from, to, label)
            .expect("both vertices exist");
    }
    for _ in 0..rng.below(3) {
        let members: Vec<Vertex> = vertices
            .iter()
            .copied()
            .filter(|_| rng.below(2) == 0)
            .collect();
        graph.add_acceptance_set(members).expect("members exist");
    }
    let constraints = (0..rng.below(4))
        .map(|_| match rng.below(3) {
            0 => Constraint::weak(rng.identities()),
            1 => Constraint::strong(rng.identities()),
            _ => Constraint::visibility(rng.identities(), rng.identities()),
        })
        .collect();
    (graph, constraints)
}

/// A handle that cancels itself at its `at`th charge, and counts charges.
fn cancelling_at(at: usize) -> (Cancel, Arc<AtomicUsize>) {
    let charges = Arc::new(AtomicUsize::new(0));
    let slot: Arc<OnceLock<Cancel>> = Arc::new(OnceLock::new());
    let cancel = {
        let charges = Arc::clone(&charges);
        let slot = Arc::clone(&slot);
        Cancel::observing(move || {
            let seen = charges.fetch_add(1, Ordering::Relaxed) + 1;
            if seen == at {
                if let Some(cancel) = slot.get() {
                    cancel.cancel(CancelCause::Requested);
                }
            }
        })
    };
    // The observer holds the handle it cancels; the cycle lives for the
    // test only.
    let _ = slot.set(cancel.clone());
    (cancel, charges)
}

/// The explicit-stack filter returns what the recursive one did (the
/// witness tree, the unknown-vertex refusal, the cancellation) and charges
/// its handle the same number of times, on random graphs and fairness sets,
/// with cancellation at every charge position.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn the_filter_loop_matches_the_recursive_filter() {
    let mut rng = Rng(0x5DEE_CE66_D1CE_4E5B);
    let mut refined = 0;
    let mut cancelled = 0;
    for round in 0..4_000 {
        let (graph, constraints) = random_graph(&mut rng);
        let mut within: BTreeSet<Vertex> = graph.vertices().collect();
        if round % 50 == 0 {
            within.insert(Vertex::new(graph.vertex_count()));
        }
        let at = if round % 3 == 0 {
            1 + rng.below(12)
        } else {
            usize::MAX
        };
        let (old_cancel, old_charges) = cancelling_at(at);
        let expected = Filter {
            graph: &graph,
            constraints: &constraints,
            cancel: &old_cancel,
        }
        .analyze_recursive(&within, &BTreeSet::new());
        let (new_cancel, new_charges) = cancelling_at(at);
        let actual = analyze(&graph, &within, &constraints, &new_cancel);
        assert_eq!(
            actual
                .as_ref()
                .map(|list| list.iter().map(derived_analysis).collect::<Vec<_>>()),
            expected
                .as_ref()
                .map(|list| list.iter().map(derived_analysis).collect::<Vec<_>>()),
            "round {round}"
        );
        assert_eq!(
            new_charges.load(Ordering::Relaxed),
            old_charges.load(Ordering::Relaxed),
            "round {round}: charges"
        );
        cancelled += usize::from(expected == Err(FairnessError::Cancelled));
        if let Ok(list) = &expected {
            refined += Analysis::steps(list)
                .filter(|step| matches!(step, FairnessRefinementStep::Enter(analysis) if !analysis.refinement().is_empty()))
                .count();
        }
    }
    assert!(refined > 200, "the generator refines: {refined}");
    assert!(cancelled > 100, "the generator cancels: {cancelled}");
}

/// A random witness tree up to `depth` refinements deep.
fn random_tree(rng: &mut Rng, depth: usize) -> Analysis {
    let vertices = (0..rng.below(3))
        .map(|_| Vertex::new(rng.below(9)))
        .collect();
    let removed = rng.identities().into_iter().collect();
    let sub = |rng: &mut Rng| -> Vec<Analysis> {
        if depth == 0 {
            return Vec::new();
        }
        (0..rng.below(4))
            .map(|_| random_tree(rng, depth - 1))
            .collect()
    };
    let constraints = |rng: &mut Rng| (0..rng.below(3)).map(|_| rng.below(5)).collect();
    let outcome = match rng.below(6) {
        0 => Outcome::Trivial,
        1 => Outcome::MissingAcceptance { set: rng.below(3) },
        2 => Outcome::UnfairWeak {
            constraint: rng.below(3),
        },
        3 => Outcome::UnfairVisibility {
            constraints: constraints(rng),
            sub: sub(rng),
        },
        4 => Outcome::UnfairStrong {
            constraints: constraints(rng),
            sub: sub(rng),
        },
        _ => Outcome::Fair,
    };
    Analysis {
        vertices,
        outcome,
        removed,
    }
}

/// `Debug` (plain and `{:#?}`), `Clone`, `PartialEq` and the fair-component
/// walk give what the derived impls and the recursive walk gave, on random
/// witness trees, for both types.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn hand_impls_match_the_derived_forms_and_the_recursive_walk() {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let mut previous = random_tree(&mut rng, 3);
    for round in 0..3_000 {
        let tree = random_tree(&mut rng, 4);
        let derived = derived_analysis(&tree);
        assert_eq!(format!("{tree:?}"), format!("{derived:?}"), "round {round}");
        assert_eq!(
            format!("{tree:#?}"),
            format!("{derived:#?}"),
            "round {round}"
        );
        let outcome = tree.outcome();
        let derived_outcome = derived_outcome(outcome);
        assert_eq!(format!("{outcome:?}"), format!("{derived_outcome:?}"));
        assert_eq!(format!("{outcome:#?}"), format!("{derived_outcome:#?}"));

        let copy = tree.clone();
        assert_eq!(derived_analysis(&copy), derived);
        assert!(copy == tree);
        assert_eq!(outcome.clone(), *outcome);
        assert_eq!(
            tree == previous,
            derived == derived_analysis(&previous),
            "round {round}: equality"
        );
        assert_eq!(
            tree.outcome() == previous.outcome(),
            derived.outcome == derived_analysis(&previous).outcome,
            "round {round}: outcome equality"
        );

        let mut expected = Vec::new();
        fair_recursive(&tree, &mut expected);
        let found: Vec<*const Analysis> = tree
            .fair_components()
            .map(|analysis| analysis as *const Analysis)
            .collect();
        assert_eq!(found, expected, "round {round}: fair components");
        assert_eq!(
            tree.first_fair()
                .map(|analysis| analysis as *const Analysis),
            expected.first().copied()
        );
        previous = tree;
    }
}

/// A chain `depth` refinements deep, alternating strong and visibility
/// steps, whose innermost analysis is fair.
fn chain(depth: usize) -> Analysis {
    let mut analysis = Analysis {
        vertices: vec![Vertex::new(depth)],
        outcome: Outcome::Fair,
        removed: BTreeSet::new(),
    };
    for level in (0..depth).rev() {
        let sub = vec![analysis];
        let constraints = vec![level];
        analysis = Analysis {
            vertices: vec![Vertex::new(level)],
            outcome: if level % 2 == 0 {
                Outcome::UnfairStrong { constraints, sub }
            } else {
                Outcome::UnfairVisibility { constraints, sub }
            },
            removed: BTreeSet::new(),
        };
    }
    analysis
}

/// FR-356-AC-8: a 1,000,000-deep witness tree drops on a 512 KiB stack.
#[trace("FR-356-AC-8", "TC-902")]
#[test]
fn a_deep_witness_tree_drops_on_a_small_stack() {
    on_small_stack(|| drop(chain(DROP_DEPTH)));
}

/// A 100,000-deep witness tree is walked, its fair component found, and it
/// is cloned, compared and printed, on a 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_witness_tree_is_walked_cloned_compared_and_printed_on_a_small_stack() {
    on_small_stack(|| {
        let tree = chain(DEPTH);
        let entered = Analysis::steps(std::slice::from_ref(&tree))
            .filter(|step| matches!(step, FairnessRefinementStep::Enter(_)))
            .count();
        assert_eq!(entered, DEPTH + 1);
        let fair = tree.first_fair().expect("the innermost analysis is fair");
        assert_eq!(fair.vertices(), [Vertex::new(DEPTH)]);
        assert_eq!(Analysis::fair_in(std::slice::from_ref(&tree)).count(), 1);

        let copy = tree.clone();
        assert!(copy == tree);
        assert!(copy.outcome() == tree.outcome());
        let different = chain(DEPTH - 1);
        assert!(different != tree);

        let printed = format!("{tree:?}");
        assert!(printed.starts_with("Analysis { vertices: [Vertex(0)], outcome: UnfairStrong"));
        assert_eq!(printed.matches("Analysis {").count(), DEPTH + 1);
        assert!(format!("{:?}", tree.outcome()).starts_with("UnfairStrong { constraints: [0]"));
    });
}

/// The alternate `Debug` form indents each refinement level, so its text
/// grows with the square of the depth; a 2,000-deep tree prints it on a
/// 512 KiB stack.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_witness_tree_prints_in_the_alternate_form_on_a_small_stack() {
    on_small_stack(|| {
        let tree = chain(2_000);
        let printed = format!("{tree:#?}");
        assert_eq!(printed.matches("Analysis {").count(), 2_001);
        assert!(printed.ends_with("\n}"));
    });
}
