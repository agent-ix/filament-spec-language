// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-019 FS-2's `fair` function: classify each SCC of a vertex set against
//! the acceptance sets and the fairness set, refining a component that fails
//! a strong constraint (by its enabled vertices) or a visibility constraint
//! (ADR-025 MF-2, by its load edges).
//!
//! A refinement is as deep as the input makes it, so the filter, the
//! witness tree's traversal ([`Steps`]) and its `Drop`, `Clone`,
//! `PartialEq` and `Debug` all run on explicit heap stacks (ADR-030 D-1).

use std::collections::BTreeSet;
use std::fmt;

use filament_exact::Cancel;
use fsl_foundation::walk::drop_children;
use ix_trace_rs::implements;

use crate::fairness::constraint::{Constraint, Obligation, Strength};
use crate::fairness::error::FairnessError;
use crate::fairness::graph::{EdgeLabel, GraphView, Identity, Vertex};
use crate::fairness::scc::{is_live, live_components, Component};

/// What the filter found for one component, in the order it tests: the first
/// that applies is the witness.
#[derive(Eq)]
pub enum Outcome {
    /// The component has no edge, so it holds no cycle.
    Trivial,
    /// The component holds no vertex of acceptance set `set`, the lowest
    /// such set.
    MissingAcceptance {
        /// The index of the acceptance set.
        set: usize,
    },
    /// The enablement weak constraint at `constraint`, the first such, is
    /// enabled at every vertex of the component and taken by no edge inside
    /// it.
    UnfairWeak {
        /// The constraint's index in the fairness set.
        constraint: usize,
    },
    /// Every visibility constraint in `constraints` (ADR-025 MF-2) is loaded
    /// by an edge inside the component and taken by none, so a fair loop
    /// avoids its loads. The component is refined: the edges that load any
    /// of them are removed and `sub` is the analysis of the rest. When strong
    /// constraints fail on the same component, the one refinement step
    /// (ADR-019 FS-2 as amended) is an [`Outcome::UnfairStrong`] whose `sub`
    /// is this outcome over the remaining states.
    UnfairVisibility {
        /// The indices of the failing visibility constraints, ascending.
        constraints: Vec<usize>,
        /// The analyses of the components of the refinement, in discovery
        /// order.
        sub: Vec<Analysis>,
    },
    /// Every strong constraint in `constraints` is enabled at some vertex of
    /// the component and taken by no edge inside it. The component is
    /// refined: the vertices where any of them is enabled are removed, in the
    /// same step as the load edges of every failing visibility pair, and
    /// `sub` is the analysis of the rest (with those pairs' removal stated
    /// as one [`Outcome::UnfairVisibility`] over the remaining states when
    /// they still load an edge there).
    UnfairStrong {
        /// The indices of the failing strong constraints, ascending.
        constraints: Vec<usize>,
        /// The analyses of the components of the refinement, in discovery
        /// order.
        sub: Vec<Analysis>,
    },
    /// The component satisfies every acceptance set and every constraint: it
    /// holds a fair accepting cycle.
    Fair,
}

impl Outcome {
    /// The analyses of the refinement this outcome holds: `sub` of
    /// [`Outcome::UnfairVisibility`] and [`Outcome::UnfairStrong`], and none
    /// for the other outcomes.
    pub fn refinement(&self) -> &[Analysis] {
        match self {
            Self::UnfairVisibility { sub, .. } | Self::UnfairStrong { sub, .. } => sub,
            Self::Trivial
            | Self::MissingAcceptance { .. }
            | Self::UnfairWeak { .. }
            | Self::Fair => &[],
        }
    }

    /// This outcome with `sub` in place of its refinement. `sub` is empty for
    /// an outcome that holds none.
    fn with_refinement(&self, sub: Vec<Analysis>) -> Self {
        match self {
            Self::Trivial => Self::Trivial,
            Self::MissingAcceptance { set } => Self::MissingAcceptance { set: *set },
            Self::UnfairWeak { constraint } => Self::UnfairWeak {
                constraint: *constraint,
            },
            Self::UnfairVisibility { constraints, .. } => Self::UnfairVisibility {
                constraints: constraints.clone(),
                sub,
            },
            Self::UnfairStrong { constraints, .. } => Self::UnfairStrong {
                constraints: constraints.clone(),
                sub,
            },
            Self::Fair => Self::Fair,
        }
    }

    /// Equality of everything but the refinements' contents: the variant,
    /// its indices and the refinement's length.
    fn same_head(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Trivial, Self::Trivial) | (Self::Fair, Self::Fair) => true,
            (Self::MissingAcceptance { set: left }, Self::MissingAcceptance { set: right }) => {
                left == right
            }
            (Self::UnfairWeak { constraint: left }, Self::UnfairWeak { constraint: right }) => {
                left == right
            }
            (
                Self::UnfairVisibility {
                    constraints: left,
                    sub: left_sub,
                },
                Self::UnfairVisibility {
                    constraints: right,
                    sub: right_sub,
                },
            )
            | (
                Self::UnfairStrong {
                    constraints: left,
                    sub: left_sub,
                },
                Self::UnfairStrong {
                    constraints: right,
                    sub: right_sub,
                },
            ) => left == right && left_sub.len() == right_sub.len(),
            _ => false,
        }
    }
}

impl Clone for Outcome {
    fn clone(&self) -> Self {
        self.with_refinement(self.refinement().to_vec())
    }
}

impl PartialEq for Outcome {
    fn eq(&self, other: &Self) -> bool {
        self.same_head(other) && same_trees(self.refinement(), other.refinement())
    }
}

impl fmt::Debug for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = Printer {
            pretty: f.alternate(),
            f,
            separate: false,
        };
        out.outcome_head(self, 0)?;
        if let Some(sub) = open_refinement(self) {
            out.walk(sub, 2, true)?;
            out.outcome_tail(0)?;
        }
        Ok(())
    }
}

/// One component and what the filter found for it.
#[derive(Eq)]
pub struct Analysis {
    vertices: Vec<Vertex>,
    outcome: Outcome,
    removed: BTreeSet<Identity>,
}

impl Analysis {
    /// The component's vertices, ascending.
    pub fn vertices(&self) -> &[Vertex] {
        &self.vertices
    }

    /// What the filter found.
    pub fn outcome(&self) -> &Outcome {
        &self.outcome
    }

    /// The edge identities the enclosing visibility refinements removed
    /// (ADR-025 MF-2): the component is an SCC of the subgraph without
    /// them, so a cycle or loop built inside it takes none of them.
    pub fn removed(&self) -> &BTreeSet<Identity> {
        &self.removed
    }

    /// The analyses of this component's refinement ([`Outcome::refinement`]).
    pub fn refinement(&self) -> &[Analysis] {
        self.outcome.refinement()
    }

    /// Every analysis in `analyses` and in their refinements, depth first:
    /// each analysis is entered, then its refinement is walked, then it is
    /// left, before the next one is entered. The walk keeps its own stack, so
    /// a refinement of any depth is walked on a small fixed native stack.
    pub fn steps(analyses: &[Analysis]) -> Steps<'_> {
        Steps {
            open: vec![(None, analyses.iter())],
        }
    }

    /// The first fair component under this one, depth first: this component
    /// when it is fair, otherwise the first in its refinement.
    pub fn first_fair(&self) -> Option<&Analysis> {
        self.fair_components().next()
    }

    /// Every fair component under this one, in order, depth first through
    /// the refinement: this component when it is fair, otherwise those of
    /// its refinement.
    pub fn fair_components(&self) -> Box<dyn Iterator<Item = &Analysis> + '_> {
        Self::fair_in(std::slice::from_ref(self))
    }

    /// Every fair component among `analyses`, in order, depth first through
    /// each refinement (ADR-019 FS-6).
    pub fn fair_in(analyses: &[Analysis]) -> Box<dyn Iterator<Item = &Analysis> + '_> {
        // A fair component holds no refinement, so the fair components in
        // entry order are those `fair_components` read off each refinement.
        Box::new(Self::steps(analyses).filter_map(|step| match step {
            FairnessRefinementStep::Enter(analysis)
                if matches!(analysis.outcome, Outcome::Fair) =>
            {
                Some(analysis)
            }
            FairnessRefinementStep::Enter(_) | FairnessRefinementStep::Leave(_) => None,
        }))
    }

    /// The first fair component among `analyses`, in order, depth first
    /// through each refinement (ADR-019 FS-6).
    pub fn first_fair_in(analyses: &[Analysis]) -> Option<&Analysis> {
        Self::fair_in(analyses).next()
    }
}

impl Drop for Analysis {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |analysis, out| match &mut analysis.outcome {
            Outcome::UnfairVisibility { sub, .. } | Outcome::UnfairStrong { sub, .. } => {
                out.append(sub);
            }
            Outcome::Trivial
            | Outcome::MissingAcceptance { .. }
            | Outcome::UnfairWeak { .. }
            | Outcome::Fair => {}
        });
    }
}

impl Clone for Analysis {
    fn clone(&self) -> Self {
        // Each analysis is copied when it is left, from the copies of its
        // refinement on top of `done`.
        let mut done: Vec<Analysis> = Vec::new();
        for step in Self::steps(std::slice::from_ref(self)) {
            if let FairnessRefinementStep::Leave(analysis) = step {
                let sub = done.split_off(done.len() - analysis.refinement().len());
                done.push(Self {
                    vertices: analysis.vertices.clone(),
                    outcome: analysis.outcome.with_refinement(sub),
                    removed: analysis.removed.clone(),
                });
            }
        }
        done.pop()
            .expect("walking one analysis leaves exactly its copy")
    }
}

impl PartialEq for Analysis {
    fn eq(&self, other: &Self) -> bool {
        same_trees(std::slice::from_ref(self), std::slice::from_ref(other))
    }
}

impl fmt::Debug for Analysis {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut out = Printer {
            pretty: f.alternate(),
            f,
            separate: false,
        };
        out.walk(std::slice::from_ref(self), 0, false)
    }
}

/// Whether two lists of analyses are equal, refinements included: walked
/// side by side, the same steps compare equal one by one.
fn same_trees(left: &[Analysis], right: &[Analysis]) -> bool {
    let mut left = Analysis::steps(left);
    let mut right = Analysis::steps(right);
    loop {
        match (left.next(), right.next()) {
            (None, None) => return true,
            (
                Some(FairnessRefinementStep::Enter(left)),
                Some(FairnessRefinementStep::Enter(right)),
            ) => {
                let same = left.vertices == right.vertices
                    && left.outcome.same_head(&right.outcome)
                    && left.removed == right.removed;
                if !same {
                    return false;
                }
            }
            (Some(FairnessRefinementStep::Leave(_)), Some(FairnessRefinementStep::Leave(_))) => {}
            _ => return false,
        }
    }
}

/// One step of [`Analysis::steps`].
#[derive(Clone, Copy, Debug)]
pub enum FairnessRefinementStep<'a> {
    /// The walk reached this analysis; its refinement comes next.
    Enter(&'a Analysis),
    /// The walk finished this analysis and its refinement.
    Leave(&'a Analysis),
}

/// The depth-first walk of [`Analysis::steps`].
pub struct Steps<'a> {
    /// The analyses entered and not yet left, each with the rest of its
    /// refinement; the bottom entry holds the walked list itself.
    open: Vec<(Option<&'a Analysis>, std::slice::Iter<'a, Analysis>)>,
}

impl Steps<'_> {
    /// How many analyses are entered and not yet left.
    pub fn depth(&self) -> usize {
        self.open.len().saturating_sub(1)
    }
}

impl<'a> Iterator for Steps<'a> {
    type Item = FairnessRefinementStep<'a>;

    fn next(&mut self) -> Option<FairnessRefinementStep<'a>> {
        let (parent, rest) = self.open.last_mut()?;
        if let Some(analysis) = rest.next() {
            self.open
                .push((Some(analysis), analysis.refinement().iter()));
            return Some(FairnessRefinementStep::Enter(analysis));
        }
        let parent = *parent;
        self.open.pop();
        parent.map(FairnessRefinementStep::Leave)
    }
}

/// The refinement an outcome's `Debug` text lists between brackets: `sub`
/// of a refining outcome, when it is not empty.
fn open_refinement(outcome: &Outcome) -> Option<&[Analysis]> {
    let sub = outcome.refinement();
    let refining = matches!(
        outcome,
        Outcome::UnfairVisibility { .. } | Outcome::UnfairStrong { .. }
    );
    (refining && !sub.is_empty()).then_some(sub)
}

/// Writes the `Debug` text the derived impls of [`Analysis`] and
/// [`Outcome`] would write, in both the plain and the alternate (`{:#?}`)
/// form, from [`Steps`] instead of recursion. `indent` counts four-space
/// levels of the alternate form.
struct Printer<'f, 'g> {
    f: &'f mut fmt::Formatter<'g>,
    pretty: bool,
    /// Whether a list item was just finished, so the next one needs a
    /// separator in the plain form.
    separate: bool,
}

impl Printer<'_, '_> {
    fn text(&mut self, text: &str) -> fmt::Result {
        self.f.write_str(text)
    }

    /// The alternate form's line break before an item at `indent`.
    fn line(&mut self, indent: usize) -> fmt::Result {
        if self.pretty {
            self.f.write_str("\n")?;
            for _ in 0..indent {
                self.f.write_str("    ")?;
            }
        }
        Ok(())
    }

    /// A field value with no nested analysis, at `indent`.
    fn value(&mut self, value: &dyn fmt::Debug, indent: usize) -> fmt::Result {
        if self.pretty {
            let text = format!("{value:#?}");
            for (index, line) in text.split('\n').enumerate() {
                if index > 0 {
                    self.line(indent)?;
                }
                self.f.write_str(line)?;
            }
            Ok(())
        } else {
            write!(self.f, "{value:?}")
        }
    }

    /// `name: value` as the `index`th field of a struct at `indent`.
    fn field(
        &mut self,
        index: usize,
        name: &str,
        value: Option<&dyn fmt::Debug>,
        indent: usize,
    ) -> fmt::Result {
        if self.pretty {
            if index > 0 {
                self.text(",")?;
            }
            self.line(indent + 1)?;
        } else {
            self.text(if index > 0 { ", " } else { " " })?;
        }
        self.text(name)?;
        self.text(": ")?;
        match value {
            Some(value) => self.value(value, indent + 1),
            None => Ok(()),
        }
    }

    /// The end of a struct at `indent`.
    fn close(&mut self, indent: usize) -> fmt::Result {
        if self.pretty {
            self.text(",")?;
            self.line(indent)?;
            self.text("}")
        } else {
            self.text(" }")
        }
    }

    /// An outcome at `indent` up to the opening bracket of a refinement it
    /// lists ([`open_refinement`]), or the whole outcome otherwise.
    fn outcome_head(&mut self, outcome: &Outcome, indent: usize) -> fmt::Result {
        match outcome {
            Outcome::Trivial => self.text("Trivial"),
            Outcome::Fair => self.text("Fair"),
            Outcome::MissingAcceptance { set } => {
                self.text("MissingAcceptance {")?;
                self.field(0, "set", Some(set), indent)?;
                self.close(indent)
            }
            Outcome::UnfairWeak { constraint } => {
                self.text("UnfairWeak {")?;
                self.field(0, "constraint", Some(constraint), indent)?;
                self.close(indent)
            }
            Outcome::UnfairVisibility { constraints, sub }
            | Outcome::UnfairStrong { constraints, sub } => {
                self.text(if matches!(outcome, Outcome::UnfairStrong { .. }) {
                    "UnfairStrong {"
                } else {
                    "UnfairVisibility {"
                })?;
                self.field(0, "constraints", Some(constraints), indent)?;
                self.field(1, "sub", None, indent)?;
                if sub.is_empty() {
                    self.text("[]")?;
                    self.close(indent)
                } else {
                    self.text("[")?;
                    self.separate = false;
                    Ok(())
                }
            }
        }
    }

    /// The end of an outcome at `indent` whose refinement list was opened.
    fn outcome_tail(&mut self, indent: usize) -> fmt::Result {
        self.line(indent + 1)?;
        self.text("]")?;
        self.close(indent)
    }

    /// An analysis at `indent` up to its refinement's items, or all of it
    /// when it lists none.
    fn analysis_head(&mut self, analysis: &Analysis, indent: usize) -> fmt::Result {
        self.text("Analysis {")?;
        self.field(0, "vertices", Some(&analysis.vertices), indent)?;
        self.field(1, "outcome", None, indent)?;
        self.outcome_head(&analysis.outcome, indent + 1)?;
        if open_refinement(&analysis.outcome).is_none() {
            self.analysis_tail(analysis, indent)?;
        }
        Ok(())
    }

    /// The fields of an analysis at `indent` after its outcome.
    fn analysis_tail(&mut self, analysis: &Analysis, indent: usize) -> fmt::Result {
        self.field(2, "removed", Some(&analysis.removed), indent)?;
        self.close(indent)
    }

    /// `analyses` with every refinement, the top ones at `indent`; `listed`
    /// says whether they are the items of an opened list (rather than one
    /// bare value). The list's brackets are the caller's.
    fn walk(&mut self, analyses: &[Analysis], indent: usize, listed: bool) -> fmt::Result {
        let mut steps = Analysis::steps(analyses);
        while let Some(step) = steps.next() {
            match step {
                FairnessRefinementStep::Enter(analysis) => {
                    // The item's indent: three levels per refinement (the
                    // analysis, its outcome and the outcome's list).
                    let depth = steps.depth() - 1;
                    let at = indent + 3 * depth;
                    if depth > 0 || listed {
                        if self.pretty {
                            self.line(at)?;
                        } else if self.separate {
                            self.text(", ")?;
                        }
                    }
                    self.analysis_head(analysis, at)?;
                }
                FairnessRefinementStep::Leave(analysis) => {
                    let depth = steps.depth();
                    let at = indent + 3 * depth;
                    if open_refinement(&analysis.outcome).is_some() {
                        self.outcome_tail(at + 1)?;
                        self.analysis_tail(analysis, at)?;
                    }
                    if depth > 0 || listed {
                        if self.pretty {
                            self.text(",")?;
                        }
                        self.separate = true;
                    }
                }
            }
        }
        Ok(())
    }
}

/// `fair` over the vertex set `within`: decompose the subgraph it induces
/// into SCCs in discovery order and classify each against `graph`'s
/// acceptance sets and `constraints`. A component that fails strong or
/// visibility constraints is refined and analysed again, so the result is
/// the whole witness tree the certificate checker reads.
///
/// `cancel` is charged before each decomposition and each vertex entered.
///
/// # Errors
///
/// [`FairnessError::UnknownVertex`] when `within` names a vertex not in the
/// graph; [`FairnessError::Cancelled`] when `cancel` is cancelled.
pub fn analyze<G: GraphView>(
    graph: &G,
    within: &BTreeSet<Vertex>,
    constraints: &[Constraint],
    cancel: &Cancel,
) -> Result<Vec<Analysis>, FairnessError> {
    Filter {
        graph,
        constraints,
        cancel,
    }
    .analyze(within, &BTreeSet::new())
}

/// One run of the filter. Each level reads the subgraph induced by its
/// vertices with the edges taking `removed` left out: the loads that
/// enclosing visibility refinements removed.
struct Filter<'a, G: GraphView> {
    graph: &'a G,
    constraints: &'a [Constraint],
    cancel: &'a Cancel,
}

/// One decomposition the filter is classifying, component by component.
struct Level {
    /// The components not classified yet, in discovery order.
    components: std::vec::IntoIter<Component>,
    /// The load edges the enclosing visibility refinements removed.
    removed: BTreeSet<Identity>,
    /// The analyses of the components classified so far.
    done: Vec<Analysis>,
    /// For a refinement, the vertices of the component it refines in the
    /// level below and how that component's outcome is finished.
    refines: Option<(Vec<Vertex>, Refining)>,
}

/// A component whose outcome waits for the analysis of its refinement.
enum Refining {
    /// Only visibility constraints failed; the refinement is the component
    /// itself without their load edges.
    Visibility {
        constraints: Vec<usize>,
        members: BTreeSet<Vertex>,
    },
    /// Strong constraints failed (and maybe visibility ones); the refinement
    /// is `remaining`, the component without their enabled vertices.
    Strong {
        strong: Vec<usize>,
        visibility: Vec<usize>,
        remaining: BTreeSet<Vertex>,
    },
}

impl Refining {
    /// The vertices whose decomposition is the refinement.
    fn within(&self) -> &BTreeSet<Vertex> {
        match self {
            Self::Visibility { members, .. } => members,
            Self::Strong { remaining, .. } => remaining,
        }
    }
}

/// What [`Filter::classify`] decided for a component that holds an edge.
enum Classified {
    /// The outcome, with no refinement to analyse.
    Done(Outcome),
    /// The component is refined: analyse [`Refining::within`] without the
    /// edges taking `cut`, then [`Filter::refined`] finishes the outcome.
    Refine {
        cut: BTreeSet<Identity>,
        refining: Refining,
    },
}

impl<G: GraphView> Filter<'_, G> {
    /// Analyse `within` and every refinement it needs, one [`Level`] per
    /// open refinement on an explicit stack, in the order a recursive
    /// descent takes: a component's refinement is analysed completely
    /// before the next component of its level is classified.
    fn analyze(
        &self,
        within: &BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
    ) -> Result<Vec<Analysis>, FairnessError> {
        let mut levels = vec![self.level(within, removed.clone())?];
        loop {
            let Some(level) = levels.last_mut() else {
                unreachable!("the root level is popped only to return its analyses")
            };
            if let Some(component) = level.components.next() {
                let members: BTreeSet<Vertex> = component.vertices().iter().copied().collect();
                let outcome = if component.is_trivial() {
                    Outcome::Trivial
                } else {
                    match self.classify(members, &level.removed)? {
                        Classified::Done(outcome) => outcome,
                        Classified::Refine { cut, refining } => {
                            let vertices = component.vertices().to_vec();
                            let mut next = self.level(refining.within(), cut)?;
                            next.refines = Some((vertices, refining));
                            levels.push(next);
                            continue;
                        }
                    }
                };
                level.done.push(Analysis {
                    vertices: component.vertices().to_vec(),
                    outcome,
                    removed: level.removed.clone(),
                });
                continue;
            }
            let Some(finished) = levels.pop() else {
                unreachable!("a level was just read")
            };
            let Level { done, refines, .. } = finished;
            let Some((vertices, refining)) = refines else {
                return Ok(done);
            };
            let Some(parent) = levels.last_mut() else {
                unreachable!("a refinement level sits on the level whose component it refines")
            };
            let outcome = self.refined(refining, done, &parent.removed);
            parent.done.push(Analysis {
                vertices,
                outcome,
                removed: parent.removed.clone(),
            });
        }
    }

    /// Decompose `within` without the edges taking `removed`.
    fn level(
        &self,
        within: &BTreeSet<Vertex>,
        removed: BTreeSet<Identity>,
    ) -> Result<Level, FairnessError> {
        let components = live_components(self.graph, within, &removed, self.cancel)?;
        Ok(Level {
            components: components.into_iter(),
            removed,
            done: Vec::new(),
            refines: None,
        })
    }

    /// The outcome for a component that holds an edge, or the refinement it
    /// needs analysed first.
    fn classify(
        &self,
        members: BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
    ) -> Result<Classified, FairnessError> {
        let graph = self.graph;
        if let Some(set) = graph
            .acceptance_sets()
            .iter()
            .position(|accepting| accepting.is_disjoint(&members))
        {
            return Ok(Classified::Done(Outcome::MissingAcceptance { set }));
        }
        let taken = |constraint: &Constraint| {
            self.inside(&members, removed, |label| constraint.is_taken_by(label))
        };
        for (index, constraint) in self.constraints.iter().enumerate() {
            let unfair = constraint.obligation() == &Obligation::Enablement(Strength::Weak)
                && self.enabled_everywhere(&members, constraint)
                && !taken(constraint);
            if unfair {
                return Ok(Classified::Done(Outcome::UnfairWeak { constraint: index }));
            }
        }
        // ADR-019 FS-2 as amended by ADR-025 MF-2: the states of every
        // failing strong constraint and the load edges of every failing
        // visibility pair are removed in one refinement step.
        let strong: Vec<usize> = self
            .constraints
            .iter()
            .enumerate()
            .filter(|(_, constraint)| {
                constraint.obligation() == &Obligation::Enablement(Strength::Strong)
                    && !self.enabled_nowhere(&members, constraint)
                    && !taken(constraint)
            })
            .map(|(index, _)| index)
            .collect();
        let visibility = self.failing_visibility(&members, removed);
        if strong.is_empty() && visibility.is_empty() {
            return Ok(Classified::Done(Outcome::Fair));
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
            return Ok(Classified::Refine {
                cut,
                refining: Refining::Visibility {
                    constraints: visibility,
                    members,
                },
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
        Ok(Classified::Refine {
            cut,
            refining: Refining::Strong {
                strong,
                visibility,
                remaining,
            },
        })
    }

    /// The outcome of a refined component, once `refined`, the analyses of
    /// its refinement, is known. `removed` is the component's own level's.
    fn refined(
        &self,
        refining: Refining,
        refined: Vec<Analysis>,
        removed: &BTreeSet<Identity>,
    ) -> Outcome {
        let (strong, visibility, remaining) = match refining {
            Refining::Visibility { constraints, .. } => {
                return Outcome::UnfairVisibility {
                    constraints,
                    sub: refined,
                };
            }
            Refining::Strong {
                strong,
                visibility,
                remaining,
            } => (strong, visibility, remaining),
        };
        // The pairs whose loads the one step also removed, among those the
        // remaining states still load: the certificate states their removal
        // as an `UnfairVisibility` over the remaining states, below the
        // `UnfairStrong` (ADR-018 PC-4), with the same refinement. Only the
        // pairs that failed on the whole component are listed: a pair whose
        // fresh loads all touched a removed state fails only below, inside
        // `refined`, where its own witness states it.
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
        Outcome::UnfairStrong {
            constraints: strong,
            sub,
        }
    }

    /// The visibility constraints a live edge inside `members` loads and no
    /// live edge inside takes (ADR-025 MF-2), ascending.
    fn failing_visibility(
        &self,
        members: &BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
    ) -> Vec<usize> {
        self.constraints
            .iter()
            .enumerate()
            .filter(|(_, constraint)| {
                matches!(constraint.obligation(), Obligation::Visibility { .. })
                    && self.inside(members, removed, |label| constraint.is_owed_by(label))
                    && !self.inside(members, removed, |label| constraint.is_taken_by(label))
            })
            .map(|(index, _)| index)
            .collect()
    }

    fn enabled_at(&self, vertex: Vertex, constraint: &Constraint) -> bool {
        self.graph
            .enabled(vertex)
            .and_then(|enabled| constraint.is_enabled_in(enabled))
            .unwrap_or(false)
    }

    fn enabled_everywhere(&self, members: &BTreeSet<Vertex>, constraint: &Constraint) -> bool {
        members
            .iter()
            .all(|vertex| self.enabled_at(*vertex, constraint))
    }

    fn enabled_nowhere(&self, members: &BTreeSet<Vertex>, constraint: &Constraint) -> bool {
        !members
            .iter()
            .any(|vertex| self.enabled_at(*vertex, constraint))
    }

    /// Whether a live edge between two vertices of `members` has a label
    /// `takes` admits.
    fn inside(
        &self,
        members: &BTreeSet<Vertex>,
        removed: &BTreeSet<Identity>,
        takes: impl Fn(EdgeLabel) -> bool,
    ) -> bool {
        members.iter().any(|vertex| {
            self.graph.edges_from(*vertex).any(|edge| {
                members.contains(&edge.target) && is_live(&edge, removed) && takes(edge.label)
            })
        })
    }
}

#[cfg(test)]
mod tests;
