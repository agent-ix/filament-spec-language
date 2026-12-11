// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain data of FR-244's zone certificate, which the zone engine writes and
//! the certificate checker reads. Nothing here checks a certificate: `Debug`,
//! `Clone`, `Eq` and `Drop` only walk the stored shape.

use std::fmt;

use filament_exact::{Integer, NodeKey};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::PlaceConstraint;

use crate::certificate::simulation::vocabulary::CertifiedPosition;
use crate::refinement::failure::vocabulary::Taken;
use crate::task_transition::TaskTransitionTemplate;

/// FR-712's state-graph certificate extension.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StateGraphPart {
    /// The checked form this part proves.
    pub form: StateGraphCertificateForm,
    /// The node positions in `ZoneCertificate::nodes` that belong to E(P).
    pub ef_nodes: Vec<usize>,
}

/// State-graph form carried by the FR-712 certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateGraphCertificateForm {
    /// `possible`.
    Possible,
    /// `always possible`.
    AlwaysPossible,
    /// `unique path`.
    UniquePath,
}

impl StateGraphCertificateForm {
    /// The FR-712 certificate form spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Possible => "possible",
            Self::AlwaysPossible => "always-possible",
            Self::UniquePath => "unique-path",
        }
    }
}

/// The non-Zeno premise stated by a timed liveness result (FR-235).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NonZeno {
    /// The product has no accepting cycle even without time divergence.
    NotRequired,
    /// The proof excludes accepting cycles that do not diverge in time.
    Assumed,
    /// The refuted lasso's loop diverges in time.
    Checked,
    /// No admitted time-divergent behavior exists.
    Refuted,
}

impl NonZeno {
    /// FSpec FR-416's result-entry spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NotRequired => "not-required",
            Self::Assumed => "assumed",
            Self::Checked => "checked",
            Self::Refuted => "refuted",
        }
    }
}

/// The `automaton_state` of a liveness-product node past an undefined
/// reading (FR-245): no claim automaton state, since the claim is read no
/// further. The node is in every automaton acceptance set, so the component
/// reasons show that no fair behaviour passes through the reading.
pub const UNDEFINED_POSITION_STATE: usize = u32::MAX as usize;

/// What a node of FR-240's liveness product carries beyond a search
/// node: the instance whose claim automaton it reads, and how it was
/// entered, which places it in the product's acceptance sets.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProductMark {
    /// The index of the `over` instance, in the subject's order.
    pub instance: usize,
    /// Entered by a position: the initial position, a step or a stutter.
    pub positioned: bool,
    /// Entered by the divergence clock's reset, or under a tick source by
    /// a tick.
    pub divergent: bool,
    /// In the idle tail (FR-231): the behaviour takes no further step.
    pub tail: bool,
}

/// A product edge that is no position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SilentMove {
    /// A delay into the next cell of the node's state (FR-240's split by
    /// the fairness guards).
    Wait,
    /// The reset of the divergence clock `z`, the zone's last clock, once
    /// it has reached 1 (the non-Zeno construction).
    Diverge,
    /// A refinement form's death by time (FR-899 "Timed subjects"): while
    /// time passes in the node, the alive abstract candidates of the source
    /// position at the indices `candidates` (sorted, none repeated) stop
    /// satisfying their own time invariants together, and no other alive
    /// candidate does. The target position is the source position without
    /// them; with none left, the target is a `locked` entry node (the delay
    /// would leave the abstract invariant). The edge consumes no `taken`.
    Dies {
        /// The indices of the dying candidates in the source position's
        /// abstract states.
        candidates: Vec<usize>,
    },
}

/// A component numbering (FR-244's Büchi part): every edge between
/// numbered nodes goes to an equal or greater index, so every cycle lies in
/// one component.
///
/// Its `Clone`, `Debug`, `PartialEq` and `Drop` read nested numberings
/// without recursion: a crafted certificate may nest strong reasons deeper
/// than the stack (SR-1647001 FND-001, FND-004).
pub struct Components {
    /// Each node's component, by node; `None` for a node the numbering does
    /// not cover.
    pub numbering: Vec<Option<usize>>,
    /// Each component's reason, by index.
    pub reasons: Vec<ComponentReason>,
}

/// A reason of one level of a flattened [`Components`]: a leaf reason, or
/// a strong reason's constraints and the level of its nested numbering.
#[derive(Debug, PartialEq)]
enum LevelReason<'c> {
    Leaf(&'c ComponentReason),
    Strong(&'c [FairnessMember], usize),
}

/// One level of a flattened [`Components`]: its numbering and reasons.
type Level<'c> = (&'c [Option<usize>], Vec<LevelReason<'c>>);

impl Components {
    /// Every numbering of `self`, nested ones included, breadth first:
    /// level 0 is `self`, and a strong reason names the later level of its
    /// nested numbering. Read without recursion.
    fn levels(&self) -> Vec<Level<'_>> {
        let mut order: Vec<&Self> = vec![self];
        let mut levels = Vec::new();
        let mut at = 0;
        while let Some(&components) = order.get(at) {
            let mut reasons = Vec::with_capacity(components.reasons.len());
            for reason in &components.reasons {
                reasons.push(match reason {
                    ComponentReason::Strong {
                        constraints,
                        nested,
                    } => {
                        order.push(nested);
                        LevelReason::Strong(constraints, order.len() - 1)
                    }
                    leaf => LevelReason::Leaf(leaf),
                });
            }
            levels.push((components.numbering.as_slice(), reasons));
            at += 1;
        }
        levels
    }
}

impl Clone for Components {
    /// Rebuilt from its levels, deepest first.
    fn clone(&self) -> Self {
        let levels = self.levels();
        let mut built: Vec<Option<Self>> = (0..levels.len()).map(|_| None).collect();
        for (index, (numbering, reasons)) in levels.iter().enumerate().rev() {
            let reasons = reasons
                .iter()
                .map(|reason| match reason {
                    // A leaf holds no numbering: its own clone is shallow.
                    LevelReason::Leaf(leaf) => (*leaf).clone(),
                    LevelReason::Strong(constraints, level) => ComponentReason::Strong {
                        constraints: constraints.to_vec(),
                        nested: Box::new(built[*level].take().unwrap_or_else(|| Self {
                            numbering: Vec::new(),
                            reasons: Vec::new(),
                        })),
                    },
                })
                .collect();
            built[index] = Some(Self {
                numbering: numbering.to_vec(),
                reasons,
            });
        }
        built
            .first_mut()
            .and_then(Option::take)
            .unwrap_or_else(|| Self {
                numbering: Vec::new(),
                reasons: Vec::new(),
            })
    }
}

impl PartialEq for Components {
    fn eq(&self, other: &Self) -> bool {
        self.levels() == other.levels()
    }
}

impl Eq for Components {}

impl fmt::Debug for Components {
    /// Its levels, breadth first, each strong reason naming its nested
    /// numbering's level.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Components")
            .field("levels", &self.levels())
            .finish()
    }
}

impl Drop for Components {
    /// Drops nested numberings without recursion: a crafted certificate
    /// may nest strong reasons deeper than the stack (SR-1647001 FND-001).
    fn drop(&mut self) {
        let mut pending = std::mem::take(&mut self.reasons);
        while let Some(reason) = pending.pop() {
            if let ComponentReason::Strong { mut nested, .. } = reason {
                pending.append(&mut nested.reasons);
            }
        }
    }
}

/// Why a component holds no fair accepting cycle.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ComponentReason {
    /// No edge joins two of its nodes: it holds no cycle.
    Acyclic,
    /// None of its nodes is in the acceptance set.
    Lacks(AcceptanceSet),
    /// The weak fairness constraint is enabled at every valuation of every
    /// node and taken by no edge inside.
    Weak(FairnessMember),
    /// The strong fairness constraints are taken by no edge inside, and the
    /// component without the nodes that enable any of them at some
    /// valuation has the nested numbering, each of whose components has its
    /// own reason.
    Strong {
        /// The constraints.
        constraints: Vec<FairnessMember>,
        /// The numbering of the rest.
        nested: Box<Components>,
    },
}

/// An acceptance set of the liveness product.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AcceptanceSet {
    /// The claim automaton's acceptance set at this index.
    Automaton(usize),
    /// The nodes entered by the divergence clock's reset or a tick.
    Divergence,
    /// The nodes entered by a position.
    Position,
}

/// One fairness constraint of the clause: the constraint at `constraint`
/// in the clause's fairness set, and for an `each` constraint the one
/// transition identity it is about.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FairnessMember {
    /// The constraint's index in the clause's fairness set.
    pub constraint: usize,
    /// The transition identity of an `each` constraint; `None` for a
    /// `whole` one.
    pub transition: Option<ModelTransition>,
}

/// One certificate edge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertEdge {
    /// The source node.
    pub from: usize,
    /// The step's transition identity; `None` for an idle-tail stutter
    /// position of a TT-2 claim's automaton (FR-242).
    pub transition: Option<ModelTransition>,
    /// The finite task-transition template for an FR-418 task-product edge.
    /// It is absent on source-only timed certificates.
    pub task_transition: Option<TaskTransitionTemplate>,
    /// The convex part of the step's guard taken; `None` for a stutter.
    pub part: Option<usize>,
    /// Under a dense source, the piece of a TT-2 claim's horizon axis the
    /// position lies in, as constraints on the horizon clock; `None` with
    /// no automaton, past the formula's horizon, and under a tick source
    /// (spec gap STD-493: FR-244's edge names no piece).
    pub horizon: Option<Vec<PlaceConstraint>>,
    /// The node whose zone holds, or under the aLU simulation covers, the
    /// successor.
    pub to: usize,
    /// A liveness product's silent edge; `transition` and `part` are then
    /// `None`.
    pub silent: Option<SilentMove>,
}

/// A path of certificate edges to a divergent target.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DivergenceWitness {
    /// The node the path starts at.
    pub start: usize,
    /// The edges of the path, by index.
    pub path: Vec<usize>,
    /// Where it ends.
    pub target: DivergentTarget,
}

/// A divergent target.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DivergentTarget {
    /// Under a dense source, a quiescent node, from which time diverges by
    /// the idle tail.
    Quiescent(usize),
    /// Under a tick source, a terminal node, whose stutter step counts as
    /// a tick (FR-231 "Digital time").
    Terminal(usize),
    /// A cycle of edges from and back to the path's last node, each
    /// repetition of which lets time advance.
    Cycle(Vec<usize>),
}

/// The per-clock lower and upper bounds of the aLU simulation (ADR-026
/// EZ-4). Entry `k` is clock `k + 1`'s bound; `None` is `-∞`, a clock no
/// constant is compared with. The reference clock's bounds are 0.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LuBounds<W = Integer> {
    /// `L`: the constants each clock is compared with from below.
    pub lower: Vec<Option<W>>,
    /// `U`: the constants each clock is compared with from above.
    pub upper: Vec<Option<W>>,
}

/// FR-244's refinement part: the reachability part is read over the
/// refinement product, each node's `automaton_state` an index into
/// `positions`, or `positions.len()` for a node of the locked region.
///
/// The concrete initial states' nodes are the certificate's own
/// `ZoneCertificate::initials` (FSpec FR-418): the part lists no
/// `initials` of its own.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefinementPart {
    /// FSpec FR-418 `refinement_node`: the refinement node's id.
    pub refinement_node: NodeKey,
    /// The product positions, FR-149's type.
    pub positions: Vec<CertifiedPosition>,
    /// What `check_step` took on each edge, one per entry of `edges` in
    /// order; `None` for an edge into or inside the locked region.
    pub taken: Vec<Option<Taken>>,
}
