// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-124 "The deadlock-freedom item" (ADR-018 DL-3): the request writer's
//! derived item.
//!
//! For each distinct model subject among a request's temporal and state-graph
//! items the writer adds one deadlock-freedom item, unless the subject's state
//! model declares `terminal any`. The item is `always holds(not deadlocked)`,
//! requested as (`temporal-satisfaction`, unbounded) and routed, negotiated
//! and settled as a [`ReachableInvariant`] item. Its obligation identity is
//! the subject and the fixed kind `deadlock-freedom`, so it is never an
//! authored claim's identity over the same subject.
//!
//! A refinement item (FR-144) counts as a temporal item over its concrete
//! subject: it brings that subject's deadlock-freedom item unless the
//! concrete model itself declares `terminal any`, and never one for the
//! abstract subject (ADR-020 RS-9).
//!
//! A timed subject (FR-232, ADR-026 TD-2) also gets one time-lock-freedom
//! item, with no opt-out.
//!
//! A protocol subject (FR-211, ADR-027 PD-3; FSpec FR-429) gets its
//! deadlock-freedom item the same way, unless its protocol clause declares
//! `terminal any`; the model's own `terminal` is not read for it. A protocol
//! subject with a weak `parallel` and a non-atomic shared access also gets
//! one race-freedom item (FR-224, ADR-025 DR-4; FSpec FR-438), `always
//! holds(not raced)` with the fixed kind `race-freedom` and the subject's
//! resolved models in its identity. A protocol subject and a model subject
//! over the same model are two subjects.
//!
//! Which subjects get which item is read from each caller item's
//! [`SubjectReading`]: for a model subject, the selections it reads, and
//! whether one of their models opts out, is timed or is dense; for a
//! protocol subject, its clause's node, `terminal` member and memory. The
//! request writer, [`crate::model_request::ModelRequest::derived`], writes
//! the items in FSpec FR-368's order and anchors each at its subject's
//! `model_root`, or at a protocol subject's clause node.
//!
//! [`ReachableInvariant`]: filament_semantic_value::fairness::PropertyForm::ReachableInvariant

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::protocol::{CheckedProtocol, CheckedTerminalMember};
use filament_checked::model::refinement::CheckedRefinement;
use filament_checked::model::terminal::TerminalDeclaration;
use filament_checked::model::terminal::TerminalKeys;
use filament_exact::NodeKey;
use filament_exact::{Bounds, Origin, Role, Stop, StorageBudget};
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::observation::DocumentRef;
use fsl_semantics::source::{ProtocolFacts, RefinementFacts};
use ix_trace_rs::implements;

use crate::reductions::{ObligationReductions, Reductions};

/// One temporal item over a model subject, as the writer reads it: the
/// claim's occurrence, its subject, and the checked package the subject is
/// over.
#[derive(Clone, Copy, Debug)]
pub struct ModelTemporalItem<'s, 'g, S> {
    /// The authored claim's occurrence.
    pub occurrence: &'g OccurrenceKey,
    /// The model subject (ADR-018 SM-2).
    pub subject: &'s S,
    /// The subject's checked package.
    pub package: &'g SourceCheckedGraph,
}

/// One state-graph item over a model subject, as the writer reads it.
///
/// State-graph claims share the model subject's derived deadlock-freedom
/// obligation with temporal claims (FR-165). The claim occurrence is not
/// part of that derived obligation.
#[derive(Clone, Copy, Debug)]
pub struct ModelStateGraphItem<'s, 'g, S> {
    /// The model subject (ADR-018 SM-2).
    pub subject: &'s S,
    /// The subject's checked package.
    pub package: &'g SourceCheckedGraph,
}

impl<'s, 'g, S> ModelTemporalItem<'s, 'g, S> {
    /// The item's obligation identity: its subject, borrowed, and its
    /// occurrence.
    pub fn obligation(&self) -> ItemObligation<&'s S> {
        ItemObligation {
            subject: self.subject,
            kind: ObligationKind::Authored(self.occurrence.clone()),
            reductions: ObligationReductions::default(),
        }
    }
}

/// One refinement item (FR-144), as the writer reads it: the checked
/// refinement, its concrete subject, the abstract subject's initial
/// snapshots and the checked package the refinement is declared in.
#[derive(Clone, Copy, Debug)]
pub struct ModelRefinementItem<'s, 'g, S> {
    /// The checked refinement.
    pub refinement: &'g CheckedRefinement,
    /// The refinement's FSL-only facts, at the refinement's index.
    pub facts: &'g RefinementFacts,
    /// The concrete subject (ADR-018 SM-2), which the item is over.
    pub subject: &'s S,
    /// The abstract subject's FR-106 initial snapshots.
    pub abstract_initial: &'g [DocumentRef],
    /// The declaring package.
    pub package: &'g SourceCheckedGraph,
}

impl<'s, 'g, S> ModelRefinementItem<'s, 'g, S> {
    /// The occurrence keying the refinement's requirement record; `None`
    /// for a refinement the package wrote no record for.
    pub fn occurrence(&self) -> Option<&OccurrenceKey> {
        self.facts.requirement_occurrence()
    }

    /// The item's obligation identity (FR-144, ADR-013 O-09): the concrete
    /// subject, the refinement's occurrence, which names its node, and the
    /// abstract subject's initial snapshots, so a verdict holds for exactly
    /// that concrete subject against that abstract subject. The subject is
    /// borrowed. `None` for a refinement with no record.
    pub fn obligation(&self) -> Option<ItemObligation<&'s S>> {
        Some(ItemObligation {
            subject: self.subject,
            kind: ObligationKind::Refinement {
                occurrence: self.occurrence()?.clone(),
                abstract_initial: self.abstract_initial.iter().cloned().collect(),
            },
            reductions: ObligationReductions::default(),
        })
    }
}

/// What an obligation over a subject is about (ADR-013 O-09).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ObligationKind {
    /// An authored claim, by its occurrence.
    Authored(OccurrenceKey),
    /// An authored state-graph claim, kept distinct from a temporal clause
    /// for timed zone-certificate identity.
    StateGraphAuthored(OccurrenceKey),
    /// An authored claim over a protocol subject, by its occurrence and the
    /// subject's resolved models, which are part of the protocol subject
    /// (FSpec FR-425) and so of its identity.
    ProtocolAuthored {
        /// The claim's occurrence.
        occurrence: OccurrenceKey,
        /// The checked protocol clause node, which includes its terminal
        /// member and other subject-defining checked clauses.
        protocol: Option<filament_exact::NodeKey>,
        /// The checked terminal member, which remains distinct when a
        /// clause key is reused across checked package revisions.
        terminal: Option<filament_exact::NodeKey>,
        /// The resolved model of each outermost `parallel`, by its scoped
        /// path, in ascending path order.
        models: Vec<(String, MemoryModelName)>,
    },
    /// A refinement (FR-144), by its record's occurrence and the abstract
    /// subject's initial snapshots, in ascending order.
    Refinement {
        /// The occurrence of the refinement's record.
        occurrence: OccurrenceKey,
        /// The abstract subject's initial snapshots.
        abstract_initial: BTreeSet<DocumentRef>,
    },
    /// The derived deadlock-freedom item: the fixed kind
    /// `deadlock-freedom`.
    DeadlockFreedom,
    /// The derived time-lock-freedom item (FR-232): the fixed kind
    /// `time-lock-freedom`.
    TimeLockFreedom,
    /// The derived deadlock-freedom item of a protocol subject (FSpec
    /// FR-429): the fixed kind `deadlock-freedom`, over the subject's
    /// resolved models, which are part of the protocol subject (FSpec
    /// FR-425) and so of its identity.
    ProtocolDeadlockFreedom {
        /// The checked protocol clause node this derived obligation reads.
        protocol: Option<filament_exact::NodeKey>,
        /// The checked terminal member of the protocol subject.
        terminal: Option<filament_exact::NodeKey>,
        /// The resolved model of each outermost `parallel`, by its scoped
        /// path, in ascending path order.
        models: Vec<(String, MemoryModelName)>,
    },
    /// The derived race-freedom item (FR-224, ADR-025 DR-4): the fixed kind
    /// `race-freedom`, over the subject's resolved models, which are part of
    /// its identity (ADR-013 O-09).
    RaceFreedom {
        /// The checked protocol clause node this derived obligation reads.
        protocol: Option<filament_exact::NodeKey>,
        /// The checked terminal member of the protocol subject.
        terminal: Option<filament_exact::NodeKey>,
        /// The resolved model of each outermost `parallel`, by its scoped
        /// path, in ascending path order.
        models: Vec<(String, MemoryModelName)>,
    },
    /// A protocol repeat's invariant obligation, keyed by its checked node.
    ProtocolLoopInvariant {
        /// The repeat node within its checked protocol.
        repeat: filament_checked::model::protocol::ProtocolNodeId,
        /// The checked protocol clause that owns the repeat.
        protocol: Option<filament_exact::NodeKey>,
        /// The checked terminal member of the protocol subject.
        terminal: Option<filament_exact::NodeKey>,
        /// The subject's resolved memory models.
        models: Vec<(String, MemoryModelName)>,
    },
    /// A protocol repeat's termination obligation, keyed by its checked node.
    ProtocolLoopTermination {
        /// The repeat node within its checked protocol.
        repeat: filament_checked::model::protocol::ProtocolNodeId,
        /// The checked protocol clause that owns the repeat.
        protocol: Option<filament_exact::NodeKey>,
        /// The checked terminal member of the protocol subject.
        terminal: Option<filament_exact::NodeKey>,
        /// The subject's resolved memory models.
        models: Vec<(String, MemoryModelName)>,
    },
}

/// An obligation identity over a model subject: the subject, the kind
/// and, beside the subject, the reductions the request selects (FR-159
/// "Identity"), so a reduced and an unreduced request for one claim are
/// different obligations.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ItemObligation<S> {
    /// The subject.
    pub subject: S,
    /// The kind.
    pub kind: ObligationKind,
    /// The symmetry declarations and partial-order selection; none for an
    /// unreduced request. The constraint stays out (FR-158).
    pub reductions: ObligationReductions,
}

impl<S> ItemObligation<S> {
    /// This obligation as selected with `reductions` (FR-159 "Identity").
    #[must_use]
    pub fn reduced(self, reductions: &Reductions) -> Self {
        Self {
            reductions: reductions.obligation_identity(),
            ..self
        }
    }
}

/// What the request writer reads about the subject of one caller item to
/// derive the subject's items (FR-124, FR-232, FR-243, FSpec FR-368): the
/// `model_root` node of each `model_selections` row the subject reads, and
/// whether one of the models it reads declares `terminal any` or has a
/// `time` member. Only a subject's own models count:
/// another model of the package has no effect on it.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SubjectReading {
    roots: BTreeSet<NodeKey>,
    opted_out: bool,
    timed: bool,
    /// The package's terminal node key per model alias, which a model
    /// subject's deadlock-freedom verdict is joined on (FR-411
    /// "Deadlock-freedom verdict join"). Every model's counts, since the
    /// deadlock classifier reads every declaration of the package.
    terminals: TerminalKeys,
    /// For a protocol subject, what its clause gives the derivation.
    protocol: Option<ProtocolReading>,
}

/// What a protocol subject's clause gives the derivation (FSpec FR-368,
/// FR-438).
#[derive(Clone, Debug, Eq, PartialEq)]
struct ProtocolReading {
    /// The clause's node; `None` for a clause with no node. A subject names
    /// one protocol clause, so every reading of it has the same node.
    node: Option<NodeKey>,
    /// The terminal-member identity, separate from the clause key.
    terminal: Option<NodeKey>,
    /// The resolved model of each outermost `parallel`, by scoped path, in
    /// ascending path order. They are part of the protocol subject (FSpec
    /// FR-425), so two readings with other models are two subjects.
    models: Vec<(String, MemoryModelName)>,
    /// Whether a resolved model is weak and an access is non-atomic, which
    /// gives the subject its race-freedom item (FR-224, FSpec FR-438).
    races: bool,
    /// Each repeat with an authored loop proof, in checked source order.
    loop_proofs: Vec<filament_checked::model::protocol::ProtocolNodeId>,
    /// Proof-carrying repeats that need a variant proof rather than a maximum.
    unbounded_loop_proofs: BTreeSet<filament_checked::model::protocol::ProtocolNodeId>,
}

impl ProtocolReading {
    /// The synthetic source-map occurrence for one checked repeat node.
    fn repeat_anchor(
        &self,
        repeat: filament_checked::model::protocol::ProtocolNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<OccurrenceKey>, Stop> {
        let (Some(node), Ok(ordinal)) = (self.node.clone(), u64::try_from(repeat.index())) else {
            return Ok(None);
        };
        let role = Role::construct("repeat".to_owned(), bounds, storage)?;
        Ok(Some(OccurrenceKey::new(
            node,
            Origin::construct(role, ordinal, bounds, storage)?,
        )))
    }
}

impl SubjectReading {
    /// The reading of a subject over `package` that reads the
    /// `model_selections` rows whose identities `reads` holds for.
    #[implements("FR-480-AC-22")]
    pub fn read(package: &SourceCheckedGraph, reads: impl Fn(&str) -> bool) -> Self {
        let own = |model: &str| {
            package
                .checked()
                .model_package_identity(model)
                .is_some_and(&reads)
        };
        Self {
            roots: package
                .model_roots()
                .filter(|(selection, _)| reads(&selection.identity))
                .map(|(_, key)| key)
                .collect(),
            opted_out: package.checked().terminals().iter().any(|terminal| {
                own(terminal.model()) && matches!(terminal.declaration(), TerminalDeclaration::Any)
            }),
            timed: package
                .time_sources()
                .iter()
                .any(|source| reads(source.model_node.package())),
            terminals: package.checked().terminal_keys(),
            protocol: None,
        }
    }

    /// The terminal node keys of the subject's package (FR-411
    /// "Deadlock-freedom verdict join"): those of the first caller item
    /// over the subject.
    pub fn terminals(&self) -> &TerminalKeys {
        &self.terminals
    }

    /// Whether a model the subject reads declares `terminal any`, which
    /// opts it out of the deadlock-freedom item (FR-124).
    pub fn opted_out(&self) -> bool {
        self.opted_out
    }

    /// Whether a model the subject reads is timed (ADR-026 TS-1), which
    /// gives it the time-lock-freedom item (FR-232) and routes its derived
    /// items to EN-6 alone (FR-243).
    pub fn timed(&self) -> bool {
        self.timed
    }

    /// The reading of a subject that two caller items read: the union of
    /// their rows and marks. The terminal keys stay the first item's, so a
    /// later item over a package with another declaration is joined to the
    /// first item's declaration.
    fn merge(&mut self, other: &Self) {
        self.roots.extend(other.roots.iter().cloned());
        self.opted_out |= other.opted_out;
        self.timed |= other.timed;
        match (&mut self.protocol, &other.protocol) {
            (None, Some(protocol)) => self.protocol = Some(protocol.clone()),
            (Some(seen), Some(protocol)) => {
                if seen.node.is_none() {
                    seen.node.clone_from(&protocol.node);
                }
                seen.races |= protocol.races;
            }
            (_, None) => {}
        }
    }

    /// A protocol subject's resolved models (FSpec FR-425); `None` for
    /// every other subject.
    pub fn protocol_models(&self) -> Option<&[(String, MemoryModelName)]> {
        self.protocol
            .as_ref()
            .map(|protocol| protocol.models.as_slice())
    }

    /// The checked protocol clause that determines this subject's identity.
    pub fn protocol_node(&self) -> Option<&NodeKey> {
        self.protocol.as_ref()?.node.as_ref()
    }

    /// The checked terminal member of a protocol subject.
    #[implements("FR-205-AC-1")]
    pub fn protocol_terminal(&self) -> Option<&NodeKey> {
        self.protocol.as_ref()?.terminal.as_ref()
    }

    /// Whether a protocol subject gets the race-freedom item: a resolved
    /// model is weak and an access is non-atomic (FR-224, FSpec FR-438).
    pub fn races(&self) -> bool {
        self.protocol
            .as_ref()
            .is_some_and(|protocol| protocol.races)
    }

    /// The checked repeat nodes whose loop proofs derive obligations.
    pub fn protocol_loop_proofs(&self) -> &[filament_checked::model::protocol::ProtocolNodeId] {
        self.protocol
            .as_ref()
            .map_or(&[], |protocol| protocol.loop_proofs.as_slice())
    }

    /// Whether this repeat's termination must be established by its loop
    /// proof: a repeat with a maximum terminates by that maximum (FR-730).
    pub fn protocol_loop_termination_required(
        &self,
        repeat: filament_checked::model::protocol::ProtocolNodeId,
    ) -> bool {
        self.protocol
            .as_ref()
            .is_some_and(|protocol| protocol.unbounded_loop_proofs.contains(&repeat))
    }

    /// The checked-node occurrence used to key a loop-proof item.
    ///
    /// # Errors
    ///
    /// The caller's stop, unchanged.
    pub fn protocol_loop_anchor(
        &self,
        repeat: filament_checked::model::protocol::ProtocolNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<OccurrenceKey>, Stop> {
        match self.protocol.as_ref() {
            Some(protocol) => protocol.repeat_anchor(repeat, bounds, storage),
            None => Ok(None),
        }
    }

    /// FSpec FR-368 "Claim and anchor of a derived or refinement item": the
    /// claim of a derived item over the subject. A protocol subject's is its
    /// clause node's `declaration` occurrence at ordinal 0. Any other
    /// subject's is the `model_root` node of
    /// the one selection it reads and that node's one occurrence, of role
    /// `generated` and ordinal 0 (FSpec FR-322-AC-132). A subject that
    /// reads no row or several has no anchor (FSpec FR-361-AC-17).
    ///
    /// # Errors
    ///
    /// The caller's stop, unchanged; a subject with no anchor is
    /// `Ok(Err(NoAnchor))`.
    pub fn anchor(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<OccurrenceKey, NoAnchor>, Stop> {
        if let Some(protocol) = &self.protocol {
            return match protocol.node.clone() {
                Some(node) => Ok(Ok(OccurrenceKey::declaration(node, bounds, storage)?)),
                None => Ok(Err(NoAnchor::NoProtocolProfile)),
            };
        }
        let mut roots = self.roots.iter();
        Ok(match (roots.next(), roots.next()) {
            (Some(root), None) => Ok(OccurrenceKey::generated(root.clone(), bounds, storage)?),
            (None, _) => Err(NoAnchor::NoSelection),
            (Some(_), Some(_)) => Err(NoAnchor::SeveralSelections {
                rows: self.roots.len(),
            }),
        })
    }
}

/// Why a subject has no anchor for its derived items: a model subject
/// reads not exactly one `model_selections` row (FSpec FR-361-AC-17,
/// FR-368-AC-22), or a protocol subject's unit selects no protocol profile
/// (FR-368-AC-24).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NoAnchor {
    /// The subject reads no row: no universe of it covers a population of a
    /// selected domain package.
    NoSelection,
    /// The subject reads several rows.
    SeveralSelections {
        /// The number of rows it reads.
        rows: usize,
    },
    /// The protocol subject's unit selects no protocol profile, so its
    /// checked clause has no node (FSpec FR-368-AC-24, FR-322
    /// "Properties").
    NoProtocolProfile,
}

/// The subjects of `readings`, in the order each first occurs, each with
/// the merged reading of every caller item over it (FSpec FR-368
/// "Position of derived items in the request"). A protocol subject's
/// resolved models are part of it (FSpec FR-425), so readings of one
/// caller subject under other models, or one read as a model subject and
/// one as a protocol subject, are other subjects.
#[implements("FR-205-AC-1")]
pub(crate) fn by_subject<S: Eq>(
    readings: impl IntoIterator<Item = (S, SubjectReading)>,
) -> Vec<(S, SubjectReading)> {
    let mut subjects: Vec<(S, SubjectReading)> = Vec::new();
    for (subject, reading) in readings {
        match subjects.iter_mut().find(|(seen, known)| {
            *seen == subject
                && known.protocol_node() == reading.protocol_node()
                && known.protocol_terminal() == reading.protocol_terminal()
                && known.protocol_models() == reading.protocol_models()
        }) {
            Some((_, seen)) => seen.merge(&reading),
            None => subjects.push((subject, reading)),
        }
    }
    subjects
}

impl<S> ModelRefinementItem<'_, '_, S> {
    /// The reading of the refinement's concrete subject: the concrete
    /// model's selection alone, so the abstract model brings no item and
    /// opts nothing out (ADR-020 RS-9).
    pub fn reading(&self) -> SubjectReading {
        let concrete = &self.facts.concrete_model_selection().identity;
        SubjectReading::read(self.package, |identity| identity == concrete)
    }
}

/// One temporal item over a protocol subject, as the writer reads it: the
/// claim's occurrence, the protocol subject, its checked protocol clause,
/// the resolved model of each of its outermost `parallel`s, and whether it
/// has a non-atomic shared access (ADR-025 MA-2).
#[derive(Debug)]
pub struct ProtocolTemporalItem<'s, 'g, S> {
    /// The authored claim's occurrence.
    pub occurrence: &'g OccurrenceKey,
    /// The protocol subject (ADR-027 PS-1).
    pub subject: &'s S,
    /// The subject's checked protocol clause.
    pub protocol: &'g CheckedProtocol,
    /// The protocol's FSL-only facts, at the protocol's index.
    pub facts: &'g ProtocolFacts,
    /// The resolved model of each outermost `parallel`, by scoped path, in
    /// ascending path order.
    pub models: &'g [(String, MemoryModelName)],
    /// Whether some access of a weak `parallel` loads or stores a shared
    /// location with no `ordering`.
    pub non_atomic_access: bool,
}

impl<S> Clone for ProtocolTemporalItem<'_, '_, S> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<S> Copy for ProtocolTemporalItem<'_, '_, S> {}

impl<'s, 'g, S> ProtocolTemporalItem<'s, 'g, S> {
    /// The item's obligation identity: its subject, borrowed, its resolved
    /// models, which are part of the protocol subject (FSpec FR-425), and
    /// its occurrence.
    #[implements("FR-205-AC-1")]
    pub fn obligation(&self) -> ItemObligation<&'s S> {
        ItemObligation {
            subject: self.subject,
            kind: ObligationKind::ProtocolAuthored {
                occurrence: self.occurrence.clone(),
                protocol: self.protocol.node().cloned(),
                terminal: self.facts.terminal_node(),
                models: self.models.to_vec(),
            },
            reductions: ObligationReductions::default(),
        }
    }

    /// The reading of the item's protocol subject (FSpec FR-429, FR-438):
    /// its clause's node, whether the clause declares `terminal any`, and,
    /// when a resolved model is weak and an access is non-atomic, the
    /// models the race-freedom item is over. A protocol subject is never
    /// read as timed, so it gets no `time-lock-freedom` item (FSpec
    /// FR-368-AC-25 for a unit that selects no protocol profile), and its
    /// model's `terminal` is not read.
    pub fn reading(&self) -> SubjectReading {
        let weak = self.models.iter().any(|(_, model)| model.is_weak());
        let loop_proofs: BTreeMap<_, _> = self
            .protocol
            .slots()
            .repeats()
            .iter()
            .filter(|repeat| repeat.loop_proof().is_some())
            .map(|repeat| (repeat.node(), repeat.maximum()))
            .collect();
        SubjectReading {
            roots: BTreeSet::new(),
            opted_out: matches!(self.protocol.terminal(), CheckedTerminalMember::Any),
            timed: false,
            terminals: TerminalKeys::default(),
            protocol: Some(ProtocolReading {
                node: self.protocol.node().cloned(),
                terminal: self.facts.terminal_node(),
                models: self.models.to_vec(),
                races: weak && self.non_atomic_access,
                loop_proofs: self
                    .protocol
                    .controls()
                    .controls()
                    .iter()
                    .filter(|control| loop_proofs.contains_key(&control.node()))
                    .map(|control| control.node())
                    .collect(),
                unbounded_loop_proofs: loop_proofs
                    .iter()
                    .filter(|(_, maximum)| maximum.is_none())
                    .map(|(node, _)| *node)
                    .collect(),
            }),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use filament_exact::{NodeKey, PathSegment};
    use ix_trace_rs::trace;

    use super::{by_subject, ProtocolReading, SubjectReading};

    fn key(name: &str) -> NodeKey {
        let (bounds, storage) = crate::request::tests_limits();
        NodeKey::construct(
            "fixture".to_owned(),
            vec![PathSegment::Text(name.to_owned())],
            0,
            &bounds,
            &storage,
        )
        .expect("fixture key")
    }

    #[trace("TC-650", "FR-205-AC-1")]
    #[test]
    fn subject_grouping_keeps_distinct_terminal_keys_when_clause_key_is_reused() {
        let clause = key("clause");
        let terminal_a = key("terminal-a");
        let terminal_b = key("terminal-b");
        let reading = |terminal| SubjectReading {
            roots: BTreeSet::new(),
            opted_out: false,
            timed: false,
            terminals: super::TerminalKeys::default(),
            protocol: Some(ProtocolReading {
                node: Some(clause.clone()),
                terminal: Some(terminal),
                models: Vec::new(),
                races: false,
                loop_proofs: Vec::new(),
                unbounded_loop_proofs: BTreeSet::new(),
            }),
        };

        let grouped = by_subject([
            ("subject", reading(terminal_a.clone())),
            ("subject", reading(terminal_b.clone())),
        ]);

        assert_eq!(grouped.len(), 2);
        assert_eq!(grouped[0].1.protocol_node(), Some(&clause));
        assert_eq!(grouped[1].1.protocol_node(), Some(&clause));
        assert_eq!(grouped[0].1.protocol_terminal(), Some(&terminal_a));
        assert_eq!(grouped[1].1.protocol_terminal(), Some(&terminal_b));
    }
}
