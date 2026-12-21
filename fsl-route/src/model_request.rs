// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-336-AC-4 (ADR-013 O-09): the request writer's temporal items over
//! model subjects, each joined to its obligation identity, and the items it
//! derives from them (FR-124, FR-232, FSpec FR-368).
//!
//! An item's obligation identity is its subject and its kind
//! ([`ItemObligation`]), and the subject names its universes, so two
//! requests for one clause over different universes are two obligations and
//! two request indices. A result carries the [`RequestIndex`] of the item it
//! answers (FSpec FR-360), so [`WrittenRequest::obligation`] joins a result
//! to its own obligation and to no other.
//!
//! **Derived items** (FSpec FR-368 "Position of derived items in the
//! request"). A [`ModelRequest`] holds the caller's items, authored and
//! `refinement`, in the caller's order. [`ModelRequest::derived`] is the one
//! way to finish it: it appends the derived items after them, grouped by
//! subject in the order each subject first occurs among the caller's items
//! and, within one subject, `deadlock-freedom`, `time-lock-freedom`, then
//! `race-freedom`, so adding or removing a derived item never moves a
//! caller's item. Each derived item's claim is its subject's anchor: a
//! protocol subject's clause node, any other model subject's `model_root`.
//! A model subject that reads no `model_selections` row or several has none,
//! nor does a protocol subject of a unit that selects no protocol profile
//! (FSpec FR-368-AC-24), and its derived items are settled `unsupported`
//! with no request item ([`UnanchoredItem`]). Such a protocol subject gets
//! no `time-lock-freedom` item (FR-368-AC-25).

use std::collections::BTreeSet;

use filament_checked::model::capability::Capability;
use filament_exact::{Bounds, Stop, StorageBudget};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::memory::MemoryModelName;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::family::Requirements;
use ix_trace_rs::implements;

use crate::deadlock::{
    by_subject, ItemObligation, ModelRefinementItem, ModelStateGraphItem, ModelTemporalItem,
    NoAnchor, ObligationKind, ProtocolTemporalItem, SubjectReading,
};
use crate::declaration::DeclaredItem;
use crate::reductions::{ObligationReductions, Reductions};
use crate::request::{AbstractSubject, DerivedLimits, ItemKind, RequestItem, RequestWriter};
use crate::{NegotiationOutcome, Registry};

/// The caller's items of one request over model subjects `S`, in index
/// order, each with its obligation identity and its subject's reading.
///
/// The request borrows each subject for `'s`: one subject is the subject of
/// its caller items, of their derived items and of their obligations, and
/// none of them owns a copy of it.
#[derive(Debug)]
pub struct ModelRequest<'s, S> {
    writer: RequestWriter,
    /// `obligations[i]` is the obligation of the item at index `i`.
    obligations: Vec<ItemObligation<&'s S>>,
    /// Each caller item's subject and reading, in caller order.
    readings: Vec<(&'s S, SubjectReading)>,
}

impl<S> Default for ModelRequest<'_, S> {
    fn default() -> Self {
        Self {
            writer: RequestWriter::new(),
            obligations: Vec::new(),
            readings: Vec::new(),
        }
    }
}

impl<'s, S: Eq> ModelRequest<'s, S> {
    /// An empty request.
    pub fn new() -> Self {
        Self::default()
    }

    /// An empty request selecting `reductions` (FR-159): one selection for
    /// every item, so two items of one request never differ by it.
    pub fn reduced(reductions: Reductions) -> Self {
        Self {
            writer: RequestWriter::reduced(reductions),
            ..Self::default()
        }
    }

    /// Write the `formula` item for `item` with its `requirements`, and no
    /// proof bounds, over a subject that reads the `model_selections` rows
    /// whose identities are `selections`. The requirement record is the
    /// checked clause's alone (FR-336-AC-1), so the subject's universes
    /// reach only the item's obligation identity. An item whose obligation
    /// is already written is not written twice: the existing item's index
    /// is returned, so one obligation has one index. The item carries the
    /// request's reductions, and its obligation identity holds the symmetry
    /// declarations and the partial-order selection beside the subject,
    /// never the constraint (FR-159 "Identity", FR-158).
    pub fn authored(
        &mut self,
        item: &ModelTemporalItem<'s, '_, S>,
        requirements: &Requirements,
        selections: &BTreeSet<&str>,
    ) -> RequestIndex {
        let obligation = item.obligation().reduced(self.writer.reductions());
        if let Some(index) = self.index_of(&obligation) {
            return index;
        }
        let index = self.writer.model_item(
            item.occurrence.clone(),
            requirements,
            ItemKind::Formula,
            None,
        );
        self.obligations.push(obligation);
        let reading = SubjectReading::read(item.package, |identity| selections.contains(identity));
        self.readings.push((item.subject, reading));
        index
    }

    /// Write the `refinement` item for `item` with its record's
    /// `requirements` (FR-144), as [`Self::authored`] writes a clause's: the
    /// item is keyed by the refinement's occurrence, carries
    /// `abstract_subject` (FSpec FR-368-AC-19), and its obligation is the
    /// concrete subject, the occurrence and the abstract subject's initial
    /// snapshots. `None` for a refinement with no record.
    pub fn refinement(
        &mut self,
        item: &ModelRefinementItem<'s, '_, S>,
        requirements: &Requirements,
        abstract_subject: AbstractSubject,
    ) -> Option<RequestIndex> {
        let occurrence = item.occurrence()?.clone();
        let obligation = item.obligation()?.reduced(self.writer.reductions());
        if let Some(index) = self.index_of(&obligation) {
            return Some(index);
        }
        let index = self.writer.model_item(
            occurrence,
            requirements,
            ItemKind::Refinement,
            Some(abstract_subject),
        );
        self.obligations.push(obligation);
        self.readings.push((item.subject, item.reading()));
        Some(index)
    }

    /// Write the `formula` item for the temporal `item` over a protocol
    /// subject with its `requirements`, as [`Self::authored`] writes one
    /// over a model subject. The subject's derived items are read from its
    /// protocol clause and memory (FSpec FR-429, FR-438), not from its
    /// model's selections, so a protocol subject and a model subject over
    /// one model are two subjects.
    pub fn protocol(
        &mut self,
        item: &ProtocolTemporalItem<'s, '_, S>,
        requirements: &Requirements,
    ) -> RequestIndex {
        let obligation = item.obligation().reduced(self.writer.reductions());
        if let Some(index) = self.index_of(&obligation) {
            return index;
        }
        let index = self.writer.model_item(
            item.occurrence.clone(),
            requirements,
            ItemKind::Formula,
            None,
        );
        self.obligations.push(obligation);
        self.readings.push((item.subject, item.reading()));
        index
    }

    /// Join the subject of the state-graph item `item` (FR-165), over a
    /// subject reading the `model_selections` rows `selections`, to the
    /// derivation: state-graph claims share their model subject's derived
    /// items with temporal claims. The state-graph item's own request item
    /// is written from its record, so nothing is written here.
    pub fn state_graph(
        &mut self,
        item: &ModelStateGraphItem<'s, '_, S>,
        selections: &BTreeSet<&str>,
    ) {
        let reading = SubjectReading::read(item.package, |identity| selections.contains(identity));
        self.readings.push((item.subject, reading));
    }

    /// The obligation of the item at `index`: the join of a result that
    /// carries `index` to the obligation it answers. `None` for an index
    /// this request did not write.
    pub fn obligation(&self, index: RequestIndex) -> Option<&ItemObligation<&'s S>> {
        self.obligations.get(index.get())
    }

    /// The index of the item with `obligation`, when this request wrote it.
    pub fn index_of(&self, obligation: &ItemObligation<&'s S>) -> Option<RequestIndex> {
        index_of(&self.obligations, obligation)
    }

    /// The caller's items written so far, in index order.
    pub fn items(&self) -> &[RequestItem] {
        self.writer.items()
    }

    /// The finished request: the caller's items, then the derived items of
    /// their subjects (FR-124, FR-232, FR-224, FSpec FR-368 "Position of
    /// derived items in the request"). Each subject that a model it reads,
    /// or for a protocol subject its clause, does not opt out by `terminal
    /// any` gets a `deadlock-freedom` item, each timed subject a
    /// `time-lock-freedom` item, and each protocol subject with a weak
    /// resolved model and a non-atomic shared access a `race-freedom` item
    /// (FSpec FR-438). A protocol subject's resolved models are part of it
    /// (FSpec FR-425), so each distinct set of resolved models a caller
    /// subject's items are over is its own protocol subject with its own
    /// derived items (FSpec FR-429). A derived item's
    /// candidates are the `temporal-satisfaction` backends under `registry`
    /// for the backend `named`, restricted to EN-6's zone search, the
    /// backends deciding timed subjects, for a timed subject (FR-243) and to those advertising the request's
    /// reductions (FR-159); it carries `limits`, the caller's settings, and
    /// no `max_depth`. A subject with no stated anchor gets no request item
    /// and an [`UnanchoredItem`] per derived item instead.
    ///
    /// # Errors
    ///
    /// The caller's stop, unchanged, while an anchor or a declared item is
    /// built under `bounds` and `storage`.
    pub fn derived(
        self,
        registry: &Registry,
        named: Option<&BackendId>,
        limits: &DerivedLimits,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<WrittenRequest<'s, S>, Stop> {
        self.derived_with(registry, named, limits, None, (bounds, storage))
    }

    /// [`Self::derived`], then the premise items the guarantee and
    /// composition declarations of `graph` derive (FSL FR-529, FSpec FR-490
    /// "Derived items"), written after the derived items so no earlier item
    /// moves. They are negotiated as every other item; see
    /// [`WrittenRequest::declared`].
    pub fn derived_with_declarations(
        self,
        registry: &Registry,
        named: Option<&BackendId>,
        limits: &DerivedLimits,
        graph: &SourceCheckedGraph,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<WrittenRequest<'s, S>, Stop> {
        self.derived_with(registry, named, limits, Some(graph), (bounds, storage))
    }

    fn derived_with(
        self,
        registry: &Registry,
        named: Option<&BackendId>,
        limits: &DerivedLimits,
        graph: Option<&SourceCheckedGraph>,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> Result<WrittenRequest<'s, S>, Stop> {
        let Self {
            mut writer,
            mut obligations,
            readings,
        } = self;
        let selected: BTreeSet<_> = writer.reductions().selected().into_iter().collect();
        let mut unanchored = Vec::new();
        for (subject, reading) in by_subject(readings) {
            for derived in derived_kinds(&reading) {
                let kind = derived.item_kind();
                let property_form = derived.property_form();
                let anchored = match derived.repeat_node() {
                    Some(repeat) => reading
                        .protocol_loop_anchor(repeat, bounds, storage)?
                        .ok_or(crate::deadlock::NoAnchor::NoProtocolProfile),
                    None => reading.anchor(bounds, storage)?,
                };
                let claim = match anchored {
                    Ok(claim) => claim,
                    Err(cause) => {
                        unanchored.push(UnanchoredItem {
                            subject,
                            kind,
                            cause,
                        });
                        continue;
                    }
                };
                let candidates = registry.restrict_to_reductions(
                    registry.restrict_to_timed(
                        registry.candidates_for_temporal_dynamics(
                            Capability::TemporalSatisfaction,
                            named,
                            &BTreeSet::new(),
                            &BTreeSet::new(),
                            false,
                        ),
                        reading.timed(),
                    ),
                    &selected,
                );
                let terminals =
                    matches!(derived, Derived::Deadlock).then(|| reading.terminals().clone());
                writer.derived_item(
                    claim,
                    kind,
                    property_form,
                    candidates,
                    limits.clone(),
                    terminals,
                );
                obligations.push(
                    ItemObligation {
                        subject,
                        kind: derived.obligation_kind(),
                        reductions: ObligationReductions::default(),
                    }
                    .reduced(writer.reductions()),
                );
            }
        }
        let declared = match graph {
            Some(graph) => writer.declaration_items(graph, bounds, storage)?,
            None => Vec::new(),
        };
        Ok(WrittenRequest {
            items: writer.finish(),
            obligations,
            unanchored,
            declared,
        })
    }
}

/// The derived items of the subject `reading` reads, in FSpec FR-368's
/// order. A model subject gets the deadlock-freedom item unless it opts out
/// and, when timed, the time-lock-freedom item. A protocol subject, its
/// resolved models included (FSpec FR-425), gets the deadlock-freedom item
/// over those models unless its clause opts out (FSpec FR-429) and, when
/// they race, the race-freedom item (FSpec FR-438); it is never timed.
#[implements("FR-205-AC-1")]
fn derived_kinds(reading: &SubjectReading) -> Vec<Derived> {
    let deadlock = !reading.opted_out();
    let protocol = reading.protocol_node().cloned();
    let terminal = reading.protocol_terminal().cloned();
    let kinds = match reading.protocol_models() {
        Some(models) => [
            deadlock.then(|| Derived::ProtocolDeadlock {
                protocol: protocol.clone(),
                terminal: terminal.clone(),
                models: models.to_vec(),
            }),
            reading.races().then(|| Derived::Race {
                protocol: protocol.clone(),
                terminal: terminal.clone(),
                models: models.to_vec(),
            }),
        ],
        None => [
            deadlock.then_some(Derived::Deadlock),
            reading.timed().then_some(Derived::TimeLock),
        ],
    };
    let mut derived = kinds.into_iter().flatten().collect::<Vec<_>>();
    if let Some(models) = reading.protocol_models() {
        for repeat in reading.protocol_loop_proofs() {
            derived.push(Derived::LoopInvariant {
                repeat: *repeat,
                protocol: protocol.clone(),
                terminal: terminal.clone(),
                models: models.to_vec(),
            });
            if reading.protocol_loop_termination_required(*repeat) {
                derived.push(Derived::LoopTermination {
                    repeat: *repeat,
                    protocol: protocol.clone(),
                    terminal: terminal.clone(),
                    models: models.to_vec(),
                });
            }
        }
    }
    derived
}

/// A derived item the writer adds (FR-124, FR-232, FR-224), in FR-368's
/// order within one subject.
#[derive(Clone, Debug)]
enum Derived {
    Deadlock,
    /// A protocol subject's, over its resolved models.
    ProtocolDeadlock {
        protocol: Option<filament_exact::NodeKey>,
        terminal: Option<filament_exact::NodeKey>,
        models: Vec<(String, MemoryModelName)>,
    },
    TimeLock,
    /// Over the protocol subject's resolved models.
    Race {
        protocol: Option<filament_exact::NodeKey>,
        terminal: Option<filament_exact::NodeKey>,
        models: Vec<(String, MemoryModelName)>,
    },
    /// One protocol repeat's invariant obligation.
    LoopInvariant {
        repeat: filament_checked::model::protocol::ProtocolNodeId,
        protocol: Option<filament_exact::NodeKey>,
        terminal: Option<filament_exact::NodeKey>,
        models: Vec<(String, MemoryModelName)>,
    },
    /// One protocol repeat's termination obligation.
    LoopTermination {
        repeat: filament_checked::model::protocol::ProtocolNodeId,
        protocol: Option<filament_exact::NodeKey>,
        terminal: Option<filament_exact::NodeKey>,
        models: Vec<(String, MemoryModelName)>,
    },
}

impl Derived {
    const fn item_kind(&self) -> ItemKind {
        match self {
            Self::Deadlock | Self::ProtocolDeadlock { .. } => ItemKind::DeadlockFreedom,
            Self::TimeLock => ItemKind::TimeLockFreedom,
            Self::Race { .. } => ItemKind::RaceFreedom,
            Self::LoopInvariant { .. } => ItemKind::LoopInvariant,
            Self::LoopTermination { .. } => ItemKind::LoopTermination,
        }
    }

    /// The obligation identity's fixed kind (ADR-013 O-09), a protocol
    /// subject's deadlock-freedom and race-freedom items' with its resolved
    /// models.
    fn obligation_kind(self) -> ObligationKind {
        match self {
            Self::Deadlock => ObligationKind::DeadlockFreedom,
            Self::ProtocolDeadlock {
                protocol,
                terminal,
                models,
            } => ObligationKind::ProtocolDeadlockFreedom {
                protocol,
                terminal,
                models,
            },
            Self::TimeLock => ObligationKind::TimeLockFreedom,
            Self::Race {
                protocol,
                terminal,
                models,
            } => ObligationKind::RaceFreedom {
                protocol,
                terminal,
                models,
            },
            Self::LoopInvariant {
                repeat,
                protocol,
                terminal,
                models,
            } => ObligationKind::ProtocolLoopInvariant {
                repeat,
                protocol,
                terminal,
                models,
            },
            Self::LoopTermination {
                repeat,
                protocol,
                terminal,
                models,
            } => ObligationKind::ProtocolLoopTermination {
                repeat,
                protocol,
                terminal,
                models,
            },
        }
    }

    /// The property form the item is routed and settled as: the
    /// deadlock-freedom and race-freedom items' `ReachableInvariant`
    /// (FR-124, FR-224); the time-lock-freedom item is settled by FR-235
    /// and has none.
    const fn property_form(&self) -> Option<PropertyForm> {
        match self {
            Self::Deadlock
            | Self::ProtocolDeadlock { .. }
            | Self::Race { .. }
            | Self::LoopInvariant { .. }
            | Self::LoopTermination { .. } => Some(PropertyForm::ReachableInvariant),
            Self::TimeLock => None,
        }
    }

    fn repeat_node(&self) -> Option<filament_checked::model::protocol::ProtocolNodeId> {
        match self {
            Self::LoopInvariant { repeat, .. } | Self::LoopTermination { repeat, .. } => {
                Some(*repeat)
            }
            Self::Deadlock | Self::ProtocolDeadlock { .. } | Self::TimeLock | Self::Race { .. } => {
                None
            }
        }
    }
}

fn index_of<S: Eq>(
    obligations: &[ItemObligation<S>],
    obligation: &ItemObligation<S>,
) -> Option<RequestIndex> {
    obligations
        .iter()
        .position(|written| written == obligation)
        .map(RequestIndex::new)
}

/// A finished request over model subjects `S`: the caller's items, then
/// the derived items, in index order, each with its obligation identity
/// over a subject borrowed for `'s`.
#[derive(Debug)]
pub struct WrittenRequest<'s, S> {
    items: Vec<RequestItem>,
    obligations: Vec<ItemObligation<&'s S>>,
    unanchored: Vec<UnanchoredItem<&'s S>>,
    declared: Vec<DeclaredItem>,
}

impl<'s, S: Eq> WrittenRequest<'s, S> {
    /// The declaration premise items written after the derived items, each
    /// with the declaration and slot it answers; their obligation is the
    /// declaration slot's, not a model subject's, so
    /// [`Self::obligation`] has none for their indices.
    pub fn declared(&self) -> &[DeclaredItem] {
        &self.declared
    }

    /// Every item, in index order.
    pub fn items(&self) -> &[RequestItem] {
        &self.items
    }

    /// The obligation of the item at `index`; `None` for an index this
    /// request did not write.
    pub fn obligation(&self, index: RequestIndex) -> Option<&ItemObligation<&'s S>> {
        self.obligations.get(index.get())
    }

    /// The index of the item with `obligation`, when this request wrote it.
    pub fn index_of(&self, obligation: &ItemObligation<&'s S>) -> Option<RequestIndex> {
        index_of(&self.obligations, obligation)
    }

    /// The derived items the writer settled `unsupported` with no request
    /// item, in derivation order.
    pub fn unanchored(&self) -> &[UnanchoredItem<&'s S>] {
        &self.unanchored
    }
}

/// A derived item over a subject with no anchor (FSpec FR-361-AC-17,
/// FR-368-AC-22): a model subject that reads no `model_selections` row or
/// several, or (FR-368-AC-24) a protocol subject of a unit that selects no
/// protocol profile, whose clause has no node (FR-322 "Properties"), so the
/// producer settles the item `unsupported` with
/// `unsupported_projection`/`unsupported-requested-capability` and writes
/// no request item for it. It is settled here, before any request is
/// negotiated or run, so before any `requires-bound`, `no-initial-state`
/// or `no-instance` outcome.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnanchoredItem<S> {
    /// The subject.
    pub subject: S,
    /// The derived item's kind.
    pub kind: ItemKind,
    /// Why the subject has no anchor.
    pub cause: NoAnchor,
}

impl<S> UnanchoredItem<S> {
    /// The settlement's diagnostic code.
    pub const fn catalog_code(&self) -> CatalogCode {
        NegotiationOutcome::UnsupportedRequestedCapability.code()
    }

    /// The diagnostic's `detail`: the item kind and that the subject reads
    /// no model selection or several.
    pub fn detail(&self) -> String {
        let kind = self.kind.to_wire();
        match self.cause {
            NoAnchor::NoSelection => {
                format!("the {kind} item's subject reads no model selection, so it has no anchor")
            }
            NoAnchor::SeveralSelections { rows } => format!(
                "the {kind} item's subject reads {rows} model selections, so it has no anchor"
            ),
            NoAnchor::NoProtocolProfile => format!(
                "the {kind} item's protocol subject has no anchor: the unit selects no protocol profile"
            ),
        }
    }
}
