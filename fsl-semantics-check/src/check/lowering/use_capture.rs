// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original consuming edges, independent of structural node sharing.

use filament_contract_model::CheckedUseLocationSlot as Slot;
use filament_exact::{NodeKey, Origin};
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::implements;

use super::super::family::DeclarationOccurrences;
use super::super::node_key::{LeafTerm, MemberTerm, NodeRef};

/// A non-owning position in the producer's retained capture arena.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceUseLocus {
    /// A consuming declaration in retained input order.
    Root(usize),
    /// An original consuming edge's storage position.
    Edge(usize),
    /// An original occurrence record's storage position.
    Record(usize),
    /// An original entry in the complete emitted source map.
    SourceMap(usize),
    /// A canonical admitted output row copied or rewritten by the emitter.
    OutputRow(usize),
    /// A root model alias at its original declaration position.
    ModelAlias(usize),
    /// A composite model alias at its source declaration position.
    CompositeAlias(usize),
    /// An authenticated source declaration fact in its source-graph order.
    SourceDeclaration(usize),
    /// A node at its original complete canonical graph position.
    CanonicalNode(usize),
}

/// The invocation's existing finite resource owner for source-use reads.
pub trait SourceUseBudget {
    /// The owner's original typed denial.
    type Error;

    /// Admit `amount` discrete visits before the inspection they cover.
    fn visit(&mut self, amount: u128, locus: SourceUseLocus) -> Result<(), Self::Error>;
}

impl<B: SourceUseBudget + ?Sized> SourceUseBudget for &mut B {
    type Error = B::Error;
    #[implements("FSpec-FR-322-AC-666")]
    fn visit(&mut self, amount: u128, locus: SourceUseLocus) -> Result<(), Self::Error> {
        (**self).visit(amount, locus)
    }
}

/// Stable conditions for reading original source-use captures.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SourceUseRefusalCode {
    /// The original caller resource owner denied a charge.
    Budget,
    /// An exact requested root is absent.
    MissingRoot,
    /// Retained source facts do not resolve.
    Inconsistent,
    /// A physical allocation failed after logical admission.
    Allocation,
    /// A requested size exceeds the platform representation.
    SizeOverflow,
}

impl SourceUseRefusalCode {
    /// Stable non-wire spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Budget => "source-use-budget",
            Self::MissingRoot => "source-use-missing-root",
            Self::Inconsistent => "source-use-inconsistent",
            Self::Allocation => "source-use-allocation",
            Self::SizeOverflow => "source-use-size-overflow",
        }
    }

    /// Every condition in catalog order.
    pub fn all() -> &'static [Self] {
        &[
            Self::Budget,
            Self::MissingRoot,
            Self::Inconsistent,
            Self::Allocation,
            Self::SizeOverflow,
        ]
    }

    /// Decode an exact stable condition spelling.
    #[ix_trace_rs::string_edge]
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|item| item.as_str() == code)
    }
}

/// A source-use read refusal, retaining the resource owner's denial unchanged.
#[derive(Debug, thiserror::Error)]
pub enum SourceUseRefusal<E> {
    /// The caller's shared allowance denied the first unpaid operation.
    #[error("the source-use caller budget denied a charge")]
    Budget(E),
    /// No original consuming root has these exact coordinates.
    #[error("the exact source-use root is absent")]
    MissingRoot,
    /// A retained capture cannot resolve its original occurrence.
    #[error("original source-use facts are inconsistent at {0:?}")]
    Inconsistent(SourceUseLocus),
    /// The original selected occurrence survives, but has no captured location.
    #[error("the selected expression occurrence {ordinal} has no source location at {locus:?}")]
    UnlocatedOccurrence {
        /// Original application identity.
        node: NodeKey,
        /// Original checked expression ordinal.
        ordinal: u64,
        /// Original source-use record position.
        locus: SourceUseLocus,
    },
    /// A physical allocation failed after logical resource admission.
    #[error("source-use allocation of {requested} bytes failed at {locus:?}")]
    Allocation {
        /// Requested storage in bytes.
        requested: u128,
        /// The original source arena position.
        locus: SourceUseLocus,
    },
    /// An opaque standard container could not reserve the requested entries.
    #[error("source-use allocation of {additional} entries failed at {locus:?}")]
    EntryAllocation {
        /// Exact additional-entry request passed to the container.
        additional: u128,
        /// The standard container's original typed reservation failure.
        source: std::collections::TryReserveError,
        /// The original source arena position.
        locus: SourceUseLocus,
    },
    /// A requested container size cannot be represented on this platform.
    #[error("source-use size cannot be represented at {0:?}")]
    SizeOverflow(SourceUseLocus),
}

impl<E> SourceUseRefusal<E> {
    /// Stable condition; the original resource denial remains in `Budget`.
    pub fn code(&self) -> SourceUseRefusalCode {
        match self {
            Self::Budget(_) => SourceUseRefusalCode::Budget,
            Self::MissingRoot => SourceUseRefusalCode::MissingRoot,
            Self::Inconsistent(_) | Self::UnlocatedOccurrence { .. } => {
                SourceUseRefusalCode::Inconsistent
            }
            Self::Allocation { .. } => SourceUseRefusalCode::Allocation,
            Self::EntryAllocation { .. } => SourceUseRefusalCode::Allocation,
            Self::SizeOverflow(_) => SourceUseRefusalCode::SizeOverflow,
        }
    }
}

/// One exact consuming root retained by original lowering.
#[derive(Clone, Copy)]
pub struct SourceUseRoot<'g> {
    /// The original structural declaration identity.
    pub declaration: &'g NodeKey,
    /// The actual assigned claim occurrence.
    pub occurrence: &'g Origin,
    /// The shared provider-owned consuming slot.
    pub slot: Slot,
    captures: &'g Captures,
    occurrences: &'g DeclarationOccurrences<Location>,
    edge: Option<usize>,
    interval_edge: Option<usize>,
    owner: usize,
}

impl<'g> SourceUseRoot<'g> {
    /// The original retained owner's resource locus, never a semantic identity.
    pub fn locus(&self) -> SourceUseLocus {
        SourceUseLocus::Root(self.owner)
    }

    /// Open this already selected exact root without repeating root discovery.
    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    pub fn locations<B: SourceUseBudget>(
        &self,
        budget: &mut B,
    ) -> Result<SourceUseLocations<'g>, SourceUseRefusal<B::Error>> {
        let mut pending = Vec::new();
        if let Some(edge) = self.edge {
            push(&mut pending, edge, SourceUseLocus::Edge(edge), budget)?;
        }
        Ok(SourceUseLocations {
            captures: self.captures,
            occurrences: self.occurrences,
            pending,
            interval: self.interval_edge,
            visit: 0,
            fused: false,
        })
    }
}

/// One original selected application occurrence in consuming wire visit order.
#[derive(Clone, Copy, Debug)]
pub struct SourceUseLocation<'g> {
    /// The original selected application's structural identity.
    pub application: &'g NodeKey,
    /// The actual expression occurrence assigned during lowering.
    pub occurrence: &'g Origin,
    /// The independently retained semantic source location.
    pub location: &'g Location,
    /// The zero-based row visit within this exact root.
    pub visit: u64,
    /// The original selected record's non-owning resource position.
    pub locus: SourceUseLocus,
}

#[derive(Clone)]
pub(super) struct Record {
    pub(super) node: NodeRef,
    pub(super) origin: Option<Origin>,
}

#[derive(Clone, Copy)]
pub(super) enum FormulaPart {
    Holds,
    Predicate,
    Value,
    Filter,
    Threshold,
}

impl FormulaPart {
    fn slot(self, formula_ordinal: u64) -> Slot {
        match self {
            Self::Holds => Slot::Holds { formula_ordinal },
            Self::Predicate => Slot::AggregatePredicate { formula_ordinal },
            Self::Value => Slot::AggregateValue { formula_ordinal },
            Self::Filter => Slot::AggregateFilter { formula_ordinal },
            Self::Threshold => Slot::AggregateThreshold { formula_ordinal },
        }
    }
}

#[derive(Clone)]
pub(super) struct Edge {
    pub(super) record: Option<usize>,
    pub(super) children: Vec<usize>,
    pub(super) parts: Vec<(FormulaPart, Option<usize>)>,
    /// Whether the provider's consuming walk enters these retained children.
    pub(super) follow_children: bool,
    /// The explicitly authored interval of this temporal operator, when one
    /// was written (FSpec FR-322 "Authored temporal interval members").
    pub(super) interval: Option<IntervalCapture>,
}

/// The written interval site of one temporal operator.
#[derive(Clone)]
pub(super) struct IntervalCapture {
    pub(super) location: Location,
}

#[derive(Clone)]
pub(super) struct Owner {
    pub(super) claim: usize,
    pub(super) direct: Vec<(Slot, Option<usize>)>,
    pub(super) formula: Option<usize>,
}

#[derive(Clone, Default)]
pub(crate) struct Captures {
    pub(super) records: Vec<Record>,
    pub(super) edges: Vec<Edge>,
    pub(super) owners: Vec<Owner>,
    pub(super) function_bodies: std::collections::BTreeMap<usize, usize>,
    /// Each interval-bearing operator's location to its interval site and
    /// source arena ordinal.
    pub(crate) operator_intervals: std::collections::BTreeMap<Location, (Location, u64)>,
}

/// A semantic leaf together with the original edges that produced it.
pub(super) struct CapturedLeaf {
    pub(super) term: LeafTerm,
    pub(super) edge: Option<usize>,
}

impl CapturedLeaf {
    pub(super) fn atomic(term: LeafTerm) -> Self {
        Self { term, edge: None }
    }

    pub(super) fn member(self) -> CapturedMember {
        CapturedMember {
            term: MemberTerm::Leaf(self.term),
            edge: self.edge,
        }
    }

    pub(super) fn bound(self, name: impl Into<String>) -> CapturedMember {
        CapturedMember {
            term: MemberTerm::bound(name, self.term),
            edge: self.edge,
        }
    }

    pub(super) fn mapped(self, make: impl FnOnce(LeafTerm) -> MemberTerm) -> CapturedMember {
        CapturedMember {
            term: make(self.term),
            edge: self.edge,
        }
    }
}

pub(super) struct CapturedMember {
    pub(super) term: MemberTerm,
    pub(super) edge: Option<usize>,
}

impl Captures {
    #[implements("FR-531-AC-85")]
    pub(crate) fn body_locations<'g, B: SourceUseBudget>(
        &'g self,
        occurrences: &'g DeclarationOccurrences<Location>,
        function: usize,
        budget: &mut B,
    ) -> Result<SourceUseLocations<'g>, SourceUseRefusal<B::Error>> {
        visit(budget, 1, SourceUseLocus::Root(function))?;
        let mut pending = Vec::new();
        if let Some(&edge) = self.function_bodies.get(&function) {
            push(&mut pending, edge, SourceUseLocus::Edge(edge), budget)?;
        }
        Ok(SourceUseLocations {
            captures: self,
            occurrences,
            pending,
            interval: None,
            visit: 0,
            fused: false,
        })
    }

    pub(in crate::check) fn record<E>(
        &self,
        at: usize,
    ) -> Result<(&NodeKey, &Origin), SourceUseRefusal<E>> {
        let locus = SourceUseLocus::Record(at);
        let record = self
            .records
            .get(at)
            .ok_or(SourceUseRefusal::Inconsistent(locus))?;
        let node = record
            .node
            .admitted()
            .ok_or(SourceUseRefusal::Inconsistent(locus))?;
        let origin = record
            .origin
            .as_ref()
            .ok_or(SourceUseRefusal::Inconsistent(locus))?;
        Ok((node, origin))
    }

    pub(crate) fn roots<'g>(
        &'g self,
        occurrences: &'g DeclarationOccurrences<Location>,
    ) -> SourceUseRoots<'g> {
        SourceUseRoots {
            captures: self,
            occurrences,
            owner: 0,
            direct: 0,
            formula_started: false,
            pending: Vec::new(),
            ordinal: 0,
            part: None,
            fused: false,
        }
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    pub(crate) fn locations<'g, B: SourceUseBudget>(
        &'g self,
        occurrences: &'g DeclarationOccurrences<Location>,
        declaration: &NodeKey,
        occurrence: &Origin,
        slot: Slot,
        budget: &mut B,
    ) -> Result<SourceUseLocations<'g>, SourceUseRefusal<B::Error>> {
        let mut roots = self.roots(occurrences);
        while let Some((root, _)) = roots.next_selected(budget)? {
            if root.declaration == declaration && root.occurrence == occurrence && root.slot == slot
            {
                return root.locations(budget);
            }
        }
        Err(SourceUseRefusal::MissingRoot)
    }
}

fn visit<B: SourceUseBudget>(
    budget: &mut B,
    amount: u128,
    locus: SourceUseLocus,
) -> Result<(), SourceUseRefusal<B::Error>> {
    budget
        .visit(amount, locus)
        .map_err(SourceUseRefusal::Budget)
}

fn push<T, B: SourceUseBudget>(
    values: &mut Vec<T>,
    value: T,
    locus: SourceUseLocus,
    budget: &mut B,
) -> Result<(), SourceUseRefusal<B::Error>> {
    visit(budget, 1, locus)?;
    if values.len() == values.capacity() {
        let required = values
            .len()
            .checked_add(1)
            .ok_or(SourceUseRefusal::SizeOverflow(locus))?;
        let capacity = values
            .capacity()
            .checked_mul(2)
            .unwrap_or(required)
            .max(required)
            .max(4);
        let requested = capacity
            .checked_mul(std::mem::size_of::<T>())
            .ok_or(SourceUseRefusal::SizeOverflow(locus))?;
        values
            .try_reserve_exact(capacity - values.len())
            .map_err(|_| SourceUseRefusal::Allocation {
                requested: requested as u128,
                locus,
            })?;
    }
    values.push(value);
    Ok(())
}

/// A bounded cursor over original roots, including raw formula preorder repeats.
pub struct SourceUseRoots<'g> {
    captures: &'g Captures,
    occurrences: &'g DeclarationOccurrences<Location>,
    owner: usize,
    direct: usize,
    formula_started: bool,
    pending: Vec<usize>,
    ordinal: u64,
    part: Option<(usize, usize, u64)>,
    fused: bool,
}

type RootSelection<'g, E> = Result<Option<(SourceUseRoot<'g>, Option<usize>)>, SourceUseRefusal<E>>;

impl<'g> SourceUseRoots<'g> {
    /// Read the next exact root using the same invocation allowance.
    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    pub fn next_root<B: SourceUseBudget>(
        &mut self,
        budget: &mut B,
    ) -> Result<Option<SourceUseRoot<'g>>, SourceUseRefusal<B::Error>> {
        self.next_selected(budget)
            .map(|root| root.map(|(root, _)| root))
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    fn next_selected<B: SourceUseBudget>(&mut self, budget: &mut B) -> RootSelection<'g, B::Error> {
        if self.fused {
            return Ok(None);
        }
        let result = self.advance(budget);
        if !matches!(result, Ok(Some(_))) {
            self.fused = true;
        }
        result
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    fn advance<B: SourceUseBudget>(&mut self, budget: &mut B) -> RootSelection<'g, B::Error> {
        while let Some(owner) = self.captures.owners.get(self.owner) {
            let locus = SourceUseLocus::Root(self.owner);
            visit(budget, 1, locus)?;
            let (declaration, occurrence) = self.captures.record(owner.claim)?;
            if self
                .occurrences
                .resolve(declaration.clone(), occurrence)
                .is_none()
            {
                return Err(SourceUseRefusal::Inconsistent(SourceUseLocus::Record(
                    owner.claim,
                )));
            }
            let captures = self.captures;
            let occurrences = self.occurrences;
            let owner_index = self.owner;
            let root = |slot, edge| SourceUseRoot {
                declaration,
                occurrence,
                slot,
                captures,
                occurrences,
                edge,
                interval_edge: None,
                owner: owner_index,
            };
            if let Some((slot, edge)) = owner.direct.get(self.direct) {
                self.direct += 1;
                return Ok(Some((root(*slot, *edge), *edge)));
            }
            if !self.formula_started {
                self.formula_started = true;
                if let Some(edge) = owner.formula {
                    push(&mut self.pending, edge, SourceUseLocus::Edge(edge), budget)?;
                    return Ok(Some((root(Slot::Formula, Some(edge)), Some(edge))));
                }
            }
            if let Some((at, part, ordinal)) = self.part {
                let edge = self
                    .captures
                    .edges
                    .get(at)
                    .ok_or(SourceUseRefusal::Inconsistent(SourceUseLocus::Edge(at)))?;
                if let Some((kind, selected)) = edge.parts.get(part) {
                    self.part = Some((at, part + 1, ordinal));
                    return Ok(Some((root(kind.slot(ordinal), *selected), *selected)));
                }
                if part == edge.parts.len() && edge.interval.is_some() {
                    self.part = Some((at, part + 1, ordinal));
                    let mut interval = root(
                        Slot::TemporalInterval {
                            formula_ordinal: ordinal,
                        },
                        None,
                    );
                    interval.interval_edge = Some(at);
                    return Ok(Some((interval, None)));
                }
                self.part = None;
            }
            if let Some(at) = self.pending.pop() {
                visit(budget, 1, SourceUseLocus::Edge(at))?;
                let edge = self
                    .captures
                    .edges
                    .get(at)
                    .ok_or(SourceUseRefusal::Inconsistent(SourceUseLocus::Edge(at)))?;
                for child in edge.children.iter().rev() {
                    push(
                        &mut self.pending,
                        *child,
                        SourceUseLocus::Edge(*child),
                        budget,
                    )?;
                }
                let ordinal = self.ordinal;
                self.ordinal = self
                    .ordinal
                    .checked_add(1)
                    .ok_or(SourceUseRefusal::Inconsistent(locus))?;
                self.part = Some((at, 0, ordinal));
                continue;
            }
            self.owner += 1;
            self.direct = 0;
            self.formula_started = false;
            self.ordinal = 0;
        }
        Ok(None)
    }
}

/// A bounded cursor lending captured occurrences in one exact root's wire order.
pub struct SourceUseLocations<'g> {
    captures: &'g Captures,
    occurrences: &'g DeclarationOccurrences<Location>,
    pending: Vec<usize>,
    interval: Option<usize>,
    visit: u64,
    fused: bool,
}

impl<'g> SourceUseLocations<'g> {
    /// Read one selected application. A denial fuses this cursor.
    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    pub fn next_location<B: SourceUseBudget>(
        &mut self,
        budget: &mut B,
    ) -> Result<Option<SourceUseLocation<'g>>, SourceUseRefusal<B::Error>> {
        if self.fused {
            return Ok(None);
        }
        let result = self.advance(budget);
        if !matches!(result, Ok(Some(_))) {
            self.fused = true;
        }
        result
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67")]
    fn advance<B: SourceUseBudget>(
        &mut self,
        budget: &mut B,
    ) -> Result<Option<SourceUseLocation<'g>>, SourceUseRefusal<B::Error>> {
        if let Some(at) = self.interval.take() {
            let locus = SourceUseLocus::Edge(at);
            visit(budget, 1, locus)?;
            let edge = self
                .captures
                .edges
                .get(at)
                .ok_or(SourceUseRefusal::Inconsistent(locus))?;
            let (Some(record), Some(interval)) = (edge.record, edge.interval.as_ref()) else {
                return Err(SourceUseRefusal::Inconsistent(locus));
            };
            visit(budget, 1, SourceUseLocus::Record(record))?;
            let (application, occurrence) = self.captures.record(record)?;
            let visit = self.visit;
            self.visit = visit
                .checked_add(1)
                .ok_or(SourceUseRefusal::Inconsistent(locus))?;
            return Ok(Some(SourceUseLocation {
                application,
                occurrence,
                location: &interval.location,
                visit,
                locus: SourceUseLocus::Record(record),
            }));
        }
        while let Some(at) = self.pending.pop() {
            let locus = SourceUseLocus::Edge(at);
            visit(budget, 1, locus)?;
            let edge = self
                .captures
                .edges
                .get(at)
                .ok_or(SourceUseRefusal::Inconsistent(locus))?;
            if edge.follow_children {
                for child in edge.children.iter().rev() {
                    push(
                        &mut self.pending,
                        *child,
                        SourceUseLocus::Edge(*child),
                        budget,
                    )?;
                }
            }
            if let Some(record) = edge.record {
                visit(budget, 1, SourceUseLocus::Record(record))?;
                let (application, occurrence) = self.captures.record(record)?;
                let location = self
                    .occurrences
                    .resolve(application.clone(), occurrence)
                    .ok_or_else(|| SourceUseRefusal::UnlocatedOccurrence {
                        node: application.clone(),
                        ordinal: occurrence.ordinal(),
                        locus: SourceUseLocus::Record(record),
                    })?;
                let visit = self.visit;
                self.visit = visit
                    .checked_add(1)
                    .ok_or(SourceUseRefusal::Inconsistent(locus))?;
                return Ok(Some(SourceUseLocation {
                    application,
                    occurrence,
                    location,
                    visit,
                    locus: SourceUseLocus::Record(record),
                }));
            }
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::family::OccurrenceRole;
    use super::*;
    use filament_exact::PathSegment;
    use filament_semantic_value::location::ExpressionOwner;
    use ix_trace_rs::trace;

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    struct Denied {
        amount: u128,
        locus: SourceUseLocus,
    }

    struct Budget {
        visits: u128,
        limit: u128,
        denied: Option<Denied>,
    }

    impl Budget {
        fn finite(limit: u128) -> Self {
            Self {
                visits: 0,
                limit,
                denied: None,
            }
        }
    }

    impl SourceUseBudget for Budget {
        type Error = Denied;
        fn visit(&mut self, amount: u128, locus: SourceUseLocus) -> Result<(), Denied> {
            if let Some(denied) = self.denied {
                return Err(denied);
            }
            if amount > self.limit.saturating_sub(self.visits) {
                let denied = Denied { amount, locus };
                self.denied = Some(denied);
                return Err(denied);
            }
            self.visits += amount;
            Ok(())
        }
    }

    fn key(name: &str) -> NodeKey {
        crate::check::test_exact::node_key_of(
            "capture",
            vec![PathSegment::Text(name.to_owned())],
            0,
        )
        .expect("fixture key")
    }

    fn fixture() -> (Captures, DeclarationOccurrences<Location>) {
        let mut occurrences = DeclarationOccurrences::default();
        let claim = key("claim");
        let application = key("shared");
        let declaration = Location::root(ExpressionOwner::Expression);
        let claim_origin = occurrences
            .record(
                claim.clone(),
                OccurrenceRole::Claim,
                declaration,
                crate::check::test_exact::exact(),
            )
            .expect("within the fixture limits");
        let first = occurrences
            .record(
                application.clone(),
                OccurrenceRole::Expression,
                Location::at(ExpressionOwner::Expression, &[9]),
                crate::check::test_exact::exact(),
            )
            .expect("within the fixture limits");
        let second = occurrences
            .record(
                application.clone(),
                OccurrenceRole::Expression,
                Location::at(ExpressionOwner::Expression, &[1]),
                crate::check::test_exact::exact(),
            )
            .expect("within the fixture limits");
        let records = vec![
            Record {
                node: claim.into(),
                origin: Some(claim_origin),
            },
            Record {
                node: application.clone().into(),
                origin: Some(first),
            },
            Record {
                node: application.into(),
                origin: Some(second),
            },
        ];
        let edges = vec![
            Edge {
                follow_children: true,
                interval: None,
                record: Some(1),
                children: vec![],
                parts: vec![],
            },
            Edge {
                follow_children: true,
                interval: None,
                record: Some(2),
                children: vec![],
                parts: vec![],
            },
            Edge {
                follow_children: true,
                interval: None,
                record: None,
                children: vec![1],
                parts: vec![],
            },
            Edge {
                follow_children: true,
                interval: None,
                record: None,
                children: vec![1],
                parts: vec![],
            },
            Edge {
                follow_children: true,
                interval: None,
                record: None,
                children: vec![2, 0, 3],
                parts: vec![],
            },
        ];
        let owners = vec![Owner {
            claim: 0,
            direct: vec![(Slot::StateCondition, Some(4))],
            formula: None,
        }];
        (
            Captures {
                records,
                edges,
                owners,
                function_bodies: Default::default(),
                operator_intervals: Default::default(),
            },
            occurrences,
        )
    }

    #[test]
    #[trace("FR-531-AC-65", "FR-531-AC-66")]
    fn source_use_keeps_descending_selected_occurrences_and_two_parents() {
        let (captures, occurrences) = fixture();
        let mut budget = Budget::finite(1_000);
        let root = captures
            .roots(&occurrences)
            .next_root(&mut budget)
            .expect("bounded root")
            .expect("state root");
        let mut walk = root.locations(&mut budget).expect("selected root");
        let mut visits = Vec::new();
        while let Some(row) = walk
            .next_location(&mut budget)
            .expect("bounded captured row")
        {
            visits.push((row.visit, row.occurrence.ordinal(), row.location.path()));
            assert!(std::ptr::eq(
                row.location,
                occurrences
                    .resolve(row.application.clone(), row.occurrence)
                    .expect("actual recorded location")
            ));
        }
        assert_eq!(visits, [(0, 1, vec![1]), (1, 0, vec![9]), (2, 1, vec![1])]);
    }

    #[test]
    #[trace("FR-531-AC-85")]
    fn a_missing_second_location_retains_its_nonzero_occurrence_for_both_owners() {
        let (mut captures, mut occurrences) = fixture();
        captures.edges[4].children = vec![0, 2, 0];
        captures.function_bodies.insert(0, 4);
        let application = key("shared");
        occurrences.retract_last(&application, OccurrenceRole::Expression);
        let mut budget = Budget::finite(1_000);
        let mut body = captures
            .body_locations(&occurrences, 0, &mut budget)
            .unwrap();
        let root = captures
            .roots(&occurrences)
            .next_root(&mut budget)
            .unwrap()
            .unwrap();
        let mut consuming = root.locations(&mut budget).unwrap();
        for walk in [&mut body, &mut consuming] {
            let first = walk.next_location(&mut budget).unwrap().unwrap();
            assert_eq!(first.occurrence.ordinal(), 0);
            assert!(matches!(
                walk.next_location(&mut budget),
                Err(SourceUseRefusal::UnlocatedOccurrence {
                    node,
                    ordinal: 1,
                    locus: SourceUseLocus::Record(2),
                }) if node == application
            ));
            assert!(walk.next_location(&mut budget).unwrap().is_none());
        }
    }

    #[test]
    #[trace("FR-531-AC-65", "FR-531-AC-67")]
    fn source_use_opaque_edges_retain_children_without_visiting_them() {
        let (mut captures, occurrences) = fixture();
        captures.edges[2].follow_children = false;
        let retained_children = captures.edges[2].children.clone();
        let mut budget = Budget::finite(1_000);
        let root = captures
            .roots(&occurrences)
            .next_root(&mut budget)
            .expect("bounded root")
            .expect("state root");
        let mut cursor = root.locations(&mut budget).expect("original root");
        let mut visits = Vec::new();
        while let Some(row) = cursor.next_location(&mut budget).expect("bounded cursor") {
            visits.push((row.visit, row.occurrence.ordinal(), row.location.path()));
        }
        assert_eq!(visits, [(0, 0, vec![9]), (1, 1, vec![1])]);
        assert_eq!(captures.edges[2].children, retained_children);
        assert_eq!(captures.edges.len(), 5);
        assert_eq!(captures.records.len(), 3);

        captures.owners[0].direct[0].1 = Some(2);
        let root = captures
            .roots(&occurrences)
            .next_root(&mut budget)
            .expect("opaque root selection")
            .expect("opaque root");
        let mut cursor = root.locations(&mut budget).expect("opaque setup");
        let before = budget.visits;
        assert!(cursor
            .next_location(&mut budget)
            .expect("opaque edge")
            .is_none());
        assert_eq!(budget.visits - before, 1, "the original edge read is paid");
        assert_eq!(captures.edges[2].children, retained_children);
    }

    #[test]
    #[trace("FR-531-AC-65")]
    fn source_use_formula_coordinates_count_repeated_raw_edges() {
        let (mut captures, mut occurrences) = fixture();
        let root_key = key("formula");
        let atom_key = key("holds");
        for node in [root_key, atom_key] {
            let origin = occurrences
                .record(
                    node.clone(),
                    OccurrenceRole::Expression,
                    Location::root(ExpressionOwner::Expression),
                    crate::check::test_exact::exact(),
                )
                .expect("within the fixture limits");
            captures.records.push(Record {
                node: node.into(),
                origin: Some(origin),
            });
        }
        captures.edges.push(Edge {
            follow_children: true,
            interval: None,
            record: Some(4),
            children: vec![],
            parts: vec![(FormulaPart::Holds, Some(1))],
        });
        captures.edges.push(Edge {
            follow_children: true,
            interval: None,
            record: Some(3),
            children: vec![5, 5],
            parts: vec![],
        });
        captures.owners[0].direct.clear();
        captures.owners[0].formula = Some(6);
        let mut budget = Budget::finite(10_000);
        let mut roots = captures.roots(&occurrences);
        let mut slots = Vec::new();
        while let Some(root) = roots.next_root(&mut budget).expect("raw roots") {
            slots.push(root.slot);
            let mut walk = root.locations(&mut budget).expect("exact original root");
            let mut rows = 0;
            while walk
                .next_location(&mut budget)
                .expect("captured visit")
                .is_some()
            {
                rows += 1;
            }
            assert_eq!(rows, if root.slot == Slot::Formula { 3 } else { 1 });
        }
        assert_eq!(
            slots,
            [
                Slot::Formula,
                Slot::Holds { formula_ordinal: 1 },
                Slot::Holds { formula_ordinal: 2 }
            ]
        );
    }

    #[test]
    #[trace("FR-531-AC-67")]
    fn source_use_exact_allowances_admit_and_one_short_fuses() {
        let (captures, occurrences) = fixture();
        let run = |budget: &mut Budget| {
            let mut roots = captures.roots(&occurrences);
            let root = roots
                .next_root(budget)
                .expect("root allowance")
                .expect("root");
            root.locations(budget).expect("setup allowance")
        };
        let mut measured = Budget::finite(1_000);
        let mut cursor = run(&mut measured);
        while cursor
            .next_location(&mut measured)
            .expect("measured allowance")
            .is_some()
        {}
        let mut exact = Budget::finite(measured.visits);
        let mut cursor = run(&mut exact);
        let mut count = 0;
        while cursor
            .next_location(&mut exact)
            .expect("exact allowance")
            .is_some()
        {
            count += 1;
        }
        assert_eq!(count, 3);
        let mut budget = Budget::finite(measured.visits - 1);
        let mut cursor = run(&mut budget);
        loop {
            match cursor.next_location(&mut budget) {
                Ok(Some(_)) => {}
                Err(SourceUseRefusal::Budget(_)) => break,
                other => panic!("one short must refuse: {other:?}"),
            }
        }
        let prefix = (budget.visits, budget.denied);
        assert!(cursor
            .next_location(&mut budget)
            .expect("denied cursor is fused")
            .is_none());
        assert_eq!(prefix, (budget.visits, budget.denied));
    }

    #[test]
    #[trace("FR-531-AC-65", "FR-531-AC-67")]
    fn source_use_deep_and_shared_edges_lend_one_original_location() {
        let (mut captures, occurrences) = fixture();
        let mut root = 1;
        for _ in 0..10_000 {
            let next = captures.edges.len();
            captures.edges.push(Edge {
                follow_children: true,
                interval: None,
                record: None,
                children: vec![root],
                parts: vec![],
            });
            root = next;
        }
        let deep = root;
        root = 1;
        for _ in 0..12 {
            let next = captures.edges.len();
            captures.edges.push(Edge {
                follow_children: true,
                interval: None,
                record: None,
                children: vec![root, root],
                parts: vec![],
            });
            root = next;
        }
        let mut budget = Budget::finite(1_000_000);
        for (target, expected) in [(deep, 1), (root, 4096)] {
            captures.owners[0].direct[0].1 = Some(target);
            let mut roots = captures.roots(&occurrences);
            let root = roots
                .next_root(&mut budget)
                .expect("bounded deep root")
                .expect("root");
            let mut cursor = root.locations(&mut budget).expect("deep setup");
            let mut count = 0;
            let mut selected = None;
            while let Some(row) = cursor
                .next_location(&mut budget)
                .expect("bounded shared walk")
            {
                assert_eq!(row.visit, count);
                if let Some(location) = selected {
                    assert!(std::ptr::eq(location, row.location));
                }
                selected = Some(row.location);
                count += 1;
            }
            assert_eq!(count, expected);
        }
        assert_eq!(
            captures.edges.len(),
            10_017,
            "the retained graph is compact despite repeated visits"
        );
    }
}
