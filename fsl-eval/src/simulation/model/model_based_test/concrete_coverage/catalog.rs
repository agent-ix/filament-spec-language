// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sealed transition facts and independent bounded-denominator receipts.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;

use filament_exact::CancelCause;
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;

use super::{ConcreteModelEdge, ConcreteModelPair};
use crate::simulation::StateKey;

/// Opaque identities that must agree across one prepared catalog and use.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CatalogIdentity {
    subject: [u8; 32],
    context: [u8; 32],
    source: [u8; 32],
    evaluator: [u8; 32],
    identity_schema: [u8; 32],
    tool_configuration: [u8; 32],
    limits: [u8; 32],
    sampler: DefinitionRef,
    sampler_transform: [u8; 32],
}

/// Dense state identifier assigned by native insertion order.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct DenseStateId(u64);

impl DenseStateId {
    /// Construct an ID from the independent state's insertion ordinal.
    pub(super) fn from_index(index: usize) -> Option<Self> {
        u64::try_from(index).ok().map(Self)
    }

    fn index(self) -> Result<usize, CatalogValidationError> {
        usize::try_from(self.0).map_err(|_| CatalogValidationError::ChoiceOrder)
    }
}

/// Dense edge identifier assigned by state insertion and sampler choice order.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct DenseEdgeId(u64);

impl DenseEdgeId {
    /// Construct an ID from the independent ordered edge ordinal.
    pub(super) fn from_index(index: usize) -> Option<Self> {
        u64::try_from(index).ok().map(Self)
    }

    fn index(self) -> Result<usize, CatalogValidationError> {
        usize::try_from(self.0).map_err(|_| CatalogValidationError::ChoiceOrder)
    }
}

impl CatalogIdentity {
    /// Construct the exact binding supplied by the prepared-relation adapter.
    ///
    /// Fields remain opaque here: the owner computes these identities from
    /// the checked model, active context, source/evaluator revisions, identity
    /// schema, tool configuration, limits, and pinned sampler transform.
    /// Consumers can compare the whole binding, but cannot mint a partial
    /// qualification.
    #[implements("FR-1074-AC-6")]
    pub(super) fn new(
        subject: [u8; 32],
        context: [u8; 32],
        source: [u8; 32],
        evaluator: [u8; 32],
        identity_schema: [u8; 32],
        tool_configuration: [u8; 32],
        limits: [u8; 32],
        sampler: DefinitionRef,
        sampler_transform: [u8; 32],
    ) -> Self {
        Self {
            subject,
            context,
            source,
            evaluator,
            identity_schema,
            tool_configuration,
            limits,
            sampler,
            sampler_transform,
        }
    }

    fn complete(&self) -> bool {
        [
            &self.subject,
            &self.context,
            &self.source,
            &self.evaluator,
            &self.identity_schema,
            &self.tool_configuration,
            &self.limits,
            &self.sampler_transform,
        ]
        .into_iter()
        .all(|digest| digest.iter().any(|byte| *byte != 0))
    }
}

/// One native-accounting category recorded by the expansion producer.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum ChargeKind {
    /// Logical expansion and dispatch work.
    Work,
    /// Canonical identity bytes.
    IdentityBytes,
    /// Builder and retained storage bytes.
    StorageBytes,
}

/// Physical page retained by the catalog index, independent of model-work
/// charges replayed from a source fact.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct CatalogPageReceipt {
    /// Zero-based physical page ordinal.
    pub page: u64,
    /// First dense edge ID stored by this page.
    pub first_edge: DenseEdgeId,
    /// Number of consecutive edge rows in this page.
    pub edge_count: u64,
    /// Retained physical bytes charged to catalog construction.
    pub retained_bytes: u64,
}

/// Physical catalog construction costs, kept outside logical source replay.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CatalogBuildReceipt {
    /// Page rows in physical build order.
    pub pages: Vec<CatalogPageReceipt>,
    /// Exact sum of retained physical page bytes.
    pub retained_bytes: u64,
    /// Peak transient bytes used while producing pages.
    pub peak_build_bytes: u64,
    /// Maximum pages admitted for this physical catalog build.
    pub page_limit: usize,
    /// Maximum retained page bytes admitted for this physical catalog build.
    pub byte_limit: u64,
    /// Original build stop, if the catalog did not finish completely.
    pub stop: Option<CatalogBuildStop>,
}

/// Typed reason a physical page build did not finish.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CatalogBuildStop {
    /// Original caller cancellation.
    Cancelled(CancelCause),
    /// Physical catalog page ceiling.
    PageLimit(usize),
    /// Physical retained-byte ceiling.
    ByteLimit(u64),
}

/// One successful, ordered charge in an outgoing choice's native prefix.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ChargePrefixEntry {
    /// Accounting category.
    pub kind: ChargeKind,
    /// Ordinal in the shared execution's charge stream.
    pub ordinal: u64,
    /// Available budget immediately before this charge.
    pub available: u64,
    /// Amount accepted by this charge.
    pub amount: u64,
}

/// A denied charge, including the exact first-denial location.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct FirstDenial {
    /// Ordinal of the first denial for this category.
    pub ordinal: u64,
    /// Available budget at denial.
    pub available: u64,
    /// Requested amount.
    pub requested: u64,
}

/// A complete charged attempt, accepted or denied, in native order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ChargeObservation {
    /// Accounting category.
    pub kind: ChargeKind,
    /// Ordinal in the shared execution's charge stream.
    pub ordinal: u64,
    /// Available budget before the attempt.
    pub available: u64,
    /// Requested amount.
    pub requested: u64,
    /// Whether the attempt was admitted.
    pub accepted: bool,
}

/// One ordered choice in a prepared source state's outgoing relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CheckedTransitionFact {
    identity: CatalogIdentity,
    source_id: DenseStateId,
    edge_id: DenseEdgeId,
    target_id: DenseStateId,
    source: StateKey,
    choice_index: usize,
    edge: Arc<ConcreteModelEdge>,
    /// Authenticated origin/occurrence token for effect replay.
    pub origin: [u8; 32],
    /// Canonical effect template bytes from the native expansion.
    pub effect_template: Arc<[u8]>,
    /// Exact ordered read-footprint tokens used by the expansion.
    pub read_set: Arc<[[u8; 32]]>,
    /// Successful costs preceding this choice's exact denial, if any.
    pub charge_prefix: Arc<[ChargePrefixEntry]>,
    /// All attempts needed to independently reconstruct first denials.
    charge_observations: Arc<[ChargeObservation]>,
    /// Claimed first denial per accounting category.
    pub first_denial: BTreeMap<ChargeKind, FirstDenial>,
}

impl CheckedTransitionFact {
    /// Construct one closed fact. Full graph validation is performed by the
    /// catalog seal, after all outgoing choices are present.
    #[implements("FR-1074-AC-6")]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn new(
        identity: CatalogIdentity,
        source_id: DenseStateId,
        edge_id: DenseEdgeId,
        target_id: DenseStateId,
        source: StateKey,
        choice_index: usize,
        edge: Arc<ConcreteModelEdge>,
        origin: [u8; 32],
        effect_template: Arc<[u8]>,
        read_set: Arc<[[u8; 32]]>,
        charge_prefix: Arc<[ChargePrefixEntry]>,
        charge_observations: Arc<[ChargeObservation]>,
        first_denial: BTreeMap<ChargeKind, FirstDenial>,
    ) -> Self {
        Self {
            identity,
            source_id,
            edge_id,
            target_id,
            source,
            choice_index,
            edge,
            origin,
            effect_template,
            read_set,
            charge_prefix,
            charge_observations,
            first_denial,
        }
    }
}

/// Authority returned by the independent bounded-denominator checker.
///
/// The checker, not the transition-fact producer, assigns dense state and edge
/// IDs. State IDs preserve native insertion order; edge IDs preserve each
/// state's exact sampler-order outgoing choices. The `seal` method requires
/// this authority separately from the producer's fact vector and compares
/// every fact to the corresponding denominator row.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct IndependentDenominator {
    identity: CatalogIdentity,
    horizon: usize,
    /// States in native insertion order, never sorted to derive IDs.
    states: Vec<StateKey>,
    /// Edges in state insertion order and each state's sampler order.
    edges: Vec<Arc<ConcreteModelEdge>>,
    /// One dense contiguous edge range for each dense state ID.
    outgoing_offsets: Vec<Range<usize>>,
    /// Consecutive pairs in their independent denominator authority.
    pairs: Vec<(DenseEdgeId, DenseEdgeId)>,
    /// Physical build evidence is separate from logical charge prefixes.
    physical: CatalogBuildReceipt,
}

impl IndependentDenominator {
    /// Retain facts supplied by the independent native denominator traversal.
    #[implements("FR-1074-AC-6")]
    pub(super) fn from_native_denominator(
        identity: CatalogIdentity,
        horizon: usize,
        states: Vec<StateKey>,
        edges: Vec<Arc<ConcreteModelEdge>>,
        outgoing_offsets: Vec<Range<usize>>,
        pairs: Vec<(DenseEdgeId, DenseEdgeId)>,
        physical: CatalogBuildReceipt,
    ) -> Self {
        Self {
            identity,
            horizon,
            states,
            edges,
            outgoing_offsets,
            pairs,
            physical,
        }
    }
}

/// Reasons a source fact or denominator could not be authenticated.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CatalogValidationError {
    /// The requested and supplied subject/source/context/tool binding differs.
    BindingMismatch,
    /// A binding is missing a required identity or sampler transform.
    IncompleteBinding,
    /// Facts are not in source and sampler-choice order.
    ChoiceOrder,
    /// An edge's source does not match its outgoing state.
    SourceMismatch,
    /// A charge prefix is not a prefix of the complete observations.
    ChargePrefix,
    /// First-denial map differs from the first denied attempts.
    FirstDenial,
    /// Catalog receipt counters or binding do not match the sealed facts.
    ReceiptMismatch,
    /// Physical construction stopped before all dense edge ordinals existed.
    BuildStopped(CatalogBuildStop),
    /// The independent denominator does not match the fact edge relation.
    DenominatorMismatch,
    /// A denominator pair is discontinuous or references an unknown edge.
    InvalidPair,
}

/// A sealed fact list and its separate denominator evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CheckedTransitionCatalog {
    identity: CatalogIdentity,
    horizon: usize,
    facts: Vec<CheckedTransitionFact>,
    states: Vec<StateKey>,
    outgoing_offsets: Vec<Range<usize>>,
    edges: BTreeSet<Arc<ConcreteModelEdge>>,
    pairs: BTreeSet<ConcreteModelPair>,
    denominator: IndependentDenominator,
}

impl CheckedTransitionCatalog {
    /// Seal all source facts against the exact independent denominator.
    #[implements("FR-1074-AC-6")]
    pub(super) fn seal(
        expected: &CatalogIdentity,
        facts: Vec<CheckedTransitionFact>,
        denominator: IndependentDenominator,
    ) -> Result<Self, CatalogValidationError> {
        if !expected.complete() || !denominator.identity.complete() {
            return Err(CatalogValidationError::IncompleteBinding);
        }
        if expected != &denominator.identity || facts.iter().any(|fact| &fact.identity != expected)
        {
            return Err(CatalogValidationError::BindingMismatch);
        }
        validate_facts(
            &facts,
            &denominator.states,
            &denominator.edges,
            &denominator.outgoing_offsets,
        )?;
        let edges: BTreeSet<_> = denominator.edges.iter().cloned().collect();
        if edges.len() != denominator.edges.len()
            || facts
                .iter()
                .enumerate()
                .any(|(index, fact)| denominator.edges.get(index) != Some(&fact.edge))
        {
            return Err(CatalogValidationError::DenominatorMismatch);
        }
        let mut pairs = BTreeSet::new();
        for (first_id, second_id) in &denominator.pairs {
            let first = edge_at(&denominator.edges, *first_id)?;
            let second = edge_at(&denominator.edges, *second_id)?;
            if first.target != second.source {
                return Err(CatalogValidationError::InvalidPair);
            }
            pairs.insert(ConcreteModelPair {
                first: first.clone(),
                second: second.clone(),
            });
        }
        if pairs.len() != denominator.pairs.len()
            || (denominator.horizon < 2 && !denominator.pairs.is_empty())
        {
            return Err(CatalogValidationError::InvalidPair);
        }
        validate_physical_pages(&denominator.physical, denominator.edges.len())?;
        Ok(Self {
            identity: expected.clone(),
            horizon: denominator.horizon,
            facts,
            states: denominator.states.clone(),
            outgoing_offsets: denominator.outgoing_offsets.clone(),
            edges,
            pairs,
            denominator,
        })
    }

    /// Exact producer binding for a later consumer admission check.
    pub(super) fn identity(&self) -> &CatalogIdentity {
        &self.identity
    }

    /// Declared bounded horizon.
    pub(super) const fn horizon(&self) -> usize {
        self.horizon
    }

    /// Sampler-ordered choices for one exact source state.
    pub(super) fn outgoing(&self, source: DenseStateId) -> Option<&[CheckedTransitionFact]> {
        let index = source.index().ok()?;
        let range = self.outgoing_offsets.get(index)?.clone();
        self.facts.get(range)
    }

    /// Lookup one exact edge fact after all identity and order checks.
    pub(super) fn fact(&self, edge: &ConcreteModelEdge) -> Option<&CheckedTransitionFact> {
        self.facts.iter().find(|fact| fact.edge.as_ref() == edge)
    }

    /// Validate an already replayed path against facts and pair receipts.
    /// Scoring consumes this result only after the caller has settled effects
    /// and native replay under the original execution context.
    #[implements("FR-1074-AC-6")]
    pub(super) fn replay_facts<'a>(
        &'a self,
        path: &[ConcreteModelEdge],
    ) -> Result<Vec<&'a CheckedTransitionFact>, CatalogValidationError> {
        let mut matched = Vec::with_capacity(path.len());
        let mut previous: Option<&ConcreteModelEdge> = None;
        for edge in path {
            let fact = self
                .fact(edge)
                .ok_or(CatalogValidationError::DenominatorMismatch)?;
            if let Some(first) = previous {
                if !self.pairs.contains(&ConcreteModelPair {
                    first: self
                        .fact(first)
                        .ok_or(CatalogValidationError::DenominatorMismatch)?
                        .edge
                        .clone(),
                    second: fact.edge.clone(),
                }) {
                    return Err(CatalogValidationError::InvalidPair);
                }
            }
            previous = Some(edge);
            matched.push(fact);
        }
        Ok(matched)
    }

    /// Check that the sealed denominator receipt still matches its contents.
    pub(super) fn denominator_is_intact(&self) -> bool {
        self.denominator.identity == self.identity
            && self.denominator.horizon == self.horizon
            && self.denominator.states == self.states
            && self.denominator.outgoing_offsets == self.outgoing_offsets
            && self
                .denominator
                .edges
                .iter()
                .cloned()
                .collect::<BTreeSet<_>>()
                == self.edges
            && self.denominator.pairs.iter().all(|(first, second)| {
                edge_at(&self.denominator.edges, *first)
                    .ok()
                    .zip(edge_at(&self.denominator.edges, *second).ok())
                    .is_some_and(|(first, second)| {
                        self.pairs.contains(&ConcreteModelPair {
                            first: first.clone(),
                            second: second.clone(),
                        })
                    })
            })
    }

    /// Independently authenticated feasible edges.
    pub(super) fn edges(&self) -> &BTreeSet<Arc<ConcreteModelEdge>> {
        &self.edges
    }

    /// Independently authenticated feasible consecutive pairs.
    pub(super) fn pairs(&self) -> &BTreeSet<ConcreteModelPair> {
        &self.pairs
    }
}

fn validate_facts(
    facts: &[CheckedTransitionFact],
    states: &[StateKey],
    edges: &[Arc<ConcreteModelEdge>],
    outgoing_offsets: &[Range<usize>],
) -> Result<(), CatalogValidationError> {
    if states.iter().collect::<BTreeSet<_>>().len() != states.len()
        || facts.len() != edges.len()
        || outgoing_offsets.len() != states.len()
    {
        return Err(CatalogValidationError::DenominatorMismatch);
    }
    let mut next_edge = 0_usize;
    for (index, fact) in facts.iter().enumerate() {
        let source_index = fact.source_id.index()?;
        let target_index = fact.target_id.index()?;
        let expected_edge_id =
            DenseEdgeId::from_index(index).ok_or(CatalogValidationError::ChoiceOrder)?;
        if source_index >= states.len()
            || target_index >= states.len()
            || states.get(source_index) != Some(&fact.source)
            || states.get(target_index) != Some(&fact.edge.target)
            || fact.edge_id != expected_edge_id
            || edges.get(index) != Some(&fact.edge)
        {
            return Err(CatalogValidationError::ChoiceOrder);
        }
        if fact.edge.source != fact.source {
            return Err(CatalogValidationError::SourceMismatch);
        }
        if !charges_match(fact) {
            return Err(CatalogValidationError::ChargePrefix);
        }
        if first_denials(&fact.charge_observations) != fact.first_denial {
            return Err(CatalogValidationError::FirstDenial);
        }
    }
    for (state_index, range) in outgoing_offsets.iter().enumerate() {
        if range.start != next_edge || range.end < range.start || range.end > facts.len() {
            return Err(CatalogValidationError::ChoiceOrder);
        }
        for (choice_index, fact) in facts[range.clone()].iter().enumerate() {
            if fact.source_id.index()? != state_index || fact.choice_index != choice_index {
                return Err(CatalogValidationError::ChoiceOrder);
            }
        }
        next_edge = range.end;
    }
    if next_edge != facts.len() {
        return Err(CatalogValidationError::ChoiceOrder);
    }
    Ok(())
}

fn validate_physical_pages(
    physical: &CatalogBuildReceipt,
    edge_count: usize,
) -> Result<(), CatalogValidationError> {
    if let Some(stop) = physical.stop {
        return Err(CatalogValidationError::BuildStopped(stop));
    }
    if physical.pages.len() > physical.page_limit || physical.retained_bytes > physical.byte_limit {
        return Err(CatalogValidationError::ReceiptMismatch);
    }
    let mut next_edge = 0_u64;
    let mut retained_bytes = 0_u64;
    for (index, page) in physical.pages.iter().enumerate() {
        let page_index =
            u64::try_from(index).map_err(|_| CatalogValidationError::ReceiptMismatch)?;
        if page.page != page_index
            || page.first_edge != DenseEdgeId(next_edge)
            || page.edge_count == 0
            || page.retained_bytes > physical.peak_build_bytes
        {
            return Err(CatalogValidationError::ReceiptMismatch);
        }
        retained_bytes = retained_bytes
            .checked_add(page.retained_bytes)
            .ok_or(CatalogValidationError::ReceiptMismatch)?;
        next_edge = next_edge
            .checked_add(page.edge_count)
            .ok_or(CatalogValidationError::ReceiptMismatch)?;
    }
    let expected =
        u64::try_from(edge_count).map_err(|_| CatalogValidationError::ReceiptMismatch)?;
    if next_edge != expected
        || retained_bytes != physical.retained_bytes
        || (edge_count == 0 && !physical.pages.is_empty())
    {
        return Err(CatalogValidationError::ReceiptMismatch);
    }
    Ok(())
}

fn edge_at(
    edges: &[Arc<ConcreteModelEdge>],
    id: DenseEdgeId,
) -> Result<&Arc<ConcreteModelEdge>, CatalogValidationError> {
    let index = id
        .index()
        .map_err(|_| CatalogValidationError::InvalidPair)?;
    edges.get(index).ok_or(CatalogValidationError::InvalidPair)
}

fn charges_match(fact: &CheckedTransitionFact) -> bool {
    if fact
        .charge_observations
        .iter()
        .position(|observation| !observation.accepted)
        .is_some_and(|first_denial| first_denial + 1 != fact.charge_observations.len())
    {
        return false;
    }
    if fact.charge_observations.windows(2).any(|window| {
        window[0].ordinal >= window[1].ordinal
            || (window[0].accepted && window[0].requested > window[0].available)
            || (!window[0].accepted && window[0].requested <= window[0].available)
    }) {
        return false;
    }
    if fact.charge_observations.last().is_some_and(|observation| {
        (observation.accepted && observation.requested > observation.available)
            || (!observation.accepted && observation.requested <= observation.available)
    }) {
        return false;
    }
    let accepted: Vec<_> = fact
        .charge_observations
        .iter()
        .filter(|observation| observation.accepted)
        .map(|observation| ChargePrefixEntry {
            kind: observation.kind,
            ordinal: observation.ordinal,
            available: observation.available,
            amount: observation.requested,
        })
        .collect();
    accepted.as_slice() == fact.charge_prefix.as_ref()
}

fn first_denials(observations: &[ChargeObservation]) -> BTreeMap<ChargeKind, FirstDenial> {
    let mut denials = BTreeMap::new();
    for observation in observations
        .iter()
        .filter(|observation| !observation.accepted)
    {
        denials.entry(observation.kind).or_insert(FirstDenial {
            ordinal: observation.ordinal,
            available: observation.available,
            requested: observation.requested,
        });
    }
    denials
}

#[cfg(test)]
mod tests {
    use super::*;

    #[implements("FR-1074-AC-6")]
    fn identity() -> CatalogIdentity {
        CatalogIdentity::new(
            [1; 32],
            [2; 32],
            [3; 32],
            [4; 32],
            [5; 32],
            [7; 32],
            [8; 32],
            DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
                .expect("static sampler definition is valid"),
            [6; 32],
        )
    }

    #[test]
    #[implements("FR-1074-AC-6")]
    fn seal_keeps_an_independent_empty_denominator_authority() {
        let identity = identity();
        let denominator = IndependentDenominator::from_native_denominator(
            identity.clone(),
            0,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            CatalogBuildReceipt {
                pages: Vec::new(),
                retained_bytes: 0,
                peak_build_bytes: 0,
                page_limit: 0,
                byte_limit: 0,
                stop: None,
            },
        );
        let catalog = CheckedTransitionCatalog::seal(&identity, Vec::new(), denominator)
            .expect("empty closed relation is a valid catalog");

        assert!(catalog.denominator_is_intact());
        assert!(catalog.replay_facts(&[]).unwrap().is_empty());
    }

    #[test]
    #[implements("FR-1074-AC-6")]
    fn first_denial_map_uses_the_first_denied_attempt_per_category() {
        let observations = [
            ChargeObservation {
                kind: ChargeKind::Work,
                ordinal: 0,
                available: 5,
                requested: 3,
                accepted: true,
            },
            ChargeObservation {
                kind: ChargeKind::Work,
                ordinal: 1,
                available: 2,
                requested: 3,
                accepted: false,
            },
            ChargeObservation {
                kind: ChargeKind::Work,
                ordinal: 2,
                available: 2,
                requested: 4,
                accepted: false,
            },
            ChargeObservation {
                kind: ChargeKind::StorageBytes,
                ordinal: 3,
                available: 1,
                requested: 2,
                accepted: false,
            },
        ];
        let denials = first_denials(&observations);

        assert_eq!(
            denials.get(&ChargeKind::Work),
            Some(&FirstDenial {
                ordinal: 1,
                available: 2,
                requested: 3,
            })
        );
        assert_eq!(
            denials.get(&ChargeKind::StorageBytes),
            Some(&FirstDenial {
                ordinal: 3,
                available: 1,
                requested: 2,
            })
        );
    }
}
