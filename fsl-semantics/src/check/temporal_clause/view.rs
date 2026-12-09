// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-only reads of the provider's temporal clause records (FR-400).
//!
//! The provider's `TemporalClaim`, `CheckedTemporalClause` and
//! `CheckedTemporalClauseNode` have no FSL-specific methods. What the checker
//! and its consumers read beyond the provider's accessors lives here, as free
//! functions over the provider record and, where it reads a fact the provider
//! omits, its [`TemporalClauseFacts`].

use super::*;
use filament_checked::model::population::PopulationDomain as ProviderPopulation;
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_semantic_value::bound::DomainKind as ProviderDomainKind;

/// The provider's spelling of an FSL unbounded-domain kind.
pub(crate) fn domain_kind_to_provider(kind: DomainKind) -> ProviderDomainKind {
    match kind {
        DomainKind::Collection => ProviderDomainKind::Collection,
        DomainKind::Population => ProviderDomainKind::Population,
        DomainKind::Integer => ProviderDomainKind::Integer,
        DomainKind::Recursive => ProviderDomainKind::Recursive,
        DomainKind::Loop => ProviderDomainKind::Loop,
        DomainKind::InfiniteTrace => ProviderDomainKind::InfiniteTrace,
        DomainKind::Quantity => ProviderDomainKind::Quantity,
    }
}

/// The FSL spelling of a provider unbounded-domain kind.
pub(crate) fn domain_kind_from_provider(kind: ProviderDomainKind) -> DomainKind {
    match kind {
        ProviderDomainKind::Collection => DomainKind::Collection,
        ProviderDomainKind::Population => DomainKind::Population,
        ProviderDomainKind::Integer => DomainKind::Integer,
        ProviderDomainKind::Recursive => DomainKind::Recursive,
        ProviderDomainKind::Loop => DomainKind::Loop,
        ProviderDomainKind::InfiniteTrace => DomainKind::InfiniteTrace,
        ProviderDomainKind::Quantity => DomainKind::Quantity,
    }
}

/// Each parameter position's domain kind, in the provider's spelling.
pub(crate) fn domain_kinds_to_provider(
    domains: BTreeMap<(usize, Vec<u32>), DomainKind>,
) -> BTreeMap<(usize, Vec<u32>), ProviderDomainKind> {
    domains
        .into_iter()
        .map(|(key, kind)| (key, domain_kind_to_provider(kind)))
        .collect()
}

/// The provider's record of a population the FSL checker lists.
pub(crate) fn provider_population(population: &PopulationDomain) -> ProviderPopulation {
    filament_checked::construct::population_domain(
        population.object(),
        population.ordinal,
        population.maximum(),
    )
}

/// A claim over the unbounded domains `domains`, with no populations and
/// no fairness: the claim of a hyper clause, or of a relation (FR-488).
pub(crate) fn claim_of(
    domains: BTreeMap<(usize, Vec<u32>), DomainKind>,
    infinite_trace: bool,
    model_subject: bool,
) -> TemporalClaim {
    filament_checked::construct::temporal_claim(
        domain_kinds_to_provider(domains),
        infinite_trace,
        Vec::new(),
        BTreeSet::new(),
        model_subject,
    )
}

/// The FSL record of a population the provider's claim lists.
pub(crate) fn fsl_population(population: &ProviderPopulation) -> PopulationDomain {
    PopulationDomain {
        object: population.object(),
        ordinal: population.ordinal(),
        maximum: population.maximum(),
    }
}

/// The provider's spelling of an aggregate's comparison.
pub(crate) fn clock_op(comparison: fsl_forms::AggregateComparison) -> ClockOp {
    match comparison {
        fsl_forms::AggregateComparison::Less => ClockOp::Less,
        fsl_forms::AggregateComparison::LessEqual => ClockOp::LessOrEqual,
        fsl_forms::AggregateComparison::Equal => ClockOp::Equal,
        fsl_forms::AggregateComparison::GreaterEqual => ClockOp::GreaterOrEqual,
        fsl_forms::AggregateComparison::Greater => ClockOp::Greater,
    }
}

/// The claim's requirement record (FR-326 "Requirement record"), keyed
/// by the clause's checked node and each parameter's, in the order the
/// clause declares them. `populations` are the keys of the claim's
/// populations, in its order; the record takes no universe (FR-336-AC-1).
///
/// `named` are the keys of the unbounded populations the clause's
/// `holds` atoms name (FR-391 "Requirements"), each a population domain
/// of the record. `punctual` is the clause's unsupported punctual interval.
pub fn claim_requirements(
    claim: &TemporalClaim,
    punctual: Option<Span>,
    clause: NodeKey,
    parameters: &[NodeKey],
    populations: &[DomainKey],
    named: &[DomainKey],
) -> Result<Requirements, InternalFault> {
    let mut domains = BTreeMap::new();
    for ((index, path), kind) in claim.parameter_domains() {
        let node = parameters
            .get(*index)
            .ok_or_else(|| InternalFault::new(STAGE, "parameter-node-keyed"))?;
        domains.insert(
            DomainKey::Node {
                node: node.clone(),
                path: path.clone(),
            },
            domain_kind_from_provider(*kind),
        );
    }
    if claim.infinite_trace() {
        domains.insert(
            DomainKey::Node {
                node: clause,
                path: Vec::new(),
            },
            DomainKind::InfiniteTrace,
        );
    }
    if populations.len() != claim.populations().len() {
        return Err(InternalFault::new(STAGE, "population-domain-keyed"));
    }
    for key in populations {
        domains.insert(key.clone(), DomainKind::Population);
    }
    for key in named {
        domains.insert(key.clone(), DomainKind::Population);
    }
    Ok(claim_requirements_over(
        claim,
        punctual,
        ClaimExtent::from_domains(domains),
    ))
}

/// The claim's requirements over `extent`: its kind, fairness kinds,
/// model subject and punctual disposition, as [`claim_requirements`] writes
/// them around the extent it keys.
pub fn claim_requirements_over(
    claim: &TemporalClaim,
    punctual: Option<Span>,
    extent: ClaimExtent,
) -> Requirements {
    let requirements = Requirements::new(claim.kind(), extent)
        .with_fairness(claim.fairness().iter().copied());
    let requirements = if claim.model_subject() {
        requirements.over_model_subject()
    } else {
        requirements
    };
    match punctual {
        Some(span) => requirements.with_unsupported(UnsupportedItem::PunctualInterval { span }),
        None => requirements,
    }
}

/// The kinds of the domains [`claim_requirements`] keys before the
/// populations its `holds` atoms name: each parameter's unbounded type
/// position, the formula's infinite trace and each unbounded population
/// of the `over` type (FR-290 reads an extent's classification from these
/// kinds alone).
pub fn claim_domain_kinds(claim: &TemporalClaim) -> Vec<DomainKind> {
    let mut kinds: Vec<DomainKind> = claim
        .parameter_domains()
        .values()
        .map(|kind| domain_kind_from_provider(*kind))
        .collect();
    if claim.infinite_trace() {
        kinds.push(DomainKind::InfiniteTrace);
    }
    kinds.extend(claim.populations().iter().map(|_| DomainKind::Population));
    kinds
}

/// The first operator that counts trace positions, in formula order, as
/// the source spells its operator and bounds: `previous` and every
/// interval that is not the whole future (`[0,*]`). `None` means every
/// temporal operator preserves the positions of an infinite trace, so an
/// unbounded `once` or `historically` is not named.
pub fn position_counting_operator(facts: &TemporalClauseFacts) -> Option<String> {
    facts.operators().iter().find_map(|operator| {
        let interval = match &operator.interval {
            Some(CheckedInterval::Steps(interval)) => match (interval.lower(), interval.upper()) {
                (0, TemporalUpper::Open) => None,
                (lower, TemporalUpper::Finite(upper)) => Some(format!("[{lower},{upper}]")),
                (lower, TemporalUpper::Open) => Some(format!("[{lower},*]")),
            },
            Some(CheckedInterval::Timed(_)) => Some("[time]".to_owned()),
            None => None,
        }?;
        let name = match operator.operator {
            TemporalOperator::Eventually => "eventually",
            TemporalOperator::Always => "always",
            TemporalOperator::Once => "once",
            TemporalOperator::Historically => "historically",
            TemporalOperator::Until => "until",
            TemporalOperator::Release => "release",
            TemporalOperator::Since => "since",
            TemporalOperator::Triggered => "triggered",
            TemporalOperator::Not
            | TemporalOperator::And
            | TemporalOperator::Or
            | TemporalOperator::Implies => "",
        };
        Some(format!("{name}{interval}"))
    })
}

fn interval_of(facts: &TemporalClauseFacts, node: TemporalNodeId) -> Option<&CheckedInterval> {
    facts
        .operators()
        .iter()
        .find(|operator| operator.node == node)?
        .interval
        .as_ref()
}

/// The FSpec FR-255 key of the step interval `node` carries, under the
/// clause's profile and clock binding; `None` when `node` carries no
/// finite step interval.
pub fn interval_key(
    clause: &CheckedTemporalClause,
    facts: &TemporalClauseFacts,
    node: TemporalNodeId,
) -> Option<IntervalKey> {
    match interval_of(facts, node)? {
        CheckedInterval::Steps(interval) => fsl_foundation::bound::IntervalKey::of(
            interval,
            facts.profile_ref().clone(),
            clause.clock_binding().clone(),
        ),
        CheckedInterval::Timed(_) => None,
    }
}

/// The FSpec FR-255 key of the timed interval `node` carries, under the
/// clause's profile and clock binding, with each end's openness
/// (FR-234-AC-2); `None` when `node` carries no timed interval.
pub fn timed_interval_key(
    clause: &CheckedTemporalClause,
    facts: &TemporalClauseFacts,
    node: TemporalNodeId,
) -> Option<TimedIntervalKey> {
    match interval_of(facts, node)? {
        CheckedInterval::Timed(interval) => Some(fsl_foundation::bound::TimedIntervalKey::new(
            interval.clone(),
            facts.profile_ref().clone(),
            clause.clock_binding().clone(),
        )),
        CheckedInterval::Steps(_) => None,
    }
}

/// The time unit node of each `duration` window of the clause's window
/// aggregate atoms, which FSpec FR-370 requires to be the clause's clock
/// unit (FR-337 "Aggregate formula emission").
pub fn duration_window_units(clause: &CheckedTemporalClause) -> impl Iterator<Item = &NodeKey> {
    clause
        .aggregates()
        .values()
        .filter_map(|aggregate| match aggregate.window() {
            AggregateWindow::Duration(window) => Some(window.unit()),
            AggregateWindow::Positions { .. } => None,
        })
}

/// The model-owned nominal nodes the clause's `duration` windows are
/// typed by, each window's dimension and unit closure in dependency
/// order. S3 does not lower them; the emitter writes them (FR-322
/// "Model-owned members").
pub fn duration_window_model_nodes<'a>(
    clause: &'a CheckedTemporalClause,
    facts: &'a TemporalClauseFacts,
) -> impl Iterator<Item = &'a TimeNominalNode> {
    clause
        .aggregates()
        .iter()
        .filter_map(|(index, aggregate)| match aggregate.window() {
            AggregateWindow::Duration(_) => Some(facts.window_nominal_nodes(*index)),
            AggregateWindow::Positions { .. } => None,
        })
        .flatten()
        .filter(|node| matches!(node.origin, TimeNominalOrigin::Model(_)))
}

/// Whether the activation reads the state beyond the trigger: it has a
/// `when` guard or the clause declares a capture (FR-337).
pub fn reads_at_activation(clause: &CheckedTemporalClause) -> bool {
    matches!(clause.activation(), Activation::Each { guarded: true })
        || !clause.captures().is_empty()
}

/// The protocol step identities the clause reads, by protocol control
/// node and identity field (FSpec FR-828). A step read is legal only in a
/// temporal clause's own expressions, so the clause's conditions,
/// aggregate expressions, guard and capture initializers hold every one.
#[implements("FR-205-AC-17", "FSpec-FR-828-AC-6")]
pub fn clause_step_reads(node: &CheckedTemporalClauseNode) -> crate::check::ClauseStepReads {
    let mut reads = crate::check::ClauseStepReads::default();
    for read in node.step_reads() {
        reads.protocols.insert(read.protocol);
        let set = match read.field {
            filament_checked::node::StepIdentityField::Message => &mut reads.message,
            filament_checked::node::StepIdentityField::Delivery => &mut reads.delivery,
            filament_checked::node::StepIdentityField::Effect => &mut reads.effect,
        };
        set.insert(filament_checked::model::protocol::ProtocolNodeId::new(
            read.node.index(),
        ));
    }
    reads
}
