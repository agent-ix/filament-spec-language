// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's exact cyclic MDP values, independently checked against all actions.

use super::*;
use ix_trace_rs::implements;

/// Unchecked exact document with its closed wire-profile selection retained.
/// Existing document literals retain their original meaning and encoding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProbabilityProofDocument {
    document: ProbabilityCertificateDocument,
    cyclic_mdp: bool,
    fair_mdp: bool,
    fairness: Vec<super::fairness::Record>,
    positive_infinity_values: Vec<ProbabilityProductKey>,
}

impl ProbabilityProofDocument {
    /// Borrow the untrusted identity, values, ranks and objective data.
    pub fn document(&self) -> &ProbabilityCertificateDocument {
        &self.document
    }

    /// Product keys whose exact expected-reward values are positive infinity.
    pub fn positive_infinity_values(&self) -> &[ProbabilityProductKey] {
        &self.positive_infinity_values
    }

    /// Retain explicitly derived positive-infinity rows in an exact
    /// expected-reward proof document.
    pub fn with_positive_infinity_values(mut self, values: Vec<ProbabilityProductKey>) -> Self {
        let infinite = values
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>();
        self.document
            .values
            .retain(|row| !infinite.contains(&row.state));
        self.positive_infinity_values = infinite.into_iter().collect();
        self
    }

    /// Mutate unchecked identity, values, ranks and objective data for tests.
    /// The retained profile and fairness discriminator are unchanged. Writing
    /// still validates the wire shape; semantic acceptance requires checking.
    #[cfg(feature = "test-support")]
    pub fn document_mut(&mut self) -> &mut ProbabilityCertificateDocument {
        &mut self.document
    }

    /// Whether this document selects a cyclic MDP proof profile.
    pub fn is_cyclic_mdp(&self) -> bool {
        self.cyclic_mdp
    }

    /// Whether this document selects finite cyclic MDP expected reward.
    pub fn is_cyclic_mdp_reward(&self) -> bool {
        self.cyclic_mdp && self.document.reward.is_some()
    }

    /// Whether this unchecked document selects the bounded fair profile.
    pub fn is_bounded_fair(&self) -> bool {
        !self.fairness.is_empty() && !self.fair_mdp
    }

    /// Whether this document selects the unbounded fair reachability profile.
    pub fn is_fair_mdp(&self) -> bool {
        self.fair_mdp
    }
}

/// The closed exact profile an assembled proof document selects.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofProfile {
    /// The acyclic, cyclic-DTMC or bounded profile, with fairness records
    /// for the bounded fair profile.
    Exact,
    /// FR-201's cyclic MDP profile, expected reward when the base has one.
    CyclicMdp,
    /// FR-200's unbounded fair reachability profile.
    FairMdp,
}

/// FR-1051 C-2: assemble an exact proof document from members its caller
/// already computed: the base, the profile it selects and its fairness
/// records. It derives nothing and grants no acceptance; writing still
/// validates the wire shape.
pub fn assemble_probability_proof_document(
    document: ProbabilityCertificateDocument,
    profile: ProofProfile,
    fairness: Vec<super::fairness::Record>,
) -> ProbabilityProofDocument {
    ProbabilityProofDocument {
        document,
        cyclic_mdp: profile == ProofProfile::CyclicMdp,
        fair_mdp: profile == ProofProfile::FairMdp,
        fairness,
        positive_infinity_values: Vec::new(),
    }
}

/// Read a strict exact profile without discarding its wire discriminator.
pub fn read_probability_proof_document(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    read_probability_proof_document_in_scope(bytes, limits, cancel, None)
}

#[implements("FR-203-AC-29")]
fn read_probability_proof_document_in_scope(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    let cyclic_mdp = matches!(
        profile_dispatch(bytes, limits, cancel)?,
        ProfileDispatch::CyclicMdp | ProfileDispatch::CyclicMdpReward
    );
    let fair_mdp = matches!(
        profile_dispatch(bytes, limits, cancel)?,
        ProfileDispatch::FairMdp
    );
    let mut meter = limits.accounting_meter_in_scope(cancel, work);
    let mut fairness = Vec::new();
    let mut positive_infinity_values = Vec::new();
    let document = read_document_profile(
        bytes,
        limits,
        cancel,
        &mut meter,
        cyclic_mdp,
        Some(&mut fairness),
        &mut 0,
        Some(&mut positive_infinity_values),
    )?;
    Ok(ProbabilityProofDocument {
        document,
        cyclic_mdp,
        fair_mdp,
        fairness,
        positive_infinity_values,
    })
}

/// Write the shared canonical schema with the retained exact profile.
/// This produces unchecked evidence, never an acceptance token.
pub fn write_probability_proof_document(
    document: &ProbabilityProofDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    write_probability_proof_document_in_scope(document, limits, cancel, None)
}

/// Write and validate an exact proof document against the caller's item budget.
#[implements("FR-203-AC-29")]
pub fn write_probability_proof_document_with_work_scope(
    document: &ProbabilityProofDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: &filament_exact::WorkScope,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    write_probability_proof_document_in_scope(document, limits, cancel, Some(work))
}

#[implements("FR-203-AC-29")]
fn write_probability_proof_document_in_scope(
    document: &ProbabilityProofDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    if !document.fairness.is_empty() {
        super::fairness::admit_encoding(&document.fairness, limits, cancel)?;
    }
    let bytes = writer::encode_fair_profile(
        &document.document,
        limits,
        cancel,
        document.cyclic_mdp,
        document.fair_mdp,
        &document.fairness,
        &document.positive_infinity_values,
    )?;
    read_probability_proof_document_in_scope(&bytes, limits, cancel, work)?;
    Ok(bytes)
}

test_support_public!(pub(super),
/// Actual stages of the cyclic MDP checker, for default-off test observation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CyclicMdpProbabilityPhase {
    /// Complete original model admission without evaluating the query predicate.
    OriginalAdmission,
    /// Initial reachable graph stopped at the first true predicate.
    StoppedGraph,
    /// Retaining offered value and progress rows.
    Rows,
    /// Exact sums over separate, source-reconstructed action distributions.
    ActionSums,
    /// Checking the positive-support closure of zero states.
    ZeroSupport,
    /// Checking every-action or tight-action progress.
    Progress,
    /// Deriving an unchecked producer progress witness (the unit tests'
    /// rank derivation only).
    #[cfg(test)]
    Ranks,
    /// Classification graph of an until or always claim: decided states absorb.
    Classification,
    /// Maximal end components of the classification graph.
    Components,
    /// Certificate graph with the violating union not expanded.
    CertificateGraph,
});

struct Context<'a, 'control> {
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    fair_mdp: bool,
    bound_side: Option<SubsystemBoundKind>,
    expanded: Option<BTreeSet<ProbabilityProductKey>>,
    meter: filament_exact::Meter,
    storage: u64,
    reward: bool,
    reward_control: Option<&'a super::super::reward::RewardControl<'control>>,
    work: Option<&'a filament_exact::WorkScope>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    observe: Option<&'a mut dyn FnMut(CyclicMdpProbabilityPhase)>,
}

struct FairProgress<'a> {
    zero: Option<&'a BTreeSet<ProbabilityProductKey>>,
    selected_policy: Option<&'a BTreeMap<ProbabilityProductKey, usize>>,
}

pub(super) struct ValueBoundControl<'a, 'control> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) reward: &'a super::super::reward::RewardControl<'control>,
    pub(super) work: Option<&'a filament_exact::WorkScope>,
}

/// The states a fair *minimum* values at zero: `U`, the non-target states in a
/// maximal fair end component. A fair maximum takes FR-201's cyclic maximum
/// conditions unchanged (FR-1041 "Check"), where a state of `U` may reach the
/// target, so it has no such set.
#[implements("FR-1041-AC-3", "FSpec-FR-412-AC-5")]
fn fair_minimum_zero_states(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    graph: &CheckerGraph,
    objective: ProbabilityObjective,
    cx: &mut Context<'_, '_>,
) -> Result<Option<BTreeSet<ProbabilityProductKey>>, ProbabilityDocumentError> {
    if !cx.fair_mdp || objective != ProbabilityObjective::Minimum {
        return Ok(None);
    }
    let claim = bind_claim(claims, claim_facts(system), item, cx.cancel)?;
    super::fairness::non_target_fair_end_component_states(
        system,
        claim,
        graph,
        cx.limits,
        cx.cancel,
        cx.identity,
        &mut cx.meter,
        &mut cx.storage,
        cx.expanded.as_ref(),
    )
    .map(Some)
}

/// Independently reconstruct the unbounded fair eventual MDP and verify that
/// the offered deterministic scheduler has no unfair bottom component.
pub(super) fn fair_scheduler_is_fair(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    rows: &[(ProbabilityProductKey, crate::ProductAction)],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    let claim = bind_claim(claims, claim_facts(system), item, cancel)?;
    if claim.fairness().is_empty()
        || !matches!(
            &claim.form(),
            ProbForm::Reach {
                target: ReachTarget::Eventually(_),
                ..
            } | ProbForm::Probability {
                event: filament_checked::model::probabilistic::Event::Formula { .. },
                ..
            }
        )
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut cx = Context::new(limits, cancel, None);
    cx.fair_mdp = true;
    let (graph, _, _, _, _) = subject(system, claims, item, &mut cx, None)?;
    let binding = claim_binding(system, claim)?;
    let reference = binding.as_ref().map(|binding| &binding.reference);
    Ok(matches!(
        super::long_run::scheduler_is_fair(
            system,
            graph,
            reference,
            rows,
            &claim.fairness(),
            limits,
            cancel,
        )?,
        Some(true)
    ))
}
impl<'a, 'control> Context<'a, 'control> {
    fn new(
        limits: ProbabilityDocumentLimits,
        cancel: &'a Cancel,
        observe: Option<&'a mut dyn FnMut(CyclicMdpProbabilityPhase)>,
    ) -> Self {
        Self::new_with_work(limits, cancel, observe, None)
    }

    #[implements("FR-203-AC-29")]
    fn new_with_work(
        limits: ProbabilityDocumentLimits,
        cancel: &'a Cancel,
        observe: Option<&'a mut dyn FnMut(CyclicMdpProbabilityPhase)>,
        work: Option<&'a filament_exact::WorkScope>,
    ) -> Self {
        Self {
            limits,
            cancel,
            fair_mdp: false,
            bound_side: None,
            expanded: None,
            meter: limits.accounting_meter_in_scope(cancel, work),
            storage: 0,
            reward: false,
            reward_control: None,
            work,
            identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
            observe,
        }
    }
    fn tick(&mut self, phase: CyclicMdpProbabilityPhase) -> Result<(), ProbabilityDocumentError> {
        if let Some(observe) = self.observe.as_mut() {
            observe(phase);
        }
        if self.reward {
            if let Some(control) = self.reward_control {
                use super::super::reward::RewardProbabilityPhase as R;
                control.phase(match phase {
                    CyclicMdpProbabilityPhase::OriginalAdmission => R::Original,
                    CyclicMdpProbabilityPhase::StoppedGraph => R::Stopped,
                    CyclicMdpProbabilityPhase::Progress => R::Progress,
                    #[cfg(test)]
                    CyclicMdpProbabilityPhase::Ranks => R::Ranks,
                    _ => R::Arithmetic,
                })?;
            }
        }
        super::super::reward::visit(self.cancel, &mut self.meter)
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        let mut admission = ProbabilityKeyAdmission::new(
            &mut self.meter,
            &mut self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        filament_exact::Reservation::reserve(&mut admission, bytes)
            .map_err(|_| admission.refusal(fsl_eval::simulation::model::ModelKeyError::Denied))
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
pub(super) fn member_shapes(
    document: &filament_canonical::Document,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<(), ProbabilityDocumentError> {
    let root = document.root();
    let exact_kind = matches!(
        root.get("kind").map(|node| node.node()),
        Some(filament_canonical::Node::String("exact"))
    );
    let allows_positive_infinity = exact_kind
        && matches!(
            root.get("objective")
                .and_then(|objective| objective.get("profile"))
                .map(|node| node.node()),
            Some(filament_canonical::Node::String(CYCLIC_MDP_REWARD_PROFILE))
        );
    for member in ["values", "ranking"] {
        let Some(filament_canonical::Node::Array(rows)) = root.get(member).map(|node| node.node())
        else {
            return Err(ProbabilityDocumentError::MalformedMember(member));
        };
        for row in rows {
            super::super::reward::visit(cancel, meter)?;
            let shape = matches!(row.node(), filament_canonical::Node::Object(fields) if fields.clone().count() == 2)
                && row.get("state").is_some();
            let payload = if member == "values" {
                row.get("value").is_some_and(|value| {
                    let rational = matches!(value.node(), filament_canonical::Node::Object(fields) if fields.clone().count() == 2)
                        && value.get("numerator").is_some()
                        && value.get("denominator").is_some();
                    let positive_infinity = allows_positive_infinity
                        && matches!(value.node(), filament_canonical::Node::Object(fields) if fields.clone().count() == 1)
                        && matches!(
                            value.get("positive_infinity").map(|node| node.node()),
                            Some(filament_canonical::Node::Bool(true))
                        );
                    rational || positive_infinity
                })
            } else {
                row.get("rank").is_some()
            };
            if !shape || !payload {
                return Err(ProbabilityDocumentError::MalformedMember(member));
            }
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[implements("FSpec-FR-412-AC-5")]
fn reward_subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
    control: &super::super::reward::RewardControl<'_>,
    expand: Option<&BTreeSet<ProbabilityProductKey>>,
) -> Result<
    (
        CheckerGraph,
        ProbabilityObjective,
        Bound,
        Option<super::super::reward::RewardGraph>,
    ),
    ProbabilityDocumentError,
> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, claim_facts(system), item, cancel)?;
    let ProbForm::ExpectedReward {
        bound,
        reward,
        until,
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !matches!(claim.scheduler(), ProbScheduler::Every)
        || !claim.fairness().is_empty()
        || fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
        || !matches!(
            TimedSystem::for_subject(system, &claim.subject()),
            Err(TimedSubjectRefusal::NoTimedModel { .. })
        )
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let bindings = claim_bindings(system, claim)?;
    let references = bindings
        .iter()
        .map(|binding| binding.reference.clone())
        .collect::<Vec<_>>();
    let (graph, _, reward) = super::super::reward::enumerate_bindings(
        system,
        claim,
        reward,
        until,
        &references,
        None,
        limits,
        cancel,
        identity,
        super::super::reward::RewardProfile::CyclicMdp,
        expand,
        meter,
        storage,
        control,
    )?;
    Ok((
        graph,
        claim_objective(&claim.scheduler(), bound),
        bound.clone(),
        Some(reward),
    ))
}

#[allow(clippy::type_complexity)]
#[implements("FSpec-FR-412-AC-5")]
fn subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cx: &mut Context<'_, '_>,
    capture: Option<&super::super::cyclic::CapturedStates>,
) -> Result<
    (
        CheckerGraph,
        ProbabilityObjective,
        Bound,
        Option<super::super::reward::RewardGraph>,
        Option<ProbabilityStateEvent>,
    ),
    ProbabilityDocumentError,
> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, claim_facts(system), item, cx.cancel)?;
    if cx.reward {
        cx.tick(CyclicMdpProbabilityPhase::OriginalAdmission)?;
        let found = if let Some(control) = cx.reward_control {
            reward_subject(
                system,
                claims,
                item,
                cx.limits,
                cx.cancel,
                cx.identity,
                &mut cx.meter,
                &mut cx.storage,
                control,
                cx.expanded.as_ref(),
            )
        } else {
            reward_subject(
                system,
                claims,
                item,
                cx.limits,
                cx.cancel,
                cx.identity,
                &mut cx.meter,
                &mut cx.storage,
                &super::super::reward::RewardControl::new(cx.cancel),
                cx.expanded.as_ref(),
            )
        };
        return found
            .map(|(graph, objective, bound, reward)| (graph, objective, bound, reward, None));
    }
    if super::super::cyclic_state::is_claim(claim) {
        let binding = claim_binding(system, claim)?;
        let reference = binding.as_ref().map(|bound| &bound.reference);
        let workload = claim_workload(system, claim)?;
        let observe = std::cell::RefCell::new(&mut cx.observe);
        let found = super::super::cyclic_state::certificate_graph(
            system,
            claim,
            super::super::cyclic_state::Profile::Mdp,
            reference,
            workload,
            cx.limits,
            cx.cancel,
            cx.identity,
            &mut cx.meter,
            &mut cx.storage,
            &mut |stage| {
                if let Some(observe) = observe.borrow_mut().as_mut() {
                    observe(match stage {
                        super::super::cyclic_state::Stage::Original => {
                            CyclicMdpProbabilityPhase::OriginalAdmission
                        }
                        super::super::cyclic_state::Stage::Classification => {
                            CyclicMdpProbabilityPhase::Classification
                        }
                        super::super::cyclic_state::Stage::Components => {
                            CyclicMdpProbabilityPhase::Components
                        }
                        super::super::cyclic_state::Stage::Certificate => {
                            CyclicMdpProbabilityPhase::CertificateGraph
                        }
                    });
                }
                Ok(())
            },
        )?;
        let violated = super::super::cyclic_state::violated_bound(
            &found.bound,
            cx.limits,
            cx.cancel,
            &mut cx.meter,
        )?;
        return Ok((
            found.graph,
            found.objective,
            violated,
            None,
            Some(found.event),
        ));
    }
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(predicate),
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !matches!(claim.scheduler(), ProbScheduler::Every)
        || !claim.fairness().is_empty() && !cx.fair_mdp
        || fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            != Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace)
        || !matches!(
            TimedSystem::for_subject(system, &claim.subject()),
            Err(TimedSubjectRefusal::NoTimedModel { .. })
        )
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let (Bound::AtLeast(threshold) | Bound::AtMost(threshold)) = bound;
    if *threshold <= rational(0) || *threshold >= rational(1) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let binding = claim_binding(system, claim)?;
    let reference = binding.as_ref().map(|bound| &bound.reference);
    cx.tick(CyclicMdpProbabilityPhase::OriginalAdmission)?;
    let original = super::super::cyclic::enumerate_graph_expanding(
        system,
        None::<&filament_checked::model::probabilistic::CheckedPredicate>,
        reference,
        None,
        cx.limits,
        cx.cancel,
        cx.identity,
        &mut cx.meter,
        &mut cx.storage,
        false,
        cx.expanded.is_some(),
        None,
        cx.expanded.as_ref(),
    )?;
    for state in original.states.values() {
        for choice in &state.choices {
            let mut mass = rational(0);
            for edge in choice {
                cx.tick(CyclicMdpProbabilityPhase::OriginalAdmission)?;
                if edge.probability < rational(0) {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                check_scalar(&edge.probability, cx.limits)?;
                mass = arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
                    &mut cx.meter,
                    cx.cancel,
                )?;
                check_scalar(&mass, cx.limits)?;
            }
            if mass != rational(1) {
                return Err(ProbabilityDocumentError::Malformed);
            }
        }
    }
    drop(original);
    cx.tick(CyclicMdpProbabilityPhase::StoppedGraph)?;
    let graph = super::super::cyclic::enumerate_graph_expanding(
        system,
        Some(predicate),
        reference,
        None,
        cx.limits,
        cx.cancel,
        cx.identity,
        &mut cx.meter,
        &mut cx.storage,
        true,
        true,
        capture,
        cx.expanded.as_ref(),
    )?;
    Ok((
        graph,
        claim_objective(&claim.scheduler(), bound),
        bound.clone(),
        None,
        None,
    ))
}

type Values = BTreeMap<ProbabilityProductKey, Rational>;
type Sums = BTreeMap<ProbabilityProductKey, Vec<Rational>>;

fn rows(
    graph: &CheckerGraph,
    certificate: &ExactProbabilityCertificate,
    cx: &mut Context<'_, '_>,
    allow_partial: bool,
) -> Result<CertificateValues, ProbabilityDocumentError> {
    for row in &certificate.values {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        cx.reserve(
            std::mem::size_of::<(ProbabilityProductKey, Rational)>()
                .saturating_add(row.state.as_bytes().len())
                .saturating_add(
                    usize::try_from(
                        row.value
                            .numerator()
                            .magnitude_bits()
                            .saturating_add(row.value.denominator().magnitude_bits())
                            .div_ceil(8),
                    )
                    .unwrap_or(usize::MAX),
                ),
        )?;
        check_scalar(&row.value, cx.limits)?;
        if row.value < rational(0) || !cx.reward && row.value > rational(1) {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    Ok(certificate_values(
        graph,
        certificate,
        cx.cancel,
        allow_partial,
    )?)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ExtendedRewardValue {
    Finite(Rational),
    PositiveInfinity,
}

fn extended_reward_cmp(
    left: &ExtendedRewardValue,
    right: &ExtendedRewardValue,
) -> std::cmp::Ordering {
    match (left, right) {
        (ExtendedRewardValue::Finite(left), ExtendedRewardValue::Finite(right)) => left.cmp(right),
        (ExtendedRewardValue::Finite(_), ExtendedRewardValue::PositiveInfinity) => {
            std::cmp::Ordering::Less
        }
        (ExtendedRewardValue::PositiveInfinity, ExtendedRewardValue::Finite(_)) => {
            std::cmp::Ordering::Greater
        }
        (ExtendedRewardValue::PositiveInfinity, ExtendedRewardValue::PositiveInfinity) => {
            std::cmp::Ordering::Equal
        }
    }
}

/// Recompute the states whose expected total reward is infinite, using only
/// the independently enumerated product graph and the checked objective.
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
fn expected_reward_infinite_states(
    graph: &CheckerGraph,
    objective: ProbabilityObjective,
    reward: &super::super::reward::RewardGraph,
    cx: &mut Context<'_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, ProbabilityDocumentError> {
    let targets = graph
        .states
        .iter()
        .filter_map(|(key, state)| (state.terminal == Some(true)).then_some(key.clone()))
        .collect::<BTreeSet<_>>();
    match objective {
        ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => {
            // A minimum can stay forever at no cost, or reach a target with
            // probability one. First find the greatest set in which each
            // state has a closed zero-cost action; this includes zero-cost
            // end components and dead ends. Then compute the almost-sure
            // attractor of targets and those safe recurrent states.
            let zero = rational(0);
            let mut zero_cost_closed = graph
                .states
                .keys()
                .filter(|key| !targets.contains(*key))
                .cloned()
                .collect::<BTreeSet<_>>();
            loop {
                let mut changed = false;
                for (key, state) in &graph.states {
                    cx.tick(CyclicMdpProbabilityPhase::Rows)?;
                    if targets.contains(key) || !zero_cost_closed.contains(key) {
                        continue;
                    }
                    let has_closed_zero_cost_choice = if state.choices.is_empty() {
                        true
                    } else {
                        state
                            .choices
                            .iter()
                            .enumerate()
                            .any(|(choice_index, choice)| {
                                let Some(costs) = reward
                                    .costs
                                    .get(key)
                                    .and_then(|choices| choices.get(choice_index))
                                else {
                                    return false;
                                };
                                costs.len() == choice.len()
                                    && choice.iter().enumerate().all(|(edge_index, edge)| {
                                        edge.probability == zero
                                            || costs[edge_index] == zero
                                                && zero_cost_closed.contains(&edge.target)
                                    })
                            })
                    };
                    if !has_closed_zero_cost_choice {
                        zero_cost_closed.remove(key);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            let mut region = graph.states.keys().cloned().collect::<BTreeSet<_>>();
            loop {
                let mut attractor = targets
                    .union(&zero_cost_closed)
                    .filter(|key| region.contains(*key))
                    .cloned()
                    .collect::<BTreeSet<_>>();
                loop {
                    let mut changed = false;
                    for (key, state) in &graph.states {
                        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
                        if !region.contains(key) || attractor.contains(key) {
                            continue;
                        }
                        if state.choices.iter().any(|choice| {
                            !choice.is_empty()
                                && choice.iter().all(|edge| region.contains(&edge.target))
                                && choice.iter().any(|edge| attractor.contains(&edge.target))
                        }) {
                            attractor.insert(key.clone());
                            changed = true;
                        }
                    }
                    if !changed {
                        break;
                    }
                }
                if attractor == region {
                    break;
                }
                region = attractor;
            }
            Ok(graph
                .states
                .keys()
                .filter(|key| !region.contains(*key))
                .cloned()
                .collect())
        }
        ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum => {
            // A maximum is infinite only if it can reach a selectable end
            // component that earns positive reward recurrently. Closed
            // zero-reward loops alone have finite total reward.
            let non_targets = graph
                .states
                .keys()
                .filter(|key| !targets.contains(*key))
                .cloned()
                .collect::<Vec<_>>();
            let indices = non_targets
                .iter()
                .enumerate()
                .map(|(index, key)| (key.clone(), index))
                .collect::<BTreeMap<_, _>>();
            let mut actions = Vec::with_capacity(non_targets.len());
            for key in &non_targets {
                let state = &graph.states[key];
                let mut state_actions = Vec::with_capacity(state.choices.len());
                for choice in &state.choices {
                    cx.tick(CyclicMdpProbabilityPhase::Rows)?;
                    let positive_edges = choice
                        .iter()
                        .filter(|edge| edge.probability > rational(0))
                        .collect::<Vec<_>>();
                    let successors = positive_edges
                        .iter()
                        .filter_map(|edge| indices.get(&edge.target).copied())
                        .collect::<Vec<_>>();
                    if !positive_edges.is_empty() && successors.len() == positive_edges.len() {
                        state_actions.push(successors);
                    }
                }
                actions.push(state_actions);
            }
            let components = super::long_run::reconstructed_end_components(&actions, &mut || {
                cx.tick(CyclicMdpProbabilityPhase::Rows)
            })?;
            let mut infinite = BTreeSet::new();
            for component in components {
                let members = component
                    .iter()
                    .filter_map(|index| non_targets.get(*index))
                    .cloned()
                    .collect::<BTreeSet<_>>();
                let earns_positive_reward = members.iter().any(|key| {
                    let state = &graph.states[key];
                    state
                        .choices
                        .iter()
                        .enumerate()
                        .any(|(choice_index, choice)| {
                            let Some(costs) = reward
                                .costs
                                .get(key)
                                .and_then(|choices| choices.get(choice_index))
                            else {
                                return false;
                            };
                            costs.len() == choice.len()
                                && choice.iter().enumerate().any(|(edge_index, edge)| {
                                    edge.probability > rational(0)
                                        && costs[edge_index] > rational(0)
                                        && members.contains(&edge.target)
                                })
                                && choice.iter().all(|edge| {
                                    edge.probability == rational(0)
                                        || members.contains(&edge.target)
                                })
                        })
                });
                if earns_positive_reward {
                    infinite.extend(members);
                }
            }
            loop {
                let mut changed = false;
                for (key, state) in &graph.states {
                    cx.tick(CyclicMdpProbabilityPhase::Rows)?;
                    if infinite.contains(key) || targets.contains(key) {
                        continue;
                    }
                    if state.choices.iter().any(|choice| {
                        choice.iter().any(|edge| {
                            edge.probability > rational(0) && infinite.contains(&edge.target)
                        })
                    }) {
                        infinite.insert(key.clone());
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            Ok(infinite)
        }
        ProbabilityObjective::Workload => {
            let mut finite = targets;
            loop {
                let mut changed = false;
                for (key, state) in &graph.states {
                    cx.tick(CyclicMdpProbabilityPhase::Rows)?;
                    if finite.contains(key) {
                        continue;
                    }
                    if state.choices.len() == 1
                        && state.choices[0].iter().all(|edge| {
                            edge.probability == rational(0) || finite.contains(&edge.target)
                        })
                    {
                        finite.insert(key.clone());
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            Ok(graph
                .states
                .keys()
                .filter(|key| !finite.contains(*key))
                .cloned()
                .collect())
        }
    }
}

struct ExpectedRewardInput<'a, 'limits, 'control> {
    graph: &'a CheckerGraph,
    objective: ProbabilityObjective,
    bound: &'a Bound,
    reward: &'a super::super::reward::RewardGraph,
    finite_rows: &'a [ExactProbabilityValue],
    infinity_rows: &'a [ProbabilityProductKey],
    ranking_rows: &'a [(ProbabilityProductKey, u64)],
    bytes: &'a [u8],
    cx: &'a mut Context<'limits, 'control>,
}

#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
fn check_expected_reward_exact(
    input: ExpectedRewardInput<'_, '_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let ExpectedRewardInput {
        graph,
        objective,
        bound,
        reward,
        finite_rows,
        infinity_rows,
        ranking_rows,
        bytes,
        cx,
    } = input;
    let infinite = expected_reward_infinite_states(graph, objective, reward, cx)?;
    let markers = infinity_rows.iter().cloned().collect::<BTreeSet<_>>();
    let mut ranks = BTreeMap::new();
    for (key, rank) in ranking_rows {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        if !graph.states.contains_key(key) || ranks.insert(key.clone(), *rank).is_some() {
            return Ok(super::malformed_ranking());
        }
    }
    if ranks.len() != graph.states.len() {
        return Ok(super::malformed_ranking());
    }
    let mut values = BTreeMap::new();
    for row in finite_rows {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        let graph_contains = graph.states.contains_key(&row.state);
        let negative = row.value < rational(0);
        let duplicate = values.contains_key(&row.state);
        if !graph_contains || negative || duplicate {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        values.insert(row.state.clone(), row.value.clone());
        check_scalar(&row.value, cx.limits)?;
    }
    for key in graph.states.keys() {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        let derived_infinite = infinite.contains(key);
        if derived_infinite != markers.contains(key) {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
        if !derived_infinite && !values.contains_key(key) {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
    }
    if markers.iter().any(|key| !graph.states.contains_key(key))
        || values.len().saturating_add(markers.len()) != graph.states.len()
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }

    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
        if infinite.contains(key) {
            continue;
        }
        let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if state.terminal == Some(true) {
            if *rank != 0 {
                return Ok(rejected(
                    ProbabilityCertificateRule::RankBroken,
                    key.clone(),
                ));
            }
        } else if *rank == 0 || state.choices.is_empty() {
            return Ok(rejected(
                ProbabilityCertificateRule::RankBroken,
                key.clone(),
            ));
        }
        let offered = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let expected = if state.terminal == Some(true) {
            rational(0)
        } else {
            let mut selected: Option<ExtendedRewardValue> = None;
            let mut selected_progress = false;
            let mut every_choice_progresses = true;
            for (choice_index, choice) in state.choices.iter().enumerate() {
                let mut sum = rational(0);
                let mut infinite_sum = false;
                let mut progresses = false;
                for (edge_index, edge) in choice.iter().enumerate() {
                    cx.tick(CyclicMdpProbabilityPhase::Progress)?;
                    if edge.probability == rational(0) {
                        continue;
                    }
                    if infinite.contains(&edge.target) {
                        infinite_sum = true;
                        continue;
                    }
                    progresses |= ranks
                        .get(&edge.target)
                        .is_some_and(|successor| successor < rank);
                    let continuation = values
                        .get(&edge.target)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    let cost = reward
                        .costs
                        .get(key)
                        .and_then(|choices| choices.get(choice_index))
                        .and_then(|costs| costs.get(edge_index))
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    sum = arithmetic(
                        filament_exact::RationalArithmetic::Add(
                            &sum,
                            &edge.probability.mul(&cost.add(continuation)),
                        ),
                        &mut cx.meter,
                        cx.cancel,
                    )?;
                }
                let value = if infinite_sum {
                    ExtendedRewardValue::PositiveInfinity
                } else {
                    ExtendedRewardValue::Finite(sum)
                };
                every_choice_progresses &= progresses;
                match selected.as_ref() {
                    None => {
                        selected = Some(value);
                        selected_progress = progresses;
                    }
                    Some(previous) => {
                        let ordering = extended_reward_cmp(&value, previous);
                        let replace = match objective {
                            ProbabilityObjective::Minimum
                            | ProbabilityObjective::WorkloadMinimum => ordering.is_lt(),
                            ProbabilityObjective::Maximum
                            | ProbabilityObjective::WorkloadMaximum => ordering.is_gt(),
                            ProbabilityObjective::Workload if state.choices.len() == 1 => false,
                            ProbabilityObjective::Workload => {
                                return Err(ProbabilityDocumentError::Unsupported)
                            }
                        };
                        if replace {
                            selected = Some(value);
                            selected_progress = progresses;
                        } else if ordering.is_eq() {
                            selected_progress |= progresses;
                        }
                    }
                }
            }
            let selected = selected.ok_or(ProbabilityDocumentError::Malformed)?;
            let progress = match objective {
                ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => {
                    selected_progress
                }
                ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum => {
                    every_choice_progresses
                }
                ProbabilityObjective::Workload if state.choices.len() == 1 => selected_progress,
                ProbabilityObjective::Workload => {
                    return Err(ProbabilityDocumentError::Unsupported)
                }
            };
            if !progress {
                return Ok(rejected(
                    ProbabilityCertificateRule::RankBroken,
                    key.clone(),
                ));
            }
            match selected {
                ExtendedRewardValue::Finite(value) => value,
                ExtendedRewardValue::PositiveInfinity => {
                    return Ok(rejected(
                        ProbabilityCertificateRule::InequalityFails,
                        key.clone(),
                    ));
                }
            }
        };
        if offered != &expected {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }

    let mut selected_root: Option<(ProbabilityProductKey, ExtendedRewardValue)> = None;
    for root in &graph.initial_states {
        let value = if infinite.contains(root) {
            ExtendedRewardValue::PositiveInfinity
        } else {
            ExtendedRewardValue::Finite(
                values
                    .get(root)
                    .cloned()
                    .ok_or(ProbabilityDocumentError::Malformed)?,
            )
        };
        selected_root = Some(match selected_root {
            None => (root.clone(), value),
            Some((previous_root, previous)) => {
                let ordering = extended_reward_cmp(&value, &previous);
                let take = match objective {
                    ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => {
                        ordering.is_lt()
                    }
                    ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum => {
                        ordering.is_gt()
                    }
                    ProbabilityObjective::Workload => match bound {
                        Bound::AtLeast(_) => ordering.is_lt(),
                        Bound::AtMost(_) => ordering.is_gt(),
                    },
                };
                if take {
                    (root.clone(), value)
                } else {
                    (previous_root, previous)
                }
            }
        });
    }
    let (root, selected) = selected_root.ok_or(ProbabilityDocumentError::Malformed)?;
    let meets = match (&selected, bound) {
        (ExtendedRewardValue::PositiveInfinity, Bound::AtLeast(_)) => true,
        (ExtendedRewardValue::PositiveInfinity, Bound::AtMost(_)) => false,
        (ExtendedRewardValue::Finite(value), Bound::AtLeast(threshold)) => value >= threshold,
        (ExtendedRewardValue::Finite(value), Bound::AtMost(threshold)) => value <= threshold,
    };
    if !meets {
        return Ok(rejected(ProbabilityCertificateRule::ThresholdMissed, root));
    }
    if matches!(selected, ExtendedRewardValue::PositiveInfinity) {
        return Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(
            ProbabilityValueFreeAcceptance {
                document: bytes.into(),
                side: match bound {
                    Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                    Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
                },
            },
        ));
    }
    let ExtendedRewardValue::Finite(_) = selected else {
        unreachable!()
    };
    let mut check = super::check_threshold_at(&root, &values, bound, true, cx.limits, cx.cancel)?;
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
        accepted.document = Some(bytes.into());
    }
    Ok(check)
}

fn sums(
    graph: &CheckerGraph,
    values: &Values,
    reward: Option<&super::super::reward::RewardGraph>,
    cx: &mut Context<'_, '_>,
) -> Result<Sums, ProbabilityDocumentError> {
    let mut sums = BTreeMap::new();
    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
        cx.reserve(
            std::mem::size_of::<(ProbabilityProductKey, Vec<Rational>)>()
                .saturating_add(key.as_bytes().len())
                .saturating_add(
                    state
                        .choices
                        .len()
                        .saturating_mul(std::mem::size_of::<Rational>()),
                ),
        )?;
        let mut actions = Vec::new();
        actions
            .try_reserve_exact(state.choices.len())
            .map_err(|_| {
                ProbabilityDocumentError::KeyEncoding(
                    fsl_eval::simulation::EncodingRefusal::Allocation {
                        requested: state
                            .choices
                            .len()
                            .saturating_mul(std::mem::size_of::<Rational>()),
                    },
                )
            })?;
        for (index, choice) in state.choices.iter().enumerate() {
            cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
            let sum = action_sum(
                key,
                index,
                choice,
                values,
                reward,
                cx.limits,
                cx.cancel,
                &mut cx.meter,
                &super::super::reward::RewardControl::new(cx.cancel),
            )?;
            cx.reserve(
                usize::try_from(
                    sum.numerator()
                        .magnitude_bits()
                        .saturating_add(sum.denominator().magnitude_bits())
                        .div_ceil(8),
                )
                .unwrap_or(usize::MAX),
            )?;
            actions.push(sum);
        }
        sums.insert(key.clone(), actions);
    }
    Ok(sums)
}

fn equality_failure(
    graph: &CheckerGraph,
    values: &Values,
    sums: &Sums,
    objective: ProbabilityObjective,
    cx: &mut Context<'_, '_>,
) -> Result<Option<ProbabilityProductKey>, ProbabilityDocumentError> {
    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if cx.fair_mdp
            && cx.bound_side == Some(SubsystemBoundKind::Lower)
            && state.terminal.is_none()
        {
            for choice in sums.get(key).ok_or(ProbabilityDocumentError::Malformed)? {
                if value > choice {
                    return Ok(Some(key.clone()));
                }
            }
            continue;
        }
        let expected = match state.terminal {
            Some(_) if cx.reward => rational(0),
            Some(target) => rational(i64::from(target)),
            None => {
                let choices = sums.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
                let mut expected: Option<Rational> = None;
                for choice in choices {
                    cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
                    expected = Some(match expected {
                        None => choice.clone(),
                        Some(previous) => match objective {
                            ProbabilityObjective::Minimum => previous.min(choice.clone()),
                            ProbabilityObjective::Maximum => previous.max(choice.clone()),
                            ProbabilityObjective::Workload
                            | ProbabilityObjective::WorkloadMinimum
                            | ProbabilityObjective::WorkloadMaximum => {
                                return Err(ProbabilityDocumentError::Unsupported);
                            }
                        },
                    });
                }
                expected.ok_or(ProbabilityDocumentError::Unsupported)?
            }
        };
        if *value != expected {
            return Ok(Some(key.clone()));
        }
    }
    Ok(None)
}

#[cfg(test)]
fn progress_failure(
    graph: &CheckerGraph,
    values: &Values,
    sums: &Sums,
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    objective: ProbabilityObjective,
    cx: &mut Context<'_, '_>,
) -> Result<Option<(ProbabilityCertificateRule, ProbabilityProductKey)>, ProbabilityDocumentError> {
    progress_failure_with_fair_zero(
        graph,
        values,
        sums,
        ranks,
        objective,
        FairProgress {
            zero: None,
            selected_policy: None,
        },
        cx,
    )
}

fn progress_failure_with_fair_zero(
    graph: &CheckerGraph,
    values: &Values,
    sums: &Sums,
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    objective: ProbabilityObjective,
    fair: FairProgress<'_>,
    cx: &mut Context<'_, '_>,
) -> Result<Option<(ProbabilityCertificateRule, ProbabilityProductKey)>, ProbabilityDocumentError> {
    for (key, state) in &graph.states {
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        cx.tick(CyclicMdpProbabilityPhase::Progress)?;
        let certified_zero = !cx.reward
            && *value == rational(0)
            && (!cx.fair_mdp
                || objective == ProbabilityObjective::Maximum
                || fair.zero.is_some_and(|states| states.contains(key)));
        if state.terminal == Some(true) || certified_zero {
            if *rank != 0 {
                return Ok(Some((ProbabilityCertificateRule::RankBroken, key.clone())));
            }
            if state.terminal.is_none() && *value == rational(0) {
                cx.tick(CyclicMdpProbabilityPhase::ZeroSupport)?;
                let mut closed = false;
                for choice in &state.choices {
                    let mut zero_support = true;
                    for edge in choice {
                        cx.tick(CyclicMdpProbabilityPhase::ZeroSupport)?;
                        if edge.probability > rational(0)
                            && values.get(&edge.target) != Some(&rational(0))
                        {
                            zero_support = false;
                        }
                    }
                    match objective {
                        ProbabilityObjective::Minimum => closed |= zero_support,
                        ProbabilityObjective::Maximum if !zero_support => {
                            return Ok(Some((
                                ProbabilityCertificateRule::InequalityFails,
                                key.clone(),
                            )));
                        }
                        ProbabilityObjective::Maximum => closed = true,
                        ProbabilityObjective::Workload
                        | ProbabilityObjective::WorkloadMinimum
                        | ProbabilityObjective::WorkloadMaximum => {
                            return Err(ProbabilityDocumentError::Unsupported);
                        }
                    }
                }
                if !closed {
                    return Ok(Some((
                        ProbabilityCertificateRule::InequalityFails,
                        key.clone(),
                    )));
                }
            }
            continue;
        }
        if state.terminal == Some(false) || *rank == 0 {
            return Ok(Some((ProbabilityCertificateRule::RankBroken, key.clone())));
        }
        let action_sums = sums.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let mut any = false;
        let mut all = true;
        for (index, choice) in state.choices.iter().enumerate() {
            if fair
                .selected_policy
                .and_then(|policy| policy.get(key))
                .is_some_and(|selected| *selected != index)
            {
                continue;
            }
            let mut lower = false;
            for edge in choice {
                cx.tick(CyclicMdpProbabilityPhase::Progress)?;
                if edge.probability > rational(0)
                    && ranks.get(&edge.target).is_some_and(|next| next < rank)
                {
                    lower = true;
                }
            }
            all &= lower;
            if action_sums.get(index) == Some(value) {
                any |= lower;
            }
        }
        let progress = if let Some(policy) = fair.selected_policy.filter(|_| cx.fair_mdp) {
            let progresses = |index: usize| {
                state.choices.get(index).is_some_and(|choice| {
                    choice.iter().any(|edge| {
                        edge.probability > rational(0)
                            && ranks.get(&edge.target).is_some_and(|next| next < rank)
                    })
                })
            };
            // The action must be tight, listed or not. A minimum equation
            // gives `sum >= value`, so `<=` is tight there; a maximum one
            // gives `sum <= value`, so only equality is.
            let tight = |index: usize| {
                action_sums.get(index).is_some_and(|sum| {
                    if objective == ProbabilityObjective::Maximum {
                        sum == value
                    } else {
                        sum <= value
                    }
                })
            };
            if let Some(index) = policy.get(key) {
                tight(*index) && progresses(*index)
            } else {
                (0..state.choices.len()).any(|index| tight(index) && progresses(index))
            }
        } else {
            match objective {
                ProbabilityObjective::Minimum if cx.reward => any,
                ProbabilityObjective::Minimum if cx.fair_mdp => any,
                ProbabilityObjective::Maximum if cx.reward => all && !state.choices.is_empty(),
                ProbabilityObjective::Minimum => all && !state.choices.is_empty(),
                ProbabilityObjective::Maximum => any,
                ProbabilityObjective::Workload
                | ProbabilityObjective::WorkloadMinimum
                | ProbabilityObjective::WorkloadMaximum => {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
            }
        };
        if !progress {
            return Ok(Some((ProbabilityCertificateRule::RankBroken, key.clone())));
        }
    }
    Ok(None)
}

#[cfg(test)]
fn derive_ranks(
    graph: &CheckerGraph,
    values: &Values,
    sums: &Sums,
    objective: ProbabilityObjective,
    cx: &mut Context<'_, '_>,
) -> Result<BTreeMap<ProbabilityProductKey, u64>, ProbabilityDocumentError> {
    derive_ranks_with_fair_zero(graph, values, sums, objective, None, cx)
}

#[cfg(test)]
fn derive_ranks_with_fair_zero(
    graph: &CheckerGraph,
    values: &Values,
    sums: &Sums,
    objective: ProbabilityObjective,
    fair_zero: Option<&BTreeSet<ProbabilityProductKey>>,
    cx: &mut Context<'_, '_>,
) -> Result<BTreeMap<ProbabilityProductKey, u64>, ProbabilityDocumentError> {
    let mut ranks = BTreeMap::new();
    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::Ranks)?;
        if state.terminal == Some(true)
            || !cx.reward
                && values.get(key) == Some(&rational(0))
                && (!cx.fair_mdp
                    || objective == ProbabilityObjective::Maximum
                    || fair_zero.is_some_and(|states| states.contains(key)))
        {
            cx.reserve(std::mem::size_of::<(ProbabilityProductKey, u64)>() + key.as_bytes().len())?;
            ranks.insert(key.clone(), 0);
        }
    }
    while ranks.len() < graph.states.len() {
        let mut changed = false;
        for (key, state) in &graph.states {
            cx.tick(CyclicMdpProbabilityPhase::Ranks)?;
            if ranks.contains_key(key) {
                continue;
            }
            let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let action_sums = sums.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let mut candidate = None;
            let mut all = !state.choices.is_empty();
            for (index, choice) in state.choices.iter().enumerate() {
                let mut lower = None;
                for edge in choice {
                    cx.tick(CyclicMdpProbabilityPhase::Ranks)?;
                    if edge.probability > rational(0) {
                        if let Some(rank) = ranks.get(&edge.target) {
                            lower = Some(lower.map_or(*rank, |previous: u64| previous.min(*rank)));
                        }
                    }
                }
                match objective {
                    _ if (objective == ProbabilityObjective::Minimum
                        && !cx.reward
                        && !cx.fair_mdp)
                        || (objective == ProbabilityObjective::Maximum && cx.reward) =>
                    {
                        match lower {
                            Some(rank) => {
                                candidate =
                                    Some(candidate.map_or(rank, |previous: u64| previous.max(rank)))
                            }
                            None => all = false,
                        }
                    }
                    ProbabilityObjective::Minimum | ProbabilityObjective::Maximum
                        if action_sums.get(index) == Some(value) =>
                    {
                        if let Some(rank) = lower {
                            candidate =
                                Some(candidate.map_or(rank, |previous: u64| previous.min(rank)));
                        }
                    }
                    ProbabilityObjective::Minimum | ProbabilityObjective::Maximum => {}
                    ProbabilityObjective::Workload
                    | ProbabilityObjective::WorkloadMinimum
                    | ProbabilityObjective::WorkloadMaximum => {
                        return Err(ProbabilityDocumentError::Unsupported);
                    }
                }
            }
            let universal =
                (objective == ProbabilityObjective::Minimum && !cx.reward && !cx.fair_mdp)
                    || (objective == ProbabilityObjective::Maximum && cx.reward);
            if (!universal || all) && candidate.is_some() {
                let rank = candidate
                    .ok_or(ProbabilityDocumentError::Malformed)?
                    .checked_add(1)
                    .filter(|rank| *rank <= MAX_COUNT)
                    .ok_or(exceeded(
                        ProbabilityDocumentLimit::Rank,
                        MAX_COUNT,
                        u64::MAX,
                    ))?;
                cx.reserve(
                    std::mem::size_of::<(ProbabilityProductKey, u64)>() + key.as_bytes().len(),
                )?;
                ranks.insert(key.clone(), rank);
                changed = true;
            }
        }
        if !changed {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    Ok(ranks)
}

fn admitted_vector<T>(
    count: usize,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<T>, ProbabilityDocumentError> {
    let requested = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    cx.reserve(requested)?;
    let mut result = Vec::new();
    result.try_reserve_exact(count).map_err(|_| {
        ProbabilityDocumentError::KeyEncoding(fsl_eval::simulation::EncodingRefusal::Allocation {
            requested,
        })
    })?;
    Ok(result)
}

#[cfg(feature = "test-support")]
pub(super) fn check<'a>(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    observe: Option<&'a mut dyn FnMut(CyclicMdpProbabilityPhase)>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check_with_context(
        system,
        claims,
        item,
        bytes,
        Offer::exact(),
        Context::new(limits, cancel, observe),
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-30")]
pub(super) fn check_with_reward_control<'a, 'control>(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    offer: Offer<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    control: &'a super::super::reward::RewardControl<'control>,
    work: Option<&'a filament_exact::WorkScope>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let mut cx = Context::new(limits, cancel, None);
    cx.meter = limits.accounting_meter_in_scope(cancel, work);
    cx.work = work;
    cx.reward_control = Some(control);
    check_with_context(system, claims, item, bytes, offer, cx)
}

#[implements("FR-203-AC-30")]
pub(super) fn check_with_value_bound_control<'a, 'control>(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    offer: Offer<'_>,
    control: ValueBoundControl<'a, 'control>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let mut cx = Context::new(control.limits, control.cancel, None);
    cx.meter = control
        .limits
        .accounting_meter_in_scope(control.cancel, control.work);
    cx.work = control.work;
    cx.reward_control = Some(control.reward);
    cx.bound_side = offer.side;
    check_with_context(system, claims, item, bytes, offer, cx)
}

#[implements("FR-1042-AC-19")]
#[implements("FR-201-AC-3")]
#[implements("FSpec-FR-412-AC-5", "FR-201-AC-67")]
fn check_with_context(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    offer: Offer<'_>,
    mut cx: Context<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let limits = cx.limits;
    let cancel = cx.cancel;
    let fair_mdp = matches!(
        profile_dispatch(bytes, limits, cancel)?,
        ProfileDispatch::FairMdp
    );
    let fair_lower_bound = fair_mdp && cx.bound_side == Some(SubsystemBoundKind::Lower);
    cx.fair_mdp = fair_mdp;
    let mut fairness_records = Vec::new();
    let mut positive_infinity_values = Vec::new();
    let document = match read_document_profile(
        bytes,
        limits,
        cancel,
        &mut cx.meter,
        !fair_mdp,
        Some(&mut fairness_records),
        &mut cx.storage,
        Some(&mut positive_infinity_values),
    ) {
        Ok(document) => document,
        Err(error) => return document_admission_error(error),
    };
    if &document.identity != item {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    if fair_mdp {
        let claim = bind_claim(claims, claim_facts(system), item, cancel)?;
        let expected = super::fairness::checked(
            system,
            claim,
            limits,
            cancel,
            &mut cx.meter,
            &mut cx.storage,
        )?;
        if !super::fairness::same(
            &expected,
            &fairness_records,
            limits,
            cancel,
            &mut cx.meter,
            &mut cx.storage,
        )? {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
    } else if !fairness_records.is_empty() {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    cx.reward = document.reward.is_some();
    let before_named = cx.storage;
    if offer.side == Some(SubsystemBoundKind::Lower) && offer.role == CertificateRole::Claim {
        if document.values.len() > cx.limits.states {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                bound: u64::try_from(cx.limits.states).unwrap_or(u64::MAX),
                actual: u64::try_from(document.values.len()).unwrap_or(u64::MAX),
            });
        }
        let mut expanded = BTreeSet::new();
        for row in &document.values {
            cx.tick(CyclicMdpProbabilityPhase::Rows)?;
            cx.reserve(std::mem::size_of::<ProbabilityProductKey>() + row.state.as_bytes().len())?;
            expanded.insert(row.state.clone());
        }
        cx.expanded = Some(expanded);
    }
    if cx.reward
        != matches!(
            bind_claim(claims, claim_facts(system), item, cx.cancel)?.form(),
            ProbForm::ExpectedReward { .. }
        )
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    // A bound document resolves its existential choices by their transition
    // identities, so it keeps the model state of every key it rebuilds.
    let captured = offer
        .side
        .map(|_| super::super::cyclic::CapturedStates::default());
    let first = subject(system, claims, item, &mut cx, captured.as_ref())?;
    let mut target_match = targets_match(&first.0, &document.targets, &mut cx)?;
    let mut found = Some(first);
    // A reward `lower` whose targets the named states do not reach is checked
    // over its whole product when that fits `max_states`, an omitted successor
    // taking the base's least value 0 (FR-1042-AC-19).
    if !target_match && cx.reward && cx.expanded.take().is_some() {
        // The named graph is dropped before the whole product is built, so the
        // restored working storage count matches what is held. The work meter
        // only accumulates, and the work the named attempt spent stays
        // charged. The reward route captures no model states, so nothing else
        // is charged twice.
        drop(found.take());
        cx.storage = before_named;
        match subject(system, claims, item, &mut cx, captured.as_ref()) {
            Ok(whole) => {
                target_match = targets_match(&whole.0, &document.targets, &mut cx)?;
                found = Some(whole);
            }
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::States,
                ..
            }) => return Err(ProbabilityDocumentError::ObjectiveMismatch),
            Err(error) => return Err(error),
        }
    }
    let (graph, objective, bound, reward, event) =
        found.ok_or(ProbabilityDocumentError::Malformed)?;
    if document.optimization != objective
        || document.event != event
        || !target_match
        || document.reward.as_ref() != reward.as_ref().map(|reward| &reward.objective)
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if cx.reward && offer.side.is_none() {
        let Some(reward) = reward.as_ref() else {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        };
        return check_expected_reward_exact(ExpectedRewardInput {
            graph: &graph,
            objective,
            bound: &bound,
            reward,
            finite_rows: &document.values,
            infinity_rows: &positive_infinity_values,
            ranking_rows: &document.ranking,
            bytes,
            cx: &mut cx,
        });
    }
    if let (Some(side), Some(captured)) = (offer.side, captured) {
        // FR-1042 value bounds currently cover cyclic reward only on a
        // structurally valid expected-reward subject; state-event bounds use
        // their separate profile rules.
        if event.is_some() {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let relation = offer.relation();
        if relation.misplaced(&bound) {
            return Ok(misplaced_kind());
        }
        let allow_partial_lower = side == SubsystemBoundKind::Lower;
        let mut values = match rows(
            &graph,
            &ExactProbabilityCertificate {
                values: document.values,
            },
            &mut cx,
            allow_partial_lower,
        )? {
            CertificateValues::Complete(values) => values,
            CertificateValues::Partial { values, .. } if allow_partial_lower => values,
            CertificateValues::Partial { .. } => {
                return Err(ProbabilityDocumentError::MalformedMember("values"));
            }
            CertificateValues::Rejected(rejection) => {
                return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
            }
        };
        if side == SubsystemBoundKind::Lower {
            for key in graph.states.keys() {
                values.entry(key.clone()).or_insert_with(|| rational(0));
            }
        }
        let existential = matches!(
            (objective, side),
            (ProbabilityObjective::Minimum, SubsystemBoundKind::Upper)
                | (ProbabilityObjective::Maximum, SubsystemBoundKind::Lower)
        );
        let ranks = if fair_mdp && existential {
            match offered_ranks(&graph, document.ranking, &mut cx)? {
                Some(ranks) => ranks,
                None => return Ok(malformed_ranking()),
            }
        } else if fair_mdp {
            if !document.ranking.is_empty() {
                return Ok(malformed_ranking());
            }
            BTreeMap::new()
        } else if cx.reward {
            match side {
                SubsystemBoundKind::Lower => BTreeMap::new(),
                SubsystemBoundKind::Upper => {
                    match offered_ranks(&graph, document.ranking, &mut cx)? {
                        Some(ranks) => ranks,
                        None => return Ok(malformed_ranking()),
                    }
                }
            }
        } else {
            match side {
                SubsystemBoundKind::Lower => {
                    match offered_ranks(&graph, document.ranking, &mut cx)? {
                        Some(ranks) => ranks,
                        None => return Ok(malformed_ranking()),
                    }
                }
                SubsystemBoundKind::Upper => BTreeMap::new(),
            }
        };
        let hints = match offer.policy {
            None => BTreeMap::new(),
            Some(_) if !existential => {
                return document_admission_error(ProbabilityDocumentError::MalformedMember(
                    "policy",
                ));
            }
            Some(rows) => match hinted_choices(system, &graph, &captured, rows, &mut cx) {
                Ok(hints) => hints,
                Err(error) => return document_admission_error(error),
            },
        };
        let fair_zero = fair_minimum_zero_states(system, claims, item, &graph, objective, &mut cx)?;
        for key in fair_zero.iter().flatten() {
            if values.get(key) != Some(&rational(0)) {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
        }
        let action_sums = sums(&graph, &values, reward.as_ref(), &mut cx)?;
        let selected = match bound_failure(
            system,
            &graph,
            &captured,
            &values,
            &action_sums,
            &ranks,
            objective,
            side,
            &hints,
            fair_zero.as_ref(),
            &mut cx,
        )? {
            Ok(selected) => selected,
            Err((rule, key)) => return Ok(rejected(rule, key)),
        };
        let mut result = check_threshold(
            &graph,
            &values,
            &bound,
            relation.tests_threshold(),
            limits,
            cancel,
        )?;
        if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut result {
            accepted.policy = selected;
        }
        return Ok(result);
    }
    let values = match rows(
        &graph,
        &ExactProbabilityCertificate {
            values: document.values,
        },
        &mut cx,
        false,
    )? {
        CertificateValues::Complete(values) => values,
        CertificateValues::Partial { .. } => {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        CertificateValues::Rejected(rejection) => {
            return Ok(ExactProbabilityCertificateCheck::Rejected(rejection));
        }
    };
    let policy = policy_indices(document.policy.as_deref(), &graph)?;
    let mut ranks = BTreeMap::new();
    for (key, rank) in document.ranking {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        cx.reserve(std::mem::size_of::<(ProbabilityProductKey, u64)>() + key.as_bytes().len())?;
        if !graph.states.contains_key(&key) {
            return Ok(malformed_ranking());
        }
        ranks.insert(key, rank);
    }
    if fair_lower_bound {
        if !ranks.is_empty() {
            return Ok(malformed_ranking());
        }
    } else if ranks.len() != graph.states.len() {
        return Ok(malformed_ranking());
    }
    let fair_zero = fair_minimum_zero_states(system, claims, item, &graph, objective, &mut cx)?;
    for key in fair_zero.iter().flatten() {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        if values.get(key) != Some(&rational(0)) {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
    }
    let action_sums = sums(&graph, &values, reward.as_ref(), &mut cx)?;
    let fair_upper_bound = fair_mdp && cx.bound_side == Some(SubsystemBoundKind::Upper);
    if fair_mdp && cx.bound_side.is_none() {
        for (key, index) in &policy {
            let actual = action_sums
                .get(key)
                .and_then(|actions| actions.get(*index))
                .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?;
            if values.get(key) != Some(actual) {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
        }
    }
    if fair_upper_bound {
        if let Some(key) =
            fair_upper_bound_failure(&graph, &values, &action_sums, &policy, &mut cx)?
        {
            return Ok(rejected(ProbabilityCertificateRule::InequalityFails, key));
        }
    } else if let Some(key) = equality_failure(&graph, &values, &action_sums, objective, &mut cx)? {
        return Ok(rejected(ProbabilityCertificateRule::InequalityFails, key));
    }
    if !fair_lower_bound {
        if let Some((rule, key)) = progress_failure_with_fair_zero(
            &graph,
            &values,
            &action_sums,
            &ranks,
            objective,
            FairProgress {
                zero: fair_zero.as_ref(),
                selected_policy: if fair_upper_bound || (fair_mdp && !policy.is_empty()) {
                    Some(&policy)
                } else {
                    None
                },
            },
            &mut cx,
        )? {
            return Ok(rejected(rule, key));
        }
    }
    let mut result = check_threshold(&graph, &values, &bound, true, limits, cancel)?;
    if event.is_some() {
        let ProbForm::Reach { bound, .. } = &bind_claim(claims, claim_facts(system), item, cancel)?.form() else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        result = super::super::cyclic_state::claim_acceptance(
            result,
            bound,
            limits,
            cancel,
            &mut cx.meter,
        )?;
    }
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut result {
        accepted.document = Some(bytes.into());
    }
    Ok(result)
}

/// Whether the graph's terminal target states are exactly `targets`, in order.
fn targets_match(
    graph: &CheckerGraph,
    targets: &[ProbabilityProductKey],
    cx: &mut Context<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    let mut targets = targets.iter();
    let mut matched = true;
    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        if state.terminal == Some(true) && targets.next() != Some(key) {
            matched = false;
        }
    }
    Ok(matched && targets.next().is_none())
}

/// The offered `ranking` covers exactly the named states of a partial lower,
/// or the whole graph otherwise. Boundary ranks are zero internally.
#[implements("FSpec-FR-412-AC-5", "FR-1042-AC-8")]
fn offered_ranks(
    graph: &CheckerGraph,
    ranking: Vec<(ProbabilityProductKey, u64)>,
    cx: &mut Context<'_, '_>,
) -> Result<Option<BTreeMap<ProbabilityProductKey, u64>>, ProbabilityDocumentError> {
    let mut ranks = BTreeMap::new();
    for (key, rank) in ranking {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        cx.reserve(std::mem::size_of::<(ProbabilityProductKey, u64)>() + key.as_bytes().len())?;
        if !graph.states.contains_key(&key)
            || cx
                .expanded
                .as_ref()
                .is_some_and(|named| !named.contains(&key))
        {
            return Ok(None);
        }
        ranks.insert(key, rank);
    }
    let required = cx
        .expanded
        .as_ref()
        .map_or(graph.states.len(), BTreeSet::len);
    if ranks.len() != required {
        return Ok(None);
    }
    for key in graph.states.keys() {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        // Entry owns a transient key even when its named rank already exists.
        cx.reserve(
            std::mem::size_of::<ProbabilityProductKey>().saturating_add(key.as_bytes().len()),
        )?;
        if let std::collections::btree_map::Entry::Vacant(row) = ranks.entry(key.clone()) {
            cx.reserve(std::mem::size_of::<u64>())?;
            row.insert(0);
        }
    }
    Ok(Some(ranks))
}

/// The canonical schedule of each enabled action at the undecided `key`, in
/// the order of the rebuilt graph's choices there.
fn schedules_at(
    system: &ModelSystem<'_>,
    captured: &super::super::cyclic::CapturedStates,
    key: &ProbabilityProductKey,
    cx: &mut Context<'_, '_>,
) -> Result<Vec<crate::Schedule>, ProbabilityDocumentError> {
    let state = captured
        .borrow()
        .get(key)
        .cloned()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let mut admission = ProbabilityKeyAdmission::new(
        &mut cx.meter,
        &mut cx.storage,
        cx.limits.storage_bytes,
        cx.cancel,
    );
    let actions = system
        .actions_with_budget(&state, cx.identity, &mut admission, cx.cancel)
        .map_err(|error| admission.expansion_refusal(error))?
        .map_err(|_| {
            ProbabilityDocumentError::Build(Box::new(
                crate::ExactProbBuildIssue::UndecidedSuccessor,
            ))
        })?;
    let mut schedules = admitted_vector(actions.len(), cx)?;
    for action in &actions {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        schedules.push(
            crate::Schedule::of(system, &action.identity)
                .map_err(|_| ProbabilityDocumentError::Malformed)?,
        );
    }
    Ok(schedules)
}

/// Resolve each `policy` row to the index of the hinted action among the
/// rebuilt choices at its state, `None` when no enabled action there has that
/// identity. Rows must name undecided states in strictly ascending key order
/// and carry an FR-181 transition identity.
#[implements("FR-1042-AC-14")]
fn hinted_choices(
    system: &ModelSystem<'_>,
    graph: &CheckerGraph,
    captured: &super::super::cyclic::CapturedStates,
    rows: &[super::value_bounds::PolicyHint],
    cx: &mut Context<'_, '_>,
) -> Result<BTreeMap<ProbabilityProductKey, Option<usize>>, ProbabilityDocumentError> {
    let malformed = || ProbabilityDocumentError::MalformedMember("policy");
    let mut hints = BTreeMap::new();
    for row in rows {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        let key = decode_key(&row.state, cx.limits).map_err(|_| malformed())?;
        if hints.last_key_value().is_some_and(|(last, _)| *last >= key)
            || graph
                .states
                .get(&key)
                .is_none_or(|state| state.terminal.is_some())
        {
            return Err(malformed());
        }
        let hinted = crate::Schedule::read_transition(
            row.choice.as_bytes(),
            filament_canonical::Limits::new(cx.limits.bytes),
        )
        .map_err(|_| malformed())?;
        let schedules = schedules_at(system, captured, &key, cx)?;
        let index = schedules.iter().position(|schedule| *schedule == hinted);
        cx.reserve(
            std::mem::size_of::<(ProbabilityProductKey, Option<usize>)>() + key.as_bytes().len(),
        )?;
        hints.insert(key, index);
    }
    Ok(hints)
}

/// Which successors count as progress (FSpec FR-412).
#[derive(Clone, Copy, PartialEq, Eq)]
enum ProgressSuccessor {
    /// A `lower` bound's progress: a successor whose value is positive.
    Positive,
    /// A reward or fair-minimum `upper` bound's progress: any successor,
    /// since the ranking only shows the choice leaves every non-boundary
    /// state almost surely.
    Any,
}

/// Whether choice `index` at `key` reaches a successor of strictly smaller
/// rank with positive probability, positive-valued where `successor` asks
/// for it (FSpec FR-412 progress).
fn progresses(
    state: &CheckerState,
    index: usize,
    rank: u64,
    successor: ProgressSuccessor,
    values: &Values,
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    cx: &mut Context<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    let choice = state
        .choices
        .get(index)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    for edge in choice {
        cx.tick(CyclicMdpProbabilityPhase::Progress)?;
        if edge.probability > rational(0)
            && (successor == ProgressSuccessor::Any
                || values
                    .get(&edge.target)
                    .is_some_and(|value| *value > rational(0)))
            && ranks.get(&edge.target).is_some_and(|next| *next < rank)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// FR-1042's per-state conditions for a `lower` or `upper` document over a
/// cyclic MDP. Decided states carry their boundary value exactly. A
/// universal side (`lower` of a minimum, `upper` of a maximum) holds under
/// every action; an existential side holds under the hinted action, or under
/// the first action in canonical full-product-action order that satisfies
/// its inequality and the progress its side requires: at a positive `lower`
/// value, and for a fair-minimum `upper` at every state outside `U` below 1.
/// Returns the selected action at each existential state, or the first failing rule and
/// state in key order.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[implements("FSpec-FR-412-AC-5", "FR-1042-AC-4", "FR-1042-AC-22", "FR-1042-AC-35")]
fn bound_failure(
    system: &ModelSystem<'_>,
    graph: &CheckerGraph,
    captured: &super::super::cyclic::CapturedStates,
    values: &Values,
    sums: &Sums,
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    objective: ProbabilityObjective,
    side: SubsystemBoundKind,
    hints: &BTreeMap<ProbabilityProductKey, Option<usize>>,
    fair_zero: Option<&BTreeSet<ProbabilityProductKey>>,
    cx: &mut Context<'_, '_>,
) -> Result<
    Result<
        Vec<(ProbabilityProductKey, crate::ProductAction)>,
        (ProbabilityCertificateRule, ProbabilityProductKey),
    >,
    ProbabilityDocumentError,
> {
    if cx.reward && side == SubsystemBoundKind::Upper && !hints.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    let existential = match (objective, side) {
        (ProbabilityObjective::Minimum, SubsystemBoundKind::Upper)
        | (ProbabilityObjective::Maximum, SubsystemBoundKind::Lower) => true,
        (ProbabilityObjective::Minimum, SubsystemBoundKind::Lower)
        | (ProbabilityObjective::Maximum, SubsystemBoundKind::Upper) => false,
        (
            ProbabilityObjective::Workload
            | ProbabilityObjective::WorkloadMinimum
            | ProbabilityObjective::WorkloadMaximum,
            _,
        ) => return Err(ProbabilityDocumentError::Unsupported),
    } && !(cx.reward && side == SubsystemBoundKind::Upper);
    let fair_minimum_upper = cx.fair_mdp
        && objective == ProbabilityObjective::Minimum
        && side == SubsystemBoundKind::Upper;
    let successor = if cx.reward || fair_minimum_upper {
        ProgressSuccessor::Any
    } else {
        ProgressSuccessor::Positive
    };
    let mut selected = Vec::new();
    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
        if cx
            .expanded
            .as_ref()
            .is_some_and(|named| !named.contains(key))
        {
            continue;
        }
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if let Some(target) = state.terminal {
            let terminal_value = if cx.reward {
                rational(0)
            } else {
                rational(i64::from(target))
            };
            if *value != terminal_value {
                return Ok(Err((
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                )));
            }
            continue;
        }
        let in_fair_zero = fair_zero.is_some_and(|states| states.contains(key));
        if cx.fair_mdp && existential {
            let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            if !fair_minimum_upper && (*value == rational(0)) != (*rank == 0) {
                return Ok(Err((ProbabilityCertificateRule::RankBroken, key.clone())));
            }
            if in_fair_zero && *value != rational(0) {
                return Ok(Err((
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                )));
            }
        }
        let action_sums = sums.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if action_sums.is_empty() {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let inequality = |index: usize| -> Result<bool, ProbabilityDocumentError> {
            let sum = action_sums
                .get(index)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            Ok(match side {
                SubsystemBoundKind::Lower => value <= sum,
                SubsystemBoundKind::Upper => sum <= value,
            })
        };
        // A fair-minimum `upper` (FSpec FR-412 "Fair minimum") is sound when
        // its policy reaches `U`, the targets or a state of value 1 almost
        // surely: each has a fair continuation whose value is at most its
        // bound, and `Q_σ(y) <= y` carries that bound back along the policy.
        // So every other state, whatever its value, progresses to any
        // successor of smaller rank; a cycle that leads back to a positive
        // state is ranked through its exit, not through that state. Over a
        // fair maximum's `lower` progress proves termination outside the
        // non-target fair MEC, as for an ordinary lower. The ordinary bounded
        // profile uses progress only for lower documents.
        let needs_progress = if fair_minimum_upper {
            !in_fair_zero && *value < rational(1)
        } else if cx.fair_mdp {
            existential && *value > rational(0)
        } else {
            cx.reward && side == SubsystemBoundKind::Upper
                || !cx.reward && side == SubsystemBoundKind::Lower && *value > rational(0)
        };
        let rank = if needs_progress {
            *ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?
        } else {
            0
        };
        if !existential {
            for index in 0..action_sums.len() {
                if !inequality(index)? {
                    return Ok(Err((
                        ProbabilityCertificateRule::InequalityFails,
                        key.clone(),
                    )));
                }
                if needs_progress && !progresses(state, index, rank, successor, values, ranks, cx)?
                {
                    return Ok(Err((ProbabilityCertificateRule::RankBroken, key.clone())));
                }
            }
            continue;
        }
        let schedules = schedules_at(system, captured, key, cx)?;
        if schedules.len() != action_sums.len() {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let candidates = match hints.get(key) {
            Some(None) => {
                return Ok(Err((
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                )));
            }
            Some(Some(index)) => vec![*index],
            None => {
                let mut order: Vec<usize> = (0..schedules.len()).collect();
                order.sort_by(|left, right| schedules[*left].cmp(&schedules[*right]));
                order
            }
        };
        let mut satisfies_inequality = false;
        let mut choice = None;
        for index in candidates {
            if !inequality(index)? {
                continue;
            }
            satisfies_inequality = true;
            if !needs_progress || progresses(state, index, rank, successor, values, ranks, cx)? {
                choice = Some(index);
                break;
            }
        }
        let Some(index) = choice else {
            let rule = if satisfies_inequality {
                ProbabilityCertificateRule::RankBroken
            } else {
                ProbabilityCertificateRule::InequalityFails
            };
            return Ok(Err((rule, key.clone())));
        };
        let schedule = schedules
            .into_iter()
            .nth(index)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        cx.reserve(
            key.as_bytes()
                .len()
                .saturating_add(schedule.as_bytes().len())
                .saturating_add(std::mem::size_of::<(
                    ProbabilityProductKey,
                    crate::ProductAction,
                )>()),
        )?;
        selected.push((key.clone(), crate::ProductAction::Identity(schedule)));
    }
    Ok(Ok(selected))
}

fn policy_indices(
    rows: Option<&[(ProbabilityProductKey, Vec<u8>)]>,
    graph: &CheckerGraph,
) -> Result<BTreeMap<ProbabilityProductKey, usize>, ProbabilityDocumentError> {
    let mut selected = BTreeMap::new();
    for (state, choice) in rows.unwrap_or_default() {
        let actions = graph
            .actions_by_state
            .as_ref()
            .and_then(|actions| actions.get(state))
            .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?;
        let index = actions
            .iter()
            .position(|action| {
                action
                    .as_ref()
                    .is_some_and(|action| action.as_bytes() == choice)
            })
            .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?;
        if selected.insert(state.clone(), index).is_some() {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
    }
    Ok(selected)
}

fn fair_upper_bound_failure(
    graph: &CheckerGraph,
    values: &Values,
    sums: &Sums,
    policy: &BTreeMap<ProbabilityProductKey, usize>,
    cx: &mut Context<'_, '_>,
) -> Result<Option<ProbabilityProductKey>, ProbabilityDocumentError> {
    for (key, state) in &graph.states {
        if state.terminal.is_some() {
            continue;
        }
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let actions = sums.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let satisfying = |index: usize| actions.get(index).is_some_and(|sum| sum <= value);
        let valid = if let Some(index) = policy.get(key) {
            satisfying(*index)
        } else {
            (0..actions.len()).any(satisfying)
        };
        cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
        if !valid {
            return Ok(Some(key.clone()));
        }
    }
    Ok(None)
}

/// Observe real MDP action, closure and progress work without replacing cancellation.
#[cfg(feature = "test-support")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_cyclic_mdp_probability_certificate_observing<'a>(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    observe: &'a mut dyn FnMut(CyclicMdpProbabilityPhase),
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    check(system, claims, item, bytes, limits, cancel, Some(observe))
}

/// Exercise this profile's real owner identity ceiling, without changing wire limits.
#[cfg(feature = "test-support")]
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_cyclic_mdp_probability_certificate_with_identity(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let mut cx = Context::new(limits, cancel, None);
    cx.identity = identity;
    check_with_context(system, claims, item, bytes, Offer::exact(), cx)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    #[trace("TC-1405", "FR-201-AC-45")]
    #[test]
    fn probability_proof_document_round_trips() {
        let limits = super::super::tests::limits();
        let mut document = super::super::tests::document();
        document.identity = ObligationIdentity::new(
            document.identity.node().clone(),
            Some(crate::ModelIdentity::new("model".to_owned())),
            document.identity.ordinal(),
        );
        document.optimization = ProbabilityObjective::Minimum;
        document.values[0].value = rational(3);
        document.reward = Some(ProbabilityRewardObjective {
            model: document.identity.node().clone(),
            name: filament_exact::Identifier::new("cost").unwrap(),
            unit: Some(filament_exact::UnitId::compound(vec![(
                document.identity.node().clone(),
                2_i64.into(),
            )])),
        });
        let proof = ProbabilityProofDocument {
            document,
            cyclic_mdp: true,
            fair_mdp: false,
            fairness: Vec::new(),
            positive_infinity_values: Vec::new(),
        };
        let cancel = Cancel::new();
        let bytes = write_probability_proof_document(&proof, limits, &cancel).unwrap();
        super::super::tests::assert_backend_provider_schema(&bytes);
        let read = read_probability_proof_document(&bytes, limits, &cancel).unwrap();
        assert_eq!(read, proof);
        assert!(read.is_cyclic_mdp_reward());
        assert_eq!(
            write_probability_proof_document(&read, limits, &cancel).unwrap(),
            bytes
        );
        assert!(matches!(
            read_probability_certificate(&bytes, limits, &cancel),
            Err(ProbabilityDocumentError::Unsupported)
        ));
    }

    #[trace(
        "TC-1405",
        "FR-201-AC-45",
        "FR-1042-AC-19",
        "FR-1042-AC-25",
        "FR-1042-AC-26"
    )]
    #[test]
    fn value_bounds_probability_proof_round_trips_with_expected_side_policy_and_document() {
        let limits = super::super::tests::limits();
        let mut base = super::super::tests::document();
        base.identity = crate::ObligationIdentity::new(
            crate::fixture_node(1),
            Some(crate::ModelIdentity::new("model".to_owned())),
            0,
        );
        let proof = ProbabilityProofDocument {
            document: base,
            cyclic_mdp: false,
            fair_mdp: false,
            fairness: Vec::new(),
            positive_infinity_values: Vec::new(),
        };
        let mut expected = proof.clone();
        expected.document.ranking.clear();
        let cancel = Cancel::new();
        let bytes = write_value_bounds_proof_document(
            &proof,
            crate::probability_certificate::SubsystemBoundKind::Upper,
            crate::BoundMembers {
                ranking: false,
                policy: true,
            },
            limits,
            &cancel,
            None,
        )
        .unwrap();
        super::super::tests::assert_backend_provider_schema(&bytes);
        let decoded =
            read_value_bounds_probability_proof_document(&bytes, limits, &cancel).unwrap();
        assert_eq!(
            decoded,
            ValueBoundsProbabilityProofDocument {
                document: expected,
                side: SubsystemBoundKind::Upper,
                policy: None,
            }
        );
    }

    #[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
    #[test]
    fn value_bounds_probability_proof_reader_refuses_unknown_and_missing_members_at_wire_locus() {
        let limits = super::super::tests::limits();
        let cancel = Cancel::new();
        let mut base = super::super::tests::document();
        base.identity = crate::ObligationIdentity::new(
            crate::fixture_node(1),
            Some(crate::ModelIdentity::new("model".to_owned())),
            0,
        );
        let proof = ProbabilityProofDocument {
            document: base,
            cyclic_mdp: false,
            fair_mdp: false,
            fairness: Vec::new(),
            positive_infinity_values: Vec::new(),
        };
        let bytes = write_value_bounds_proof_document(
            &proof,
            SubsystemBoundKind::Upper,
            crate::BoundMembers {
                ranking: false,
                policy: true,
            },
            limits,
            &cancel,
            None,
        )
        .unwrap();
        let mut unknown: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        unknown["unexpected"] = serde_json::json!(true);
        let unknown = super::super::canonical(&unknown, limits.bytes).unwrap();
        assert!(
            matches!(read_value_bounds_probability_proof_document(&unknown, limits, &cancel), Err(ProbabilityDocumentError::UnknownMember { locus }) if locus.path == vec![ProbabilityDocumentPathSegment::Member("unexpected".into())])
        );

        let mut missing: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        missing.as_object_mut().unwrap().remove("objective");
        let missing = super::super::canonical(&missing, limits.bytes).unwrap();
        assert!(
            matches!(read_value_bounds_probability_proof_document(&missing, limits, &cancel), Err(ProbabilityDocumentError::MissingMemberAt { locus }) if locus.path == vec![ProbabilityDocumentPathSegment::Member("objective".into())])
        );
    }

    fn key(n: u8) -> ProbabilityProductKey {
        ProbabilityProductKey(vec![n])
    }

    /// FSpec-FR-412-AC-45: a zero-cost non-target closed component cannot
    /// support a finite maximum expected-reward proof, even with a positive rank.
    #[trace("FR-203-AC-24", "FSpec-FR-412-AC-45")]
    #[test]
    fn maximum_expected_reward_zero_reward_self_loop_breaks_progress_rank() {
        let key = key(0);
        let graph = CheckerGraph {
            initial: key.clone(),
            initial_states: vec![key.clone()],
            states: BTreeMap::from([(
                key.clone(),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![ProbabilityEdge {
                        target: key.clone(),
                        probability: rational(1),
                    }]],
                },
            )]),
            scheduler_actions: BTreeMap::new(),
            actions_by_state: None,
        };
        let reward = super::super::super::reward::RewardGraph {
            objective: ProbabilityRewardObjective {
                model: crate::fixture_node(1),
                name: filament_exact::Identifier::new("cost").unwrap(),
                unit: None,
            },
            costs: BTreeMap::from([(key.clone(), vec![vec![rational(0)]])]),
        };
        let finite_rows = [ExactProbabilityValue {
            state: key.clone(),
            value: rational(0),
        }];
        let cancel = Cancel::new();
        let mut cx = Context::new(super::super::tests::limits(), &cancel, None);
        assert!(matches!(
            check_expected_reward_exact(
                ExpectedRewardInput {
                    graph: &graph,
                    objective: ProbabilityObjective::Maximum,
                    bound: &Bound::AtMost(rational(0)),
                    reward: &reward,
                    finite_rows: &finite_rows,
                    infinity_rows: &[],
                    ranking_rows: &[(key.clone(), 1)],
                    bytes: b"finite-zero-reward-proof",
                    cx: &mut cx,
                },
            ),
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection))
                if rejection.rule == ProbabilityCertificateRule::RankBroken
                    && rejection.at == ProbabilityCertificateLocus::ProductState(key)
        ));
    }

    /// Rank completion accounts for the unnamed frontier independently of
    /// admission of the named rows, and stops before retaining another key.
    #[trace("TC-3151", "FR-1042-AC-8", "FSpec-FR-412-AC-5")]
    #[test]
    fn partial_boundary_rank_completion_obeys_work_storage_and_cancellation() {
        use filament_exact::{CancelCause, LimitKind};

        let named = CheckerGraph {
            initial_states: vec![key(0)],
            initial: key(0),
            states: BTreeMap::from([
                (
                    key(0),
                    CheckerState {
                        terminal: None,
                        choices: vec![vec![ProbabilityEdge {
                            target: key(1),
                            probability: rational(1),
                        }]],
                    },
                ),
                (
                    key(1),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
            ]),
            scheduler_actions: Default::default(),
            actions_by_state: None,
        };
        let ranking = vec![(key(0), 1), (key(1), 0)];
        let expanded = BTreeSet::from([key(0), key(1)]);
        let limits = super::super::tests::limits();
        let cancel = Cancel::new();
        let mut prefix = Context::new(limits, &cancel, None);
        prefix.expanded = Some(expanded.clone());
        assert_eq!(
            offered_ranks(&named, ranking.clone(), &mut prefix).unwrap(),
            Some(BTreeMap::from([(key(0), 1), (key(1), 0)]))
        );
        let prefix_storage = prefix.storage;
        let prefix_work = prefix.meter.consumed(LimitKind::WorkUnits);

        let mut frontier = named.clone();
        frontier.states.get_mut(&key(0)).unwrap().choices[0] = vec![
            ProbabilityEdge {
                target: key(1),
                probability: fraction(1, 2),
            },
            ProbabilityEdge {
                target: key(2),
                probability: fraction(1, 2),
            },
        ];
        frontier.states.insert(
            key(2),
            CheckerState {
                terminal: Some(false),
                choices: Vec::new(),
            },
        );
        let mut complete = Context::new(limits, &cancel, None);
        complete.expanded = Some(expanded.clone());
        assert_eq!(
            offered_ranks(&frontier, ranking.clone(), &mut complete).unwrap(),
            Some(BTreeMap::from([(key(0), 1), (key(1), 0), (key(2), 0)]))
        );
        assert!(
            complete.storage > prefix_storage,
            "the boundary rank owns additional storage"
        );
        assert!(
            complete.meter.consumed(LimitKind::WorkUnits) > prefix_work,
            "the boundary visit consumes work"
        );

        let mut storage_limits = limits;
        storage_limits.storage_bytes = prefix_storage;
        let mut bounded = Context::new(storage_limits, &cancel, None);
        bounded.expanded = Some(expanded.clone());
        assert!(
            matches!(offered_ranks(&frontier, ranking.clone(), &mut bounded), Err(ProbabilityDocumentError::Limit { limit: ProbabilityDocumentLimit::StorageBytes, bound, .. }) if bound == prefix_storage)
        );
        assert_eq!(
            bounded.storage, prefix_storage,
            "denial precedes cloning the boundary key"
        );

        let mut work_limits = limits;
        work_limits.accounting.work_units = prefix_work;
        let mut bounded = Context::new(work_limits, &cancel, None);
        bounded.expanded = Some(expanded.clone());
        assert!(
            matches!(offered_ranks(&frontier, ranking.clone(), &mut bounded), Err(ProbabilityDocumentError::Accounting(cause)) if cause.limit_kind == LimitKind::WorkUnits && cause.limit == prefix_work && cause.consumed == prefix_work)
        );

        let cancel = Cancel::new();
        let requested = cancel.clone();
        let mut visits = 0;
        let first_boundary_visit = ranking.len() + named.states.len() + 1;
        let mut observe = |phase| {
            if matches!(phase, CyclicMdpProbabilityPhase::Rows) {
                visits += 1;
                if visits == first_boundary_visit {
                    requested.cancel(CancelCause::Requested);
                }
            }
        };
        let mut interrupted = Context::new(limits, &cancel, Some(&mut observe));
        interrupted.expanded = Some(expanded);
        assert!(matches!(
            offered_ranks(&frontier, ranking, &mut interrupted),
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(
            visits, first_boundary_visit,
            "cancellation is requested during the boundary visit"
        );
    }
    fn fraction(n: i64, d: i64) -> Rational {
        Rational::new(n.into(), d.into()).unwrap()
    }
    fn fixture(objective: ProbabilityObjective) -> (CheckerGraph, Values) {
        let edge = |state, n, d| ProbabilityEdge {
            target: key(state),
            probability: fraction(n, d),
        };
        let states = BTreeMap::from([
            (
                key(0),
                CheckerState {
                    terminal: None,
                    choices: vec![
                        vec![edge(3, 1, 2), edge(1, 1, 2)],
                        vec![edge(3, 1, 4), edge(1, 3, 4)],
                    ],
                },
            ),
            (
                key(1),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![edge(2, 2, 3), edge(0, 1, 3)]],
                },
            ),
            (
                key(2),
                CheckerState {
                    terminal: Some(true),
                    choices: vec![],
                },
            ),
            (
                key(3),
                CheckerState {
                    terminal: Some(false),
                    choices: vec![],
                },
            ),
        ]);
        let (s, t) = match objective {
            ProbabilityObjective::Minimum => (fraction(2, 5), fraction(4, 5)),
            ProbabilityObjective::Maximum => (fraction(2, 3), fraction(8, 9)),
            _ => unreachable!(),
        };
        (
            CheckerGraph {
                initial_states: vec![key(0)],
                initial: key(0),
                states,
                scheduler_actions: Default::default(),
                actions_by_state: None,
            },
            BTreeMap::from([
                (key(0), s),
                (key(1), t),
                (key(2), rational(1)),
                (key(3), rational(0)),
            ]),
        )
    }
    #[trace("TC-1404", "FR-201-AC-40", "FR-201-AC-41")]
    #[test]
    fn equal_positive_ranks_progress_through_zero_and_attractor_witnesses_hold() {
        for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
            let (graph, values) = fixture(objective);
            let cancel = Cancel::new();
            let mut cx = Context::new(super::super::tests::limits(), &cancel, None);
            let sums = sums(&graph, &values, None, &mut cx).unwrap();
            assert_eq!(
                equality_failure(&graph, &values, &sums, objective, &mut cx).unwrap(),
                None
            );
            let offered = BTreeMap::from([(key(0), 1), (key(1), 1), (key(2), 0), (key(3), 0)]);
            assert_eq!(
                progress_failure(&graph, &values, &sums, &offered, objective, &mut cx).unwrap(),
                None
            );
            let derived = derive_ranks(&graph, &values, &sums, objective, &mut cx).unwrap();
            assert_eq!(
                progress_failure(&graph, &values, &sums, &derived, objective, &mut cx).unwrap(),
                None
            );
            let broken = BTreeMap::from([(key(0), 0), (key(1), 1), (key(2), 0), (key(3), 0)]);
            assert!(
                progress_failure(&graph, &values, &sums, &broken, objective, &mut cx)
                    .unwrap()
                    .is_some()
            );
        }
    }
    #[trace("TC-1404", "FR-201-AC-40", "FR-201-AC-41")]
    #[test]
    fn probability_zero_edges_do_not_progress_and_non_target_one_needs_positive_rank() {
        let cancel = Cancel::new();
        let mut cx = Context::new(super::super::tests::limits(), &cancel, None);
        let graph = CheckerGraph {
            initial_states: vec![key(0)],
            initial: key(0),
            actions_by_state: None,
            states: BTreeMap::from([
                (
                    key(0),
                    CheckerState {
                        terminal: None,
                        choices: vec![vec![
                            ProbabilityEdge {
                                target: key(0),
                                probability: rational(1),
                            },
                            ProbabilityEdge {
                                target: key(1),
                                probability: rational(0),
                            },
                        ]],
                    },
                ),
                (
                    key(1),
                    CheckerState {
                        terminal: Some(true),
                        choices: vec![],
                    },
                ),
            ]),
            scheduler_actions: Default::default(),
        };
        let values = BTreeMap::from([(key(0), rational(1)), (key(1), rational(1))]);
        let action_sums = sums(&graph, &values, None, &mut cx).unwrap();
        for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
            assert!(progress_failure(
                &graph,
                &values,
                &action_sums,
                &BTreeMap::from([(key(0), 1), (key(1), 0)]),
                objective,
                &mut cx
            )
            .unwrap()
            .is_some());
        }
        let mut graph = graph;
        graph.states.get_mut(&key(0)).unwrap().choices[0] = vec![ProbabilityEdge {
            target: key(1),
            probability: rational(1),
        }];
        let action_sums = sums(&graph, &values, None, &mut cx).unwrap();
        for objective in [ProbabilityObjective::Minimum, ProbabilityObjective::Maximum] {
            assert_eq!(
                progress_failure(
                    &graph,
                    &values,
                    &action_sums,
                    &BTreeMap::from([(key(0), 1), (key(1), 0)]),
                    objective,
                    &mut cx
                )
                .unwrap(),
                None
            );
            assert!(progress_failure(
                &graph,
                &values,
                &action_sums,
                &BTreeMap::from([(key(0), 0), (key(1), 0)]),
                objective,
                &mut cx
            )
            .unwrap()
            .is_some());
        }
    }
}
