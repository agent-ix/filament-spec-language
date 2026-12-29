// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's exact cyclic MDP values, independently checked against all actions.

use super::refutation::untimed;
use super::*;
use crate::probability_certificate::{copy_bound, negative, positive};
use ix_trace_rs::implements;

/// Unchecked exact document with its closed wire-profile selection retained.
/// Existing document literals retain their original meaning and encoding.
#[derive(Debug, Eq, PartialEq)]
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
pub(in crate::probability_certificate) fn read_probability_proof_document_in_scope(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    read_proof_with_rows(bytes, limits, cancel, work, RowHints::None)
}

#[implements("FR-203-AC-29")]
fn read_proof_with_rows(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
    hints: RowHints<'_>,
) -> Result<ProbabilityProofDocument, ProbabilityDocumentError> {
    let cyclic_mdp = matches!(
        profile_dispatch(bytes, limits, cancel)?,
        ProfileDispatch::CyclicMdp | ProfileDispatch::CyclicMdpReward
    );
    let fair_mdp = matches!(
        profile_dispatch(bytes, limits, cancel)?,
        ProfileDispatch::FairMdp
    );
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut fairness = Vec::new();
        let mut positive_infinity_values = Vec::new();
        let document = read_document_profile_in_role(
            bytes,
            limits,
            cancel,
            meter,
            cyclic_mdp,
            Some(&mut fairness),
            &mut 0,
            Some(&mut positive_infinity_values),
            false,
            hints,
        )?;
        Ok(ProbabilityProofDocument {
            document,
            cyclic_mdp,
            fair_mdp,
            fairness,
            positive_infinity_values,
        })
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
    work: &ProbabilityCheck<'_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    write_probability_proof_document_in_scope(document, limits, cancel, Some(work))
}

#[implements("FR-203-AC-29")]
fn write_probability_proof_document_in_scope(
    document: &ProbabilityProofDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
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
    let base = &document.document;
    let hints = if !document.cyclic_mdp
        && !document.fair_mdp
        && !base.cyclic_dtmc
        && document.fairness.is_empty()
        && base.timed.is_none()
        && base.reward.is_none()
        && base.event.is_none()
    {
        RowHints::Writer(&base.values)
    } else {
        RowHints::None
    };
    read_proof_with_rows(&bytes, limits, cancel, work, hints)?;
    Ok(bytes)
}

test_support_public!(pub(crate),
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

struct Context<'a, 'control, 'c, 'observe> {
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    fair_mdp: bool,
    bound_side: Option<SubsystemBoundKind>,
    expanded: Option<BTreeSet<ProbabilityProductKey>>,
    meter: &'a ProbabilityCheck<'c>,
    storage: u64,
    reward: bool,
    reward_control: Option<&'a super::super::reward::RewardControl<'control>>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    observe: Option<&'observe mut dyn FnMut(CyclicMdpProbabilityPhase)>,
}

struct FairProgress<'a> {
    zero: Option<&'a BTreeSet<ProbabilityProductKey>>,
    selected_policy: Option<&'a BTreeMap<ProbabilityProductKey, usize>>,
}

pub(super) struct ValueBoundControl<'a, 'control, 'c> {
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) reward: &'a super::super::reward::RewardControl<'control>,
    pub(super) work: Option<&'a ProbabilityCheck<'c>>,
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<Option<BTreeSet<ProbabilityProductKey>>, ProbabilityDocumentError> {
    if !cx.fair_mdp || objective != ProbabilityObjective::Minimum {
        return Ok(None);
    }
    let claim = bind_claim(claims, item, cx.cancel)?;
    super::fairness::non_target_fair_end_component_states(
        system,
        claim,
        graph,
        cx.limits,
        cx.cancel,
        cx.identity,
        cx.meter,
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
    let claim = bind_claim(claims, item, cancel)?;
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
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check, None);
    cx.fair_mdp = true;
    let (graph, _, _, _, _) = subject(system, claims, item, &mut cx, None)?;
    let binding = claim_binding(system, claim, cx.meter.bounds(), cx.meter.storage())?;
    let reference = binding.as_ref().map(|binding| &binding.reference);
    Ok(matches!(
        super::long_run::scheduler_is_fair(
            system,
            &graph,
            reference,
            rows,
            claim.fairness(),
            limits,
            cancel,
        )?,
        Some(true)
    ))
}
impl<'a, 'control, 'c, 'observe> Context<'a, 'control, 'c, 'observe> {
    #[implements("FR-203-AC-29")]
    fn new(
        limits: ProbabilityDocumentLimits,
        cancel: &'a Cancel,
        meter: &'a ProbabilityCheck<'c>,
        observe: Option<&'observe mut dyn FnMut(CyclicMdpProbabilityPhase)>,
    ) -> Self {
        Self {
            limits,
            cancel,
            fair_mdp: false,
            bound_side: None,
            expanded: None,
            meter,
            storage: 0,
            reward: false,
            reward_control: None,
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
        super::super::reward::visit(self.cancel, self.meter)
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), ProbabilityDocumentError> {
        let mut admission = ProbabilityKeyAdmission::new(
            self.meter,
            &mut self.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        crate::ProbabilityKeyAdmission::reserve(&mut admission, bytes)
            .map_err(|_| admission.denied())
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
pub(super) fn member_shapes(
    document: &filament_canonical::Document,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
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
    meter: &ProbabilityCheck<'_>,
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
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cancel)?;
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
        || !untimed(system, claim, meter)?
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let bindings = claim_bindings(system, claim, meter.bounds(), meter.storage())?;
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
        claim_objective(claim.scheduler(), bound),
        copy_bound(bound, meter)?,
        Some(reward),
    ))
}

#[allow(clippy::type_complexity)]
#[implements("FSpec-FR-412-AC-5")]
fn subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    cx: &mut Context<'_, '_, '_, '_>,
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
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let claim = bind_claim(claims, item, cx.cancel)?;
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
                cx.meter,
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
                cx.meter,
                &mut cx.storage,
                &super::super::reward::RewardControl::new(cx.cancel),
                cx.expanded.as_ref(),
            )
        };
        return found
            .map(|(graph, objective, bound, reward)| (graph, objective, bound, reward, None));
    }
    if super::super::cyclic_state::is_claim(claim) {
        let binding = claim_binding(system, claim, cx.meter.bounds(), cx.meter.storage())?;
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
            cx.meter,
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
            cx.meter,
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
        || !untimed(system, claim, cx.meter)?
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let (Bound::AtLeast(threshold) | Bound::AtMost(threshold)) = bound;
    if !positive(threshold) || cx.meter.ge(threshold, &cx.meter.integer(1)?)? {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let binding = claim_binding(system, claim, cx.meter.bounds(), cx.meter.storage())?;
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
        cx.meter,
        &mut cx.storage,
        false,
        cx.expanded.is_some(),
        None,
        cx.expanded.as_ref(),
    )?;
    for state in original.states.values() {
        for choice in &state.choices {
            let mut mass = cx.meter.integer(0)?;
            for edge in choice {
                cx.tick(CyclicMdpProbabilityPhase::OriginalAdmission)?;
                if negative(&edge.probability) {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                check_scalar(&edge.probability, cx.limits)?;
                mass = arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
                    cx.meter,
                    cx.cancel,
                )?;
                check_scalar(&mass, cx.limits)?;
            }
            if mass != cx.meter.integer(1)? {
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
        cx.meter,
        &mut cx.storage,
        true,
        true,
        capture,
        cx.expanded.as_ref(),
    )?;
    Ok((
        graph,
        claim_objective(claim.scheduler(), bound),
        copy_bound(bound, cx.meter)?,
        None,
        None,
    ))
}

type Values = BTreeMap<ProbabilityProductKey, Rational>;
type Sums = BTreeMap<ProbabilityProductKey, Vec<Rational>>;

fn rows(
    graph: &CheckerGraph,
    certificate: &ExactProbabilityCertificate,
    cx: &mut Context<'_, '_, '_, '_>,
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
        if negative(&row.value) || !cx.reward && cx.meter.gt(&row.value, &cx.meter.integer(1)?)? {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    Ok(certificate_values(
        graph,
        certificate,
        cx.cancel,
        allow_partial,
        cx.meter,
    )?)
}

#[derive(Debug, Eq, PartialEq)]
enum ExtendedRewardValue {
    Finite(Rational),
    PositiveInfinity,
}

fn extended_reward_cmp(
    left: &ExtendedRewardValue,
    right: &ExtendedRewardValue,
    meter: &ProbabilityCheck<'_>,
) -> Result<std::cmp::Ordering, ProbabilityDocumentError> {
    Ok(match (left, right) {
        (ExtendedRewardValue::Finite(left), ExtendedRewardValue::Finite(right)) => {
            meter.cmp(left, right)?
        }
        (ExtendedRewardValue::Finite(_), ExtendedRewardValue::PositiveInfinity) => {
            std::cmp::Ordering::Less
        }
        (ExtendedRewardValue::PositiveInfinity, ExtendedRewardValue::Finite(_)) => {
            std::cmp::Ordering::Greater
        }
        (ExtendedRewardValue::PositiveInfinity, ExtendedRewardValue::PositiveInfinity) => {
            std::cmp::Ordering::Equal
        }
    })
}

/// Recompute the states whose expected total reward is infinite, using only
/// the independently enumerated product graph and the checked objective.
#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
#[implements("FR-201-AC-44", "FR-201-AC-45")]
fn expected_reward_infinite_states(
    graph: &CheckerGraph,
    objective: ProbabilityObjective,
    reward: &super::super::reward::RewardGraph,
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<BTreeSet<ProbabilityProductKey>, ProbabilityDocumentError> {
    let targets = graph
        .states
        .iter()
        .filter_map(|(key, state)| (state.terminal == Some(true)).then_some(key.clone()))
        .collect::<BTreeSet<_>>();
    match objective {
        ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => {
            // FR-198 assigns infinity to nonreachability even when every
            // reward is zero. Only a policy reaching B almost surely is finite.
            let mut region = graph.states.keys().cloned().collect::<BTreeSet<_>>();
            loop {
                let mut attractor = targets
                    .iter()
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
                                && choice.iter().all(|edge| {
                                    edge.probability.is_zero() || region.contains(&edge.target)
                                })
                                && choice.iter().any(|edge| {
                                    positive(&edge.probability) && attractor.contains(&edge.target)
                                })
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
                        .filter(|edge| positive(&edge.probability))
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
                                    positive(&edge.probability)
                                        && positive(&costs[edge_index])
                                        && members.contains(&edge.target)
                                })
                                && choice.iter().all(|edge| {
                                    edge.probability.is_zero() || members.contains(&edge.target)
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
                            positive(&edge.probability) && infinite.contains(&edge.target)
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
                        && state.choices[0]
                            .iter()
                            .all(|edge| edge.probability.is_zero() || finite.contains(&edge.target))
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

struct ExpectedRewardInput<'a, 'limits, 'control, 'c, 'observe> {
    graph: &'a CheckerGraph,
    objective: ProbabilityObjective,
    bound: &'a Bound,
    reward: &'a super::super::reward::RewardGraph,
    finite_rows: &'a [ExactProbabilityValue],
    infinity_rows: &'a [ProbabilityProductKey],
    ranking_rows: &'a [(ProbabilityProductKey, u64)],
    bytes: &'a [u8],
    cx: &'a mut Context<'limits, 'control, 'c, 'observe>,
}

#[implements("FSpec-FR-412-AC-45", "FR-203-AC-24")]
#[implements("FR-201-AC-44", "FR-201-AC-45")]
fn check_expected_reward_exact(
    input: ExpectedRewardInput<'_, '_, '_, '_, '_>,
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
        let negative = negative(&row.value);
        let duplicate = values.contains_key(&row.state);
        if !graph_contains || negative || duplicate {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        values.insert(row.state.clone(), cx.meter.copy(&row.value)?);
        check_scalar(&row.value, cx.limits)?;
    }
    if markers
        .iter()
        .any(|key| !graph.states.contains_key(key) || values.contains_key(key))
        || values.len().saturating_add(markers.len()) != graph.states.len()
    {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let infinite = expected_reward_infinite_states(graph, objective, reward, cx)?;
    for key in graph.states.keys() {
        cx.tick(CyclicMdpProbabilityPhase::Rows)?;
        let derived_infinite = infinite.contains(key);
        if derived_infinite != markers.contains(key) {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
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
            cx.meter.integer(0)?
        } else {
            let mut selected: Option<ExtendedRewardValue> = None;
            let mut selected_progress = false;
            let mut every_choice_progresses = true;
            for (choice_index, choice) in state.choices.iter().enumerate() {
                let mut sum = cx.meter.integer(0)?;
                let mut infinite_sum = false;
                let mut progresses = false;
                for (edge_index, edge) in choice.iter().enumerate() {
                    cx.tick(CyclicMdpProbabilityPhase::Progress)?;
                    if edge.probability.is_zero() {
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
                            &cx.meter
                                .mul(&edge.probability, &cx.meter.add(cost, continuation)?)?,
                        ),
                        cx.meter,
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
                        let ordering = extended_reward_cmp(&value, previous, cx.meter)?;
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
                cx.meter.copy(
                    values
                        .get(root)
                        .ok_or(ProbabilityDocumentError::Malformed)?,
                )?,
            )
        };
        selected_root = Some(match selected_root {
            None => (root.clone(), value),
            Some((previous_root, previous)) => {
                let ordering = extended_reward_cmp(&value, &previous, cx.meter)?;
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
        (ExtendedRewardValue::Finite(value), Bound::AtLeast(threshold)) => {
            cx.meter.ge(value, threshold)?
        }
        (ExtendedRewardValue::Finite(value), Bound::AtMost(threshold)) => {
            cx.meter.le(value, threshold)?
        }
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
    let mut check =
        super::check_threshold_at(&root, &values, bound, true, cx.limits, cx.cancel, cx.meter)?;
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut check {
        accepted.document = Some(bytes.into());
    }
    Ok(check)
}

fn sums(
    graph: &CheckerGraph,
    values: &Values,
    reward: Option<&super::super::reward::RewardGraph>,
    cx: &mut Context<'_, '_, '_, '_>,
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
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation {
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
                cx.meter,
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<Option<ProbabilityProductKey>, ProbabilityDocumentError> {
    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if cx.fair_mdp
            && cx.bound_side == Some(SubsystemBoundKind::Lower)
            && state.terminal.is_none()
        {
            for choice in sums.get(key).ok_or(ProbabilityDocumentError::Malformed)? {
                if cx.meter.gt(value, choice)? {
                    return Ok(Some(key.clone()));
                }
            }
            continue;
        }
        let expected = match state.terminal {
            Some(_) if cx.reward => cx.meter.integer(0)?,
            Some(target) => cx.meter.integer(i64::from(target))?,
            None => {
                let choices = sums.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
                let mut expected: Option<Rational> = None;
                for choice in choices {
                    cx.tick(CyclicMdpProbabilityPhase::ActionSums)?;
                    expected = Some(match expected {
                        None => cx.meter.copy(choice)?,
                        Some(previous) => match objective {
                            ProbabilityObjective::Minimum => cx.meter.min(&previous, choice)?,
                            ProbabilityObjective::Maximum => cx.meter.max(&previous, choice)?,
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
    cx: &mut Context<'_, '_, '_, '_>,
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<Option<(ProbabilityCertificateRule, ProbabilityProductKey)>, ProbabilityDocumentError> {
    for (key, state) in &graph.states {
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        cx.tick(CyclicMdpProbabilityPhase::Progress)?;
        let certified_zero = !cx.reward
            && value.is_zero()
            && (!cx.fair_mdp
                || objective == ProbabilityObjective::Maximum
                || fair.zero.is_some_and(|states| states.contains(key)));
        if state.terminal == Some(true) || certified_zero {
            if *rank != 0 {
                return Ok(Some((ProbabilityCertificateRule::RankBroken, key.clone())));
            }
            if state.terminal.is_none() && value.is_zero() {
                cx.tick(CyclicMdpProbabilityPhase::ZeroSupport)?;
                let mut closed = false;
                for choice in &state.choices {
                    let mut zero_support = true;
                    for edge in choice {
                        cx.tick(CyclicMdpProbabilityPhase::ZeroSupport)?;
                        if positive(&edge.probability)
                            && !values.get(&edge.target).is_some_and(Rational::is_zero)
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
                if positive(&edge.probability)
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
                        positive(&edge.probability)
                            && ranks.get(&edge.target).is_some_and(|next| next < rank)
                    })
                })
            };
            // The action must be tight, listed or not. A minimum equation
            // gives `sum >= value`, so `<=` is tight there; a maximum one
            // gives `sum <= value`, so only equality is.
            let meter = cx.meter;
            let tight = |index: usize| -> Result<bool, ProbabilityDocumentError> {
                match action_sums.get(index) {
                    None => Ok(false),
                    Some(sum) if objective == ProbabilityObjective::Maximum => Ok(sum == value),
                    Some(sum) => meter.le(sum, value),
                }
            };
            if let Some(index) = policy.get(key) {
                tight(*index)? && progresses(*index)
            } else {
                let mut found = false;
                for index in 0..state.choices.len() {
                    if tight(index)? && progresses(index) {
                        found = true;
                        break;
                    }
                }
                found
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
    cx: &mut Context<'_, '_, '_, '_>,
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<BTreeMap<ProbabilityProductKey, u64>, ProbabilityDocumentError> {
    let mut ranks = BTreeMap::new();
    for (key, state) in &graph.states {
        cx.tick(CyclicMdpProbabilityPhase::Ranks)?;
        if state.terminal == Some(true)
            || !cx.reward
                && values.get(key).is_some_and(Rational::is_zero)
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
                    if positive(&edge.probability) {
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<Vec<T>, ProbabilityDocumentError> {
    let requested = count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
    cx.reserve(requested)?;
    let mut result = Vec::new();
    result.try_reserve_exact(count).map_err(|_| {
        ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        )
    })?;
    Ok(result)
}

#[cfg(feature = "test-support")]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    observe: Option<&mut dyn FnMut(CyclicMdpProbabilityPhase)>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    checker_admission_error(
        &own_check,
        limits,
        true,
        check_with_context(
            system,
            claims,
            item,
            bytes,
            Offer::exact(),
            Context::new(limits, cancel, &own_check, observe),
        ),
    )
}

/// Report checker-owned storage exhaustion as the same typed stop as other
/// probability storage owners. The standalone document reader keeps its
/// detailed `Limit` refusal for callers that only decode a document.
pub(super) fn checker_admission_error<T>(
    meter: &ProbabilityCheck<'_>,
    limits: ProbabilityDocumentLimits,
    document_owns_scalar_bound: bool,
    result: Result<T, ProbabilityDocumentError>,
) -> Result<T, ProbabilityDocumentError> {
    match result {
        Err(ProbabilityDocumentError::Graph(ExactProbabilityGraphError::LimitReached)) => {
            let bound = u64::try_from(limits.states).unwrap_or(u64::MAX);
            meter.exec().set_position(fsl_foundation::stop_record::RoutePosition {
                kind: "state",
                index: bound,
            });
            Err(checker_limit_record(
                meter,
                fsl_foundation::stop_record::StopCause::SearchLimit,
                ProbabilityDocumentLimit::States.setting(),
                bound,
                bound.saturating_add(1),
                fsl_foundation::stop_record::StopUnit::Count,
            ))
        }
        Err(ProbabilityDocumentError::Graph(ExactProbabilityGraphError::EdgeLimitReached)) => {
            let bound = u64::try_from(limits.edges).unwrap_or(u64::MAX);
            meter.exec().set_position(fsl_foundation::stop_record::RoutePosition {
                kind: "edge",
                index: bound,
            });
            Err(checker_limit_record(
                meter,
                fsl_foundation::stop_record::StopCause::SearchLimit,
                ProbabilityDocumentLimit::Edges.setting(),
                bound,
                bound.saturating_add(1),
                fsl_foundation::stop_record::StopUnit::Count,
            ))
        }
        Err(ProbabilityDocumentError::Limit {
            limit,
            bound,
            actual,
        }) => Err(match limit {
            ProbabilityDocumentLimit::Bytes => checker_limit_record(
                meter,
                fsl_foundation::stop_record::StopCause::InputLimit,
                limit.setting(),
                bound,
                actual,
                fsl_foundation::stop_record::StopUnit::Bytes,
            ),
            ProbabilityDocumentLimit::StorageBytes => {
                meter.storage_limit_error(limit.setting(), bound, actual)
            }
            ProbabilityDocumentLimit::States | ProbabilityDocumentLimit::Edges => {
                meter.exec().set_position(fsl_foundation::stop_record::RoutePosition {
                    kind: if limit == ProbabilityDocumentLimit::States {
                        "state"
                    } else {
                        "edge"
                    },
                    index: bound,
                });
                checker_limit_record(
                    meter,
                    fsl_foundation::stop_record::StopCause::SearchLimit,
                    limit.setting(),
                    bound,
                    actual,
                    fsl_foundation::stop_record::StopUnit::Count,
                )
            }
            ProbabilityDocumentLimit::RationalBits => checker_limit_record(
                meter,
                fsl_foundation::stop_record::StopCause::ValueLimit,
                limit.setting(),
                bound,
                actual,
                fsl_foundation::stop_record::StopUnit::Bits,
            ),
            ProbabilityDocumentLimit::Rank => ProbabilityDocumentError::Limit {
                limit,
                bound,
                actual,
            },
        }),
        Err(ProbabilityDocumentError::IntegerText {
            bit_bound,
            decimal_digits,
        }) => Err(ProbabilityDocumentError::Stopped(
            meter.exec().limit_exceeded(
                fsl_foundation::stop_record::StopCause::ValueLimit,
                ProbabilityDocumentLimit::RationalBits.setting(),
                bit_bound,
                fsl_foundation::stop_record::StopNeeded {
                    // d decimal digits need at least 3(d-1)+1 bits.
                    amount: filament_exact::Needed::AtLeast(
                        decimal_digits
                            .saturating_sub(1)
                            .saturating_mul(3)
                            .saturating_add(1),
                    ),
                    unit: fsl_foundation::stop_record::StopUnit::Bits,
                },
            ),
        )),
        Err(ProbabilityDocumentError::Stopped(mut record))
            if document_owns_scalar_bound && record.setting == Some("value.integer_bits") =>
        {
            record.setting = Some(ProbabilityDocumentLimit::RationalBits.setting());
            Err(ProbabilityDocumentError::Stopped(record))
        }
        other => other,
    }
}

fn checker_limit_record(
    meter: &ProbabilityCheck<'_>,
    cause: fsl_foundation::stop_record::StopCause,
    setting: &'static str,
    bound: u64,
    needed: u64,
    unit: fsl_foundation::stop_record::StopUnit,
) -> ProbabilityDocumentError {
    use fsl_foundation::stop_record::StopNeeded;
    ProbabilityDocumentError::Stopped(meter.exec().limit_exceeded(
        cause,
        setting,
        bound,
        StopNeeded {
            amount: filament_exact::Needed::Exact(needed),
            unit,
        },
    ))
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
    work: Option<&'a ProbabilityCheck<'_>>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut cx = Context::new(limits, cancel, meter, None);
        cx.reward_control = Some(control);
        checker_admission_error(
            meter,
            limits,
            work.is_none(),
            check_with_context(system, claims, item, bytes, offer, cx),
        )
    })
}

#[implements("FR-203-AC-30")]
pub(super) fn check_with_value_bound_control<'a, 'control>(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    offer: Offer<'_>,
    control: ValueBoundControl<'a, 'control, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&control.limits, control.cancel);
    ProbabilityCheck::within(control.work, &own_bounds, |meter| {
        let mut cx = Context::new(control.limits, control.cancel, meter, None);
        cx.reward_control = Some(control.reward);
        cx.bound_side = offer.side;
        checker_admission_error(
            meter,
            control.limits,
            control.work.is_none(),
            check_with_context(system, claims, item, bytes, offer, cx),
        )
    })
}

#[implements("FR-1042-AC-19")]
#[implements("FR-201-AC-3")]
#[implements("FR-201-AC-45")]
#[implements("FSpec-FR-412-AC-5", "FR-201-AC-67")]
#[implements("FR-203-AC-24")]
fn check_with_context(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    offer: Offer<'_>,
    mut cx: Context<'_, '_, '_, '_>,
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
        cx.meter,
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
        let claim = bind_claim(claims, item, cancel)?;
        let expected =
            super::fairness::checked(system, claim, limits, cancel, cx.meter, &mut cx.storage)?;
        if !super::fairness::same(
            &expected,
            &fairness_records,
            limits,
            cancel,
            cx.meter,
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
            bind_claim(claims, item, cx.cancel)?.form(),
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
        })
        .or_else(document_admission_error);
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
                if let std::collections::btree_map::Entry::Vacant(row) = values.entry(key.clone()) {
                    row.insert(cx.meter.integer(0)?);
                }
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
            if !values.get(key).is_some_and(Rational::is_zero) {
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
            cx.meter,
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
        if !values.get(key).is_some_and(Rational::is_zero) {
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
    let mut result = check_threshold(&graph, &values, &bound, true, limits, cancel, cx.meter)?;
    if event.is_some() {
        let ProbForm::Reach { bound, .. } = &bind_claim(claims, item, cancel)?.form() else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        result =
            super::super::cyclic_state::claim_acceptance(result, bound, limits, cancel, cx.meter)?;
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
    cx: &mut Context<'_, '_, '_, '_>,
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
    cx: &mut Context<'_, '_, '_, '_>,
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<Vec<crate::Schedule>, ProbabilityDocumentError> {
    let state = captured
        .borrow()
        .get(key)
        .cloned()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let mut admission = ProbabilityKeyAdmission::new(
        cx.meter,
        &mut cx.storage,
        cx.limits.storage_bytes,
        cx.cancel,
    );
    let actions = system
        .actions_with_budget(&state, cx.identity, &mut admission.meter().ctx_mut())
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
    cx: &mut Context<'_, '_, '_, '_>,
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    let choice = state
        .choices
        .get(index)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    for edge in choice {
        cx.tick(CyclicMdpProbabilityPhase::Progress)?;
        if positive(&edge.probability)
            && (successor == ProgressSuccessor::Any
                || values.get(&edge.target).is_some_and(positive))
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
#[implements(
    "FSpec-FR-412-AC-5",
    "FR-1042-AC-4",
    "FR-1042-AC-22",
    "FR-1042-AC-35",
    "FR-201-AC-44"
)]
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
    cx: &mut Context<'_, '_, '_, '_>,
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
            if cx.reward && side == SubsystemBoundKind::Upper && !target {
                return Ok(Err((ProbabilityCertificateRule::RankBroken, key.clone())));
            }
            let terminal_value = if cx.reward {
                cx.meter.integer(0)?
            } else {
                cx.meter.integer(i64::from(target))?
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
            if !fair_minimum_upper && (value.is_zero()) != (*rank == 0) {
                return Ok(Err((ProbabilityCertificateRule::RankBroken, key.clone())));
            }
            if in_fair_zero && !value.is_zero() {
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
        let meter = cx.meter;
        let inequality = |index: usize| -> Result<bool, ProbabilityDocumentError> {
            let sum = action_sums
                .get(index)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            match side {
                SubsystemBoundKind::Lower => meter.le(value, sum),
                SubsystemBoundKind::Upper => meter.le(sum, value),
            }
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
            !in_fair_zero && cx.meter.lt(value, &cx.meter.integer(1)?)?
        } else if cx.fair_mdp {
            existential && positive(value)
        } else {
            cx.reward && side == SubsystemBoundKind::Upper
                || !cx.reward && side == SubsystemBoundKind::Lower && positive(value)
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
    cx: &mut Context<'_, '_, '_, '_>,
) -> Result<Option<ProbabilityProductKey>, ProbabilityDocumentError> {
    for (key, state) in &graph.states {
        if state.terminal.is_some() {
            continue;
        }
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let actions = sums.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let meter = cx.meter;
        let satisfying = |index: usize| -> Result<bool, ProbabilityDocumentError> {
            match actions.get(index) {
                Some(sum) => meter.le(sum, value),
                None => Ok(false),
            }
        };
        let valid = if let Some(index) = policy.get(key) {
            satisfying(*index)?
        } else {
            let mut found = false;
            for index in 0..actions.len() {
                if satisfying(index)? {
                    found = true;
                    break;
                }
            }
            found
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
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check, None);
    cx.identity = identity;
    checker_admission_error(
        &own_check,
        limits,
        true,
        check_with_context(system, claims, item, bytes, Offer::exact(), cx),
    )
}

#[cfg(test)]
mod tests;
