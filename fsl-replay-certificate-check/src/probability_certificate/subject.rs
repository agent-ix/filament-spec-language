// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own subject (FR-1051 "No producer objects", FR-282): the
//! `ModelSystem` the checker builds from the checked package, held privately.
//! Its methods are the check entries of the in-process EN-5 route, so a
//! caller supplies the package and never a `ModelSystem`.

use crate::probability_certificate::ProbabilityCheck;
#[cfg(feature = "test-support")]
use filament_exact::CancelCause;
use filament_exact::{Cancel, Rational};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelCheckInput, ModelSimulationRequest, ModelSystem, PackageModelInput, PopulationUniverse,
    SubjectRunLimits,
};
use fsl_package_base::CheckedPackage;
use fsl_package_base::ObligationIdentity;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{AdmissionFailure, DocumentProvision, DocumentRef};

use super::{
    bind_claim, instancing_outcome, CertificateRole, ExactProbabilityCertificate,
    ExactProbabilityCertificateCheck, ExactProbabilityGraphError, OnEachOutcome,
    ProbabilisticCounterexample, ProbabilityDocumentError, ProbabilityDocumentLimits,
    ProbabilityUndefinedWitness, ProbabilityWitnessError, ProbabilityWitnessReplay,
    ReproducedTimedChain,
};
#[cfg(feature = "test-support")]
use super::{
    BoundedFairProbabilityPhase, CyclicMdpProbabilityPhase, LongRunProbabilityPhase,
    ProbabilityWitnessSemanticPhase, RewardProbabilityPhase,
};
use crate::ExactProbLimits;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use ix_trace_rs::implements;

/// What a subject is built from besides the checked package.
pub struct ProbabilitySubjectInput<'a> {
    /// FR-056's package input.
    pub packages: &'a ModelPackageInput,
    /// The snapshot provision.
    pub snapshots: &'a DocumentProvision,
    /// The initial documents.
    pub initial: Vec<DocumentRef>,
    /// The finite universes.
    pub universes: Vec<PopulationUniverse>,
    /// The limits the subject's model system runs under.
    pub limits: SubjectRunLimits,
}

#[cfg(feature = "test-support")]
/// A checker-owned observer of a certificate check's phases: it records the
/// phases reached and may stop the check (cancel with `cause`) when one is
/// reached. It replaces a caller-supplied closure (FR-1051 O-7).
#[derive(Clone, Debug)]
pub struct PhaseProbe<P> {
    stop: Option<(Option<P>, P, CancelCause)>,
    reached: Vec<P>,
}

#[cfg(feature = "test-support")]
impl<P: Copy + PartialEq> PhaseProbe<P> {
    /// A probe that only records.
    #[must_use]
    pub fn watching() -> Self {
        Self {
            stop: None,
            reached: Vec::new(),
        }
    }

    /// A probe that cancels the check with `cause` when `phase` is reached.
    #[must_use]
    pub fn stopping_at(phase: P, cause: CancelCause) -> Self {
        Self {
            stop: Some((None, phase, cause)),
            reached: Vec::new(),
        }
    }

    /// A probe that cancels the check with `cause` when `phase` is reached,
    /// but only after `prior` was reached: a phase can recur, and only its
    /// occurrence after `prior` is the one a test means to stop at.
    #[must_use]
    pub fn stopping_after(prior: P, phase: P, cause: CancelCause) -> Self {
        Self {
            stop: Some((Some(prior), phase, cause)),
            reached: Vec::new(),
        }
    }

    /// Whether `phase` was reached after `prior` was.
    #[must_use]
    pub fn has_reached_after(&self, prior: P, phase: P) -> bool {
        self.reached
            .iter()
            .position(|reached| *reached == prior)
            .is_some_and(|first| self.reached[first..].contains(&phase))
    }

    /// The phases reached, in order.
    #[must_use]
    pub fn reached(&self) -> &[P] {
        &self.reached
    }

    /// Whether `phase` was reached.
    #[must_use]
    pub fn has_reached(&self, phase: P) -> bool {
        self.reached.contains(&phase)
    }

    fn observe(&mut self, phase: P, cancel: &Cancel) {
        self.reached.push(phase);
        if let Some((prior, at, cause)) = self.stop {
            let after_prior = prior.is_none_or(|prior| self.reached.contains(&prior));
            if at == phase && after_prior {
                cancel.cancel(cause);
            }
        }
    }
}

/// The `ModelSystem` of one checked package, built by the checker.
pub struct ProbabilityCheckSubject<'p> {
    system: ModelSystem<'p>,
}

type Claims<'c> = &'c [CheckedProbabilisticClaim];
type Check = Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError>;
type Replay = Result<ProbabilityWitnessReplay, ProbabilityWitnessError>;

impl<'p> ProbabilityCheckSubject<'p> {
    fn build(
        input: ModelCheckInput<'p>,
        rest: ProbabilitySubjectInput<'p>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<ModelSystem<'p>, AdmissionFailure> {
        let request = ModelSimulationRequest {
            input,
            packages: rest.packages,
            snapshots: rest.snapshots,
            initial: rest.initial,
            universes: rest.universes,
            limits: rest.limits,
        };
        ModelSystem::new(request, ctx)
    }

    /// The subject constructor of the source route: builds the system from
    /// `package` itself, under the caller's route context.
    ///
    /// # Errors
    /// The admission failure of the state or model.
    pub fn from_checked(
        package: &'p CheckedPackage,
        input: ProbabilitySubjectInput<'p>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        Self::build(ModelCheckInput::source(package), input, ctx).map(|system| Self { system })
    }

    /// The subject constructor of the package route: builds the system from
    /// the admitted package's bare owner, under the caller's route context.
    ///
    /// # Errors
    /// The admission failure of the state or model.
    pub fn from_package(
        owner: &'p PackageModelInput<'p>,
        input: ProbabilitySubjectInput<'p>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, AdmissionFailure> {
        Self::build(owner.input(), input, ctx).map(|system| Self { system })
    }

    /// Settle the exact `on each` profile over the subject built by this
    /// checker; the caller supplies the claim list and never a producer's
    /// `ModelSystem` (FR-1051).
    #[implements("FR-203-AC-29", "FR-875-AC-9", "FR-875-AC-10")]
    #[allow(clippy::too_many_arguments)]
    pub fn on_each_outcome_with_work_scope(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        limits: ProbabilityDocumentLimits,
        max_paths: u64,
        cancel: &Cancel,
        work: Option<&ProbabilityCheck<'_>>,
    ) -> Result<OnEachOutcome, ProbabilityDocumentError> {
        super::document::on_each_outcome_with_work_scope(
            &self.system,
            claims,
            item,
            limits,
            max_paths,
            cancel,
            work,
        )
    }

    /// Rebuild the exact `on each` outcome for an isolated checker process.
    #[implements("FR-203-AC-29", "FR-875-AC-9", "FR-875-AC-10")]
    #[allow(clippy::too_many_arguments)]
    pub fn on_each_outcome(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        limits: ProbabilityDocumentLimits,
        max_paths: u64,
        cancel: &Cancel,
    ) -> Result<OnEachOutcome, ProbabilityDocumentError> {
        super::document::on_each_outcome(&self.system, claims, item, limits, max_paths, cancel)
    }

    /// `check_probability_certificate_document` over this subject.
    ///
    /// # Errors
    /// The checker's document refusals.
    pub fn check_document(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
    ) -> Check {
        super::check_probability_certificate_document(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            cancel,
        )
    }

    /// `check_probability_certificate_document_as` over this subject.
    ///
    /// # Errors
    /// The checker's document refusals.
    pub fn check_document_as(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        role: CertificateRole,
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
    ) -> Check {
        super::check_probability_certificate_document_as(
            &self.system,
            claims,
            item,
            bytes,
            role,
            limits,
            cancel,
        )
    }

    /// Check exact claim bytes against this subject. The typed certificate
    /// can supply a canonical rational only for an identical parsed wire pair.
    ///
    /// # Errors
    /// The same document refusals as [`Self::check_document_as`].
    #[implements("FR-201-AC-11")]
    pub fn check_exact_claim_with_rows(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        certificate: &ExactProbabilityCertificate,
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
    ) -> Check {
        super::document::check_with_certificate_rows(
            &self.system,
            claims,
            item,
            bytes,
            CertificateRole::Claim,
            limits,
            cancel,
            Some(certificate),
        )
    }

    /// The `_with_work_scope` form of [`Self::check_document_as`].
    ///
    /// # Errors
    /// The checker's document refusals.
    #[allow(clippy::too_many_arguments)]
    pub fn check_document_as_with_work_scope(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        role: CertificateRole,
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        work: &ProbabilityCheck<'_>,
    ) -> Check {
        super::check_probability_certificate_document_as_with_work_scope(
            &self.system,
            claims,
            item,
            bytes,
            role,
            limits,
            cancel,
            work,
        )
    }

    /// `check_claim_exact_reachability` over this subject;
    /// `claims` must be the list this subject's system was built from.
    ///
    /// # Errors
    /// `ClaimNotBound` for another claim list; the graph refusals.
    pub fn check_exact_reachability(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        certificate: &ExactProbabilityCertificate,
        limits: super::ExactGraphLimits,
        cancel: &Cancel,
        work: &ProbabilityCheck<'_>,
    ) -> Result<ExactProbabilityCertificateCheck, ExactProbabilityGraphError> {
        super::check_claim_exact_reachability(
            &self.system,
            claims,
            item,
            certificate,
            limits,
            cancel,
            work,
        )
    }

    /// `check_timed_chain_refutation` over this subject: the
    /// refuting chain of an expected-elapsed claim (FR-922 "Behavior").
    ///
    /// # Errors
    /// As `check_timed_chain_refutation`.
    #[allow(clippy::too_many_arguments)]
    pub fn check_timed_chain_refutation(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        work: Option<&ProbabilityCheck<'_>>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        super::check_timed_chain_refutation(&self.system, claims, item, bytes, limits, cancel, work)
    }

    /// `reproduce_timed_chain_refutation` over this subject: the
    /// checker's acceptance of the chain as the token a `refuted` record is
    /// built from.
    ///
    /// # Errors
    /// As `check_timed_chain_refutation`.
    pub fn reproduce_timed_chain_refutation(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        work: Option<&ProbabilityCheck<'_>>,
    ) -> Result<ReproducedTimedChain, ProbabilityDocumentError> {
        super::reproduce_timed_chain_refutation(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            cancel,
            work,
        )
    }

    /// The route a `timed-product/v1` certificate for `claim` must name over
    /// this subject, as the checker establishes it from the checked model
    /// alone (ADR-038 RL-7).
    ///
    /// # Errors
    /// As `timed_certificate_route`.
    #[cfg(feature = "test-support")]
    pub fn timed_certificate_route(
        &self,
        claim: &CheckedProbabilisticClaim,
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
    ) -> Result<super::document::TimedProbabilityRoute, ProbabilityDocumentError> {
        super::document::timed_certificate_route(&self.system, claim, limits, cancel)
    }

    /// The bounded-fair check, observed by `probe`.
    ///
    /// # Errors
    /// The checker's document refusals.
    #[cfg(feature = "test-support")]
    pub fn check_bounded_fair_observing(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        probe: &mut PhaseProbe<BoundedFairProbabilityPhase>,
    ) -> Check {
        super::check_bounded_fair_probability_certificate_observing(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            cancel,
            &mut |phase| probe.observe(phase, cancel),
        )
    }

    /// The cyclic reward check, observed by `probe`.
    ///
    /// # Errors
    /// The checker's document refusals.
    #[cfg(feature = "test-support")]
    pub fn check_cyclic_reward_observing(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        probe: &mut PhaseProbe<RewardProbabilityPhase>,
    ) -> Check {
        super::check_cyclic_reward_probability_certificate_observing(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            cancel,
            &mut |phase| probe.observe(phase, cancel),
        )
    }

    /// The long-run check, observed by `probe`.
    ///
    /// # Errors
    /// The checker's document refusals.
    #[cfg(feature = "test-support")]
    pub fn check_long_run_observing(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        probe: &mut PhaseProbe<LongRunProbabilityPhase>,
    ) -> Check {
        super::check_long_run_probability_certificate_observing(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            cancel,
            &mut |phase| probe.observe(phase, cancel),
        )
    }

    /// The long-run check under caller identity limits.
    ///
    /// # Errors
    /// The checker's document refusals.
    #[cfg(feature = "test-support")]
    pub fn check_long_run_with_identity(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        cancel: &Cancel,
    ) -> Check {
        super::check_long_run_probability_certificate_with_identity(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            identity,
            cancel,
        )
    }

    /// The cyclic MDP check, observed by `probe`.
    ///
    /// # Errors
    /// The checker's document refusals.
    #[cfg(feature = "test-support")]
    pub fn check_cyclic_mdp_observing(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        probe: &mut PhaseProbe<CyclicMdpProbabilityPhase>,
    ) -> Check {
        super::check_cyclic_mdp_probability_certificate_observing(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            cancel,
            &mut |phase| probe.observe(phase, cancel),
        )
    }

    /// The cyclic MDP check under caller identity limits.
    ///
    /// # Errors
    /// The checker's document refusals.
    #[cfg(feature = "test-support")]
    pub fn check_cyclic_mdp_with_identity(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        bytes: &[u8],
        limits: ProbabilityDocumentLimits,
        cancel: &Cancel,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Check {
        super::check_cyclic_mdp_probability_certificate_with_identity(
            &self.system,
            claims,
            item,
            bytes,
            limits,
            cancel,
            identity,
        )
    }

    /// `replay_on_each_witness` over this subject.
    ///
    /// # Errors
    /// The checker's document refusals.
    pub fn replay_on_each_witness(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        evidence: &ProbabilisticCounterexample,
        limits: ProbabilityDocumentLimits,
        max_paths: u64,
        cancel: &Cancel,
    ) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
        super::replay_on_each_witness(
            &self.system,
            claims,
            item,
            evidence,
            limits,
            max_paths,
            cancel,
        )
    }

    /// The `_with_work_scope` form of [`Self::replay_on_each_witness`].
    ///
    /// # Errors
    /// The checker's document refusals.
    #[allow(clippy::too_many_arguments)]
    pub fn replay_on_each_witness_with_work_scope(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        evidence: &ProbabilisticCounterexample,
        limits: ProbabilityDocumentLimits,
        max_paths: u64,
        cancel: &Cancel,
        work: Option<&ProbabilityCheck<'_>>,
    ) -> Result<ProbabilityWitnessReplay, ProbabilityDocumentError> {
        super::replay_on_each_witness_with_work_scope(
            &self.system,
            claims,
            item,
            evidence,
            limits,
            max_paths,
            cancel,
            work,
        )
    }

    /// Replay a negative witness through this subject, whichever route built
    /// it. The package-identity guards of the free entries are redundant here:
    /// the subject owns the one package its system was built from.
    ///
    /// # Errors
    /// The witness refusals.
    pub fn replay_witness(
        &self,
        item: &ObligationIdentity,
        witness: &ProbabilisticCounterexample,
        limits: &ExactProbLimits,
        cancel: &Cancel,
    ) -> Replay {
        self.replay_witness_with_work_scope(item, witness, limits, cancel, None)
    }

    /// The `_with_work_scope` form of [`Self::replay_witness`].
    ///
    /// # Errors
    /// The witness refusals.
    pub fn replay_witness_with_work_scope(
        &self,
        item: &ObligationIdentity,
        witness: &ProbabilisticCounterexample,
        limits: &ExactProbLimits,
        cancel: &Cancel,
        work: Option<&ProbabilityCheck<'_>>,
    ) -> Replay {
        super::witness::replay_witness_owned(
            &self.system,
            item,
            witness,
            limits,
            cancel,
            work,
            #[cfg(feature = "test-support")]
            &mut |_| {},
        )
    }

    /// The witness replay observed by `probe`.
    ///
    /// # Errors
    /// The witness refusals.
    #[cfg(feature = "test-support")]
    pub fn replay_witness_observing(
        &self,
        item: &ObligationIdentity,
        witness: &ProbabilisticCounterexample,
        limits: &ExactProbLimits,
        cancel: &Cancel,
        probe: &mut PhaseProbe<ProbabilityWitnessSemanticPhase>,
    ) -> Replay {
        super::witness::replay_witness_owned(
            &self.system,
            item,
            witness,
            limits,
            cancel,
            None,
            &mut |phase| probe.observe(phase, cancel),
        )
    }

    /// Replay an undefined-witness path through this subject.
    ///
    /// # Errors
    /// The witness refusals.
    pub fn replay_undefined(
        &self,
        item: &ObligationIdentity,
        witness: &ProbabilityUndefinedWitness,
        limits: &ExactProbLimits,
        cancel: &Cancel,
    ) -> Replay {
        self.replay_undefined_with_work_scope(item, witness, limits, cancel, None)
    }

    /// The `_with_work_scope` form of [`Self::replay_undefined`].
    ///
    /// # Errors
    /// The witness refusals.
    pub fn replay_undefined_with_work_scope(
        &self,
        item: &ObligationIdentity,
        witness: &ProbabilityUndefinedWitness,
        limits: &ExactProbLimits,
        cancel: &Cancel,
        work: Option<&ProbabilityCheck<'_>>,
    ) -> Replay {
        super::witness::replay_undefined_owned(
            self.system
                .input()
                .source_probabilistic
                .ok_or(ProbabilityWitnessError::Refused)?
                .claims(),
            &self.system,
            item,
            witness,
            limits,
            cancel,
            work,
        )
    }

    /// The instancing outcome of the claim `item` binds, if its `over` types
    /// have none. `claims` must be the list this subject's system was built
    /// from.
    ///
    /// # Errors
    /// `IdentityMismatch` for another claim list; the claim does not bind, or
    /// the run stopped.
    pub fn instancing(
        &self,
        claims: Claims<'_>,
        item: &ObligationIdentity,
        cancel: &Cancel,
        work: &ProbabilityCheck<'_>,
    ) -> Result<Option<ExactProbabilityCertificateCheck>, ProbabilityDocumentError> {
        let source_claims = self
            .system
            .input()
            .source_probabilistic
            .ok_or(ProbabilityDocumentError::IdentityMismatch)?
            .claims();
        if !std::ptr::eq(source_claims, claims) {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        let claim = bind_claim(claims, item, cancel).map_err(ProbabilityDocumentError::from)?;
        instancing_outcome(&self.system, claim, &mut work.ctx_mut())
            .map_err(ProbabilityDocumentError::from)
    }
}

#[cfg(all(test, feature = "test-support"))]
mod tests {
    use super::PhaseProbe;
    use filament_exact::{Cancel, CancelCause};

    const ADMISSION: u8 = 0;
    const MEMBERSHIP: u8 = 1;
    const ARITHMETIC: u8 = 2;

    /// A probe that stops only at an occurrence after a prior phase: the
    /// arithmetic phase seen before membership does not stop it, the one
    /// after does, and the stop carries the named cause.
    #[test]
    fn stopping_after_stops_only_at_the_phase_that_follows_the_prior_phase() {
        let cancel = Cancel::new();
        let mut probe = PhaseProbe::stopping_after(MEMBERSHIP, ARITHMETIC, CancelCause::Deadline);
        probe.observe(ADMISSION, &cancel);
        probe.observe(ARITHMETIC, &cancel);
        assert_eq!(cancel.cause(), None, "arithmetic before membership");
        assert!(!probe.has_reached_after(MEMBERSHIP, ARITHMETIC));
        probe.observe(MEMBERSHIP, &cancel);
        assert_eq!(cancel.cause(), None, "membership alone");
        probe.observe(ARITHMETIC, &cancel);
        assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
        assert!(probe.has_reached_after(MEMBERSHIP, ARITHMETIC));
        assert_eq!(
            probe.reached(),
            &[ADMISSION, ARITHMETIC, MEMBERSHIP, ARITHMETIC]
        );
    }

    /// `stopping_at` stops at the first occurrence of its phase.
    #[test]
    fn stopping_at_stops_at_the_first_occurrence() {
        let cancel = Cancel::new();
        let mut probe = PhaseProbe::stopping_at(ARITHMETIC, CancelCause::Requested);
        probe.observe(ADMISSION, &cancel);
        assert_eq!(cancel.cause(), None);
        probe.observe(ARITHMETIC, &cancel);
        assert_eq!(cancel.cause(), Some(CancelCause::Requested));
    }
}
