// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-358 data shared by the scalar agreement and composite parity owners.

use filament_exact::{NodeKey, Origin, ScalarLimits};
use filament_semantic_value::declaration::EqualityOperator;
use fsl_foundation::bound::ProofBound;
use fsl_foundation::diagnostic::Code;
use fsl_package_base::ObligationIdentity;

use fsl_replay_base::witness::WitnessValue;

/// One equality evaluation's outcome: the verdict under the claimed
/// operator and the occurrence-pair count, counted with no early exit after
/// an unequal pair (FSpec FR-149).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EqualityOutcome {
    /// The verdict under the claimed operator: `NotEqual` negates `Equal`.
    pub equal: bool,
    /// The occurrence-pair count.
    pub pair_count: u64,
}

/// The driver's descriptor of why a native run stopped, carried verbatim and
/// counted by the proof envelope's encoded-size bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativeCause(String);

impl NativeCause {
    /// The driver's descriptor `descriptor`.
    pub fn new(descriptor: String) -> Self {
        Self(descriptor)
    }

    /// The descriptor, as the driver gave it.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// The driver's observation of the proved generated artifact at the falsifying
/// operands, under the original limits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeParityObservation {
    /// The artifact completed this equality outcome.
    Completed(EqualityOutcome),
    /// The artifact refused with this code.
    Refused(Code),
    /// The artifact's run stopped at a limit. A generated-artifact fault.
    Incomplete(NativeCause),
    /// The artifact's run failed. A generated-artifact fault.
    ExecutionFault(NativeCause),
}

/// What the native refinement run (CG FR-028) found about the shadow against
/// the production code. CG's `bounded_shadow` strengths map onto it with
/// none retired: `shadow_proved_refinement_exhaustive` is `Exhausted`,
/// `_sampled` and `_not_run` are `NotExhausted`, `_inconclusive` is
/// `CeilingReached` and `refinement_failed` is `Disagreed`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Refinement {
    /// It compared the whole bounded domain, and they agree.
    Exhausted,
    /// They agree where it compared, but it did not compare the whole
    /// domain, or it did not run.
    NotExhausted,
    /// It stopped at a ceiling before it finished.
    CeilingReached,
    /// It found the shadow and the production code disagree.
    Disagreed,
}

/// A composite equality-parity claim (FR-358): what CG FR-033 builds for a
/// `bounded_shadow` item, field for field.
#[derive(Clone, Debug)]
pub struct CompositeParityClaim {
    /// The claimed equality node, by its node identity in the original
    /// package.
    pub node: NodeKey,
    /// The claimed occurrence of the node in the selected function's body:
    /// a node shared by two occurrences is two obligations.
    pub occurrence: Origin,
    /// The claimed operation.
    pub operator: EqualityOperator,
    /// The CG `ObligationKind` wire string in the obligation identity's
    /// preimage.
    pub obligation_kind: String,
    /// The bounds the harness ran, each keyed by its domain: a parameter
    /// node id and the child-index path into its type.
    pub harness_bounds: Vec<ProofBound>,
    /// The accounting limits the exact evaluation runs under, retained from
    /// the proving run.
    pub limits: ScalarLimits,
}

/// The falsified item's evidence: the operands CG decoded from the
/// falsifying draw and what CG and the driver observed at them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FalsifiedParity {
    /// The left and right operands, in FR-070's forms.
    pub operands: [WitnessValue; 2],
    /// The retained shadow comparison at those operands.
    pub shadow: EqualityOutcome,
    /// The driver's observation of the same proved generated artifact at
    /// those operands under the original limits.
    pub native: NativeParityObservation,
    /// The refinement evidence of the same harness.
    pub refinement: Refinement,
}

/// The verified item's evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VerifiedShadow {
    /// The SUCCESS count of the verified run.
    pub success_checks: u32,
    /// The refinement evidence of the verified harness.
    pub refinement: Refinement,
}

/// The observation a claim was made over: a falsified item's evidence or a
/// verified item's.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompositeEvidence {
    /// A falsified item: operands, shadow, native observation, refinement.
    Falsified(Box<FalsifiedParity>),
    /// A verified item: SUCCESS count and refinement.
    Verified(VerifiedShadow),
}

impl CompositeEvidence {
    /// The refinement evidence of the harness.
    pub fn refinement(&self) -> Refinement {
        match self {
            Self::Falsified(falsified) => falsified.refinement,
            Self::Verified(verified) => verified.refinement,
        }
    }
}

/// The identity of the claim a replay settles: everything the request, the
/// claim and the observation fixed. It is built before anything is decoded,
/// so every outcome of the replay carries it in full, a refusal included. A
/// consumer checks `report.claim()` equals [`CompositeIdentity::new`] over
/// what it sent.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositeIdentity {
    /// The obligation the claim replays, as the request carried it.
    pub obligation: ObligationIdentity,
    /// The claimed equality node.
    pub node: NodeKey,
    /// The claimed occurrence of the node.
    pub occurrence: Origin,
    /// The claimed operation.
    pub operator: EqualityOperator,
    /// The CG `ObligationKind` wire string.
    pub obligation_kind: String,
    /// The bounds the harness ran.
    pub harness_bounds: Vec<ProofBound>,
    /// The observation, as supplied: the operands, shadow, native
    /// observation and refinement of a falsified item, or the SUCCESS count
    /// and refinement of a verified one.
    pub evidence: CompositeEvidence,
    /// The limits the exact evaluation runs under.
    pub limits: ScalarLimits,
}

impl CompositeIdentity {
    /// The identity of `claim` over `evidence`, for the request carrying
    /// `obligation`.
    pub fn new(
        obligation: ObligationIdentity,
        claim: &CompositeParityClaim,
        evidence: CompositeEvidence,
    ) -> Self {
        Self {
            obligation,
            node: claim.node.clone(),
            occurrence: claim.occurrence.clone(),
            operator: claim.operator,
            obligation_kind: claim.obligation_kind.clone(),
            harness_bounds: claim.harness_bounds.clone(),
            evidence,
            limits: claim.limits,
        }
    }

    /// Bytes this identity adds to an encoded record beyond its fixed size:
    /// the obligation and node identities, the kind, the bounds and
    /// the operands.
    pub(crate) fn measured_bytes(&self) -> usize {
        2 * 32
            + self.occurrence.role().as_str().len()
            + self.obligation_kind.len()
            + self
                .harness_bounds
                .iter()
                .map(|bound| fsl_replay_base::witness::finite_bound_bytes(bound.bound()))
                .sum::<usize>()
            + match &self.evidence {
                CompositeEvidence::Falsified(falsified) => falsified
                    .operands
                    .iter()
                    .map(WitnessValue::value_text_len)
                    .fold(0, usize::saturating_add)
                    .saturating_add(match &falsified.native {
                        NativeParityObservation::Incomplete(cause)
                        | NativeParityObservation::ExecutionFault(cause) => cause.as_str().len(),
                        NativeParityObservation::Completed(_)
                        | NativeParityObservation::Refused(_) => 0,
                    }),
                CompositeEvidence::Verified(_) => 0,
            }
    }
}

