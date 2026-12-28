// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-358 data shared by the scalar agreement and composite parity owners.

use filament_exact::{Bounds, NodeKey, Origin, Stop, StorageBudget, ValueLimits};
use filament_semantic_value::declaration::EqualityOperator;
use fsl_foundation::bound::ProofBound;
use fsl_foundation::diagnostic::Code;
use fsl_package_base::ObligationIdentity;

use crate::witness::WitnessValue;

/// One equality evaluation's outcome: the verdict under the claimed
/// operator and, when its producer counted one, the occurrence-pair count
/// (FSpec FR-149).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EqualityOutcome {
    /// The verdict under the claimed operator: `NotEqual` negates `Equal`.
    pub equal: bool,
    /// The occurrence-pair count the producer reported, counted with no early
    /// exit after an unequal pair. Diagnostic only and never compared
    /// (FR-358): FSL's bounded exact evaluation reports none.
    pub pair_count: Option<u64>,
}

impl EqualityOutcome {
    /// Whether two outcomes agree: the verdicts are equal. The pair count is
    /// diagnostic and never compared (FR-358, FSpec FR-149).
    pub fn agrees(&self, other: &Self) -> bool {
        self.equal == other.equal
    }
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

/// SHA-256 identity of the producer-retained emitted source artifact.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EmittedSourceDigest([u8; 32]);

impl EmittedSourceDigest {
    /// The SHA-256 identity of the exact retained emitted source artifact.
    ///
    /// This is an in-process identity supplied by the producer from the
    /// artifact it retained for execution. It is not a digest of the checked
    /// FSL package or of a legacy selector/record.
    pub const fn from_sha256(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// The exact emitted-source SHA-256 bytes.
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// A composite equality-parity claim (FR-358): what CG FR-033 builds for a
/// `bounded_shadow` item, field for field.
#[derive(Debug)]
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
    pub limits: ValueLimits,
    /// SHA-256 identity of the exact retained emitted source artifact, once
    /// the proof runner has retained it. A pre-run claim carries `None`; a
    /// classified execution receipt must bind `Some` to the staged bytes.
    pub emitted_source: Option<EmittedSourceDigest>,
}

/// The falsified item's evidence: the operands CG decoded from the
/// falsifying draw and what CG and the driver observed at them.
#[derive(Debug, Eq, PartialEq)]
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

impl FalsifiedParity {
    /// A copy of this evidence, its operands copied under the caller's
    /// bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying an operand raised.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        let [left, right] = &self.operands;
        Ok(Self {
            operands: [
                left.checked_copy(bounds, storage)?,
                right.checked_copy(bounds, storage)?,
            ],
            shadow: self.shadow,
            native: self.native.clone(),
            refinement: self.refinement,
        })
    }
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
#[derive(Debug, Eq, PartialEq)]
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
#[derive(Debug, Eq, PartialEq)]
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
    pub limits: ValueLimits,
    /// SHA-256 identity of the exact retained emitted source artifact, when
    /// the claim's proof artifact was available to this report.
    pub emitted_source: Option<EmittedSourceDigest>,
    /// The FR-070 text bytes of a falsified item's operands, counted under
    /// the caller's bounds when the identity was built.
    operand_text_bytes: usize,
}

impl CompositeIdentity {
    /// The identity of `claim` over `evidence`, for the request carrying
    /// `obligation`; the harness bounds are copied under the caller's
    /// bounds and storage.
    ///
    /// # Errors
    /// The kernel stop copying a harness bound raised.
    pub fn new(
        obligation: ObligationIdentity,
        claim: &CompositeParityClaim,
        evidence: CompositeEvidence,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut harness_bounds = Vec::new();
        harness_bounds
            .try_reserve_exact(claim.harness_bounds.len())
            .map_err(|_| {
                Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: claim
                        .harness_bounds
                        .len()
                        .saturating_mul(core::mem::size_of::<ProofBound>()),
                })
            })?;
        for bound in &claim.harness_bounds {
            harness_bounds.push(bound.checked_copy(bounds, storage)?);
        }
        let mut operand_text_bytes = 0_usize;
        if let CompositeEvidence::Falsified(falsified) = &evidence {
            for operand in &falsified.operands {
                operand_text_bytes =
                    operand_text_bytes.saturating_add(operand.value_text_len(bounds, storage)?);
            }
        }
        Ok(Self {
            obligation,
            node: claim.node.clone(),
            occurrence: claim.occurrence.clone(),
            operator: claim.operator,
            obligation_kind: claim.obligation_kind.clone(),
            harness_bounds,
            evidence,
            limits: claim.limits,
            emitted_source: claim.emitted_source,
            operand_text_bytes,
        })
    }

    /// Bytes this identity adds to an encoded record beyond its fixed size:
    /// the obligation and node identities, the kind, the bounds and
    /// the operands.
    pub(crate) fn measured_bytes(&self) -> usize {
        3 * 32
            + self.occurrence.role().as_str().len()
            + self.obligation_kind.len()
            + self
                .harness_bounds
                .iter()
                .map(|bound| crate::witness::finite_bound_bytes(bound.bound()))
                .sum::<usize>()
            + match &self.evidence {
                CompositeEvidence::Falsified(falsified) => {
                    self.operand_text_bytes
                        .saturating_add(match &falsified.native {
                            NativeParityObservation::Incomplete(cause)
                            | NativeParityObservation::ExecutionFault(cause) => {
                                cause.as_str().len()
                            }
                            NativeParityObservation::Completed(_)
                            | NativeParityObservation::Refused(_) => 0,
                        })
                }
                CompositeEvidence::Verified(_) => 0,
            }
    }
}
