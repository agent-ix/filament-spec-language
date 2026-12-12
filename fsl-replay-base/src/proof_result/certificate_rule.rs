// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rule vocabulary of a certificate rejection, which an `inconclusive`
//! cause holds. `certificate_locus` holds the table of the loci each rule is
//! listed at.

use ix_trace_rs::implements;
use serde::Serialize;

/// FR-338 and FR-314's finite certificate rejection rule vocabulary.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CertificateRule {
    /// A hyper product member has an undefined letter or match.
    UndefinedMember,
    /// A hyper product member violates the checked form.
    ViolatingMember,
    /// A probability value fails its recomputed Bellman condition (FR-201).
    InequalityFails,
    /// The probability at the initial state misses the claim bound (FR-201).
    ThresholdMissed,
    /// An initial product state is missing.
    InitialMissing,
    /// A reached successor is missing.
    SuccessorMissing,
    /// A reached state is bad for the checked item.
    BadState,
    /// The components do not partition the reached closure.
    NotPartition,
    /// An edge goes to an earlier component.
    BackwardEdge,
    /// A component witness does not hold.
    WitnessFails,
    /// A carried query differs from the core's expected query.
    QueryMismatch,
    /// The certificate shape differs from the proof basis.
    ShapeMismatch,
    /// A checked proof step does not follow from its premises.
    ProofStepInvalid,
    /// The proof does not conclude a refutation.
    NotRefutation,
    /// A certificate's entries are unsorted, duplicated, out of range or of
    /// the wrong domain (FR-163, FR-169), found before any recomputation.
    Malformed,
    /// A claim predicate is undefined or refused at a closure state
    /// (FR-169).
    PredicateUndefined,
    /// A state that needs a rank has none (FR-169).
    RankMissing,
    /// A rank is not the distance it claims (FR-169).
    RankBroken,
    /// An edge of `H` does not go to a node earlier in the order (FR-169).
    OrderBroken,
    /// A node's path count is not the one its successors give (FR-169).
    CountBroken,
    /// A concrete initial state does not pass `check_initial` with the
    /// position the simulation certificate lists for it (FR-149).
    InitialMismatch,
    /// A position's recomputed concrete successors are not the listed
    /// edges' transitions, in canonical order (FR-149).
    SuccessorsDiffer,
    /// `check_step` does not pass a listed edge (FR-149).
    StepFails,
    /// A passing edge's post position or `Taken` differs from the listed
    /// edge's (FR-149).
    PostDiffers,
    /// A liveness certificate's non-Zeno premise is absent, unexpected or
    /// differs from the checker's recomputation (FR-245).
    NonZenoMismatch,
    /// A task-product certificate node the checker's recomputation does not
    /// reach from `initials` (FSpec FR-418).
    UnreachedNode,
    /// A task-product certificate edge the checker's recomputation does not
    /// produce (FSpec FR-418).
    ExtraEdge,
    /// A rule of a hybrid solver's certificate (FSpec FR-652 "Rule
    /// names"), written with that spelling.
    #[serde(untagged)]
    Hybrid(Rule),
}

/// FSpec FR-652 "Rule names": the 17 spellings of a rejection.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Rule {
    /// A box lacks a variable, names an unknown one or has `lower > upper`.
    BoxShape,
    /// `inductive-enclosure` rule (a): the initial states lie in the boxes.
    A,
    /// `inductive-enclosure` rule (b): each box is forward invariant.
    B,
    /// `inductive-enclosure` rule (c): each transition's post image lies in its target's box.
    C,
    /// `inductive-enclosure` rule (d): the claim holds over every box.
    D,
    /// `flowpipe`: the first boxes cover the initial states.
    Initial,
    /// `flowpipe`: a step's a-priori box encloses its tube.
    Picard,
    /// `flowpipe`: a step's box contains its predecessor's advance.
    Successor,
    /// `flowpipe`: a transition that can fire has its jump step.
    Jump,
    /// `flowpipe`: the steps cover the entry's horizon, jumps and exhaustive dimensions.
    Coverage,
    /// `flowpipe`: the claim is definitely true over the readings.
    Claim,
    /// `validated-witness`: the first box contains the trace's start.
    WitnessStart,
    /// `validated-witness`: a step satisfies the Picard condition.
    WitnessPicard,
    /// `validated-witness`: the flow is decided uniquely over each step.
    WitnessUnique,
    /// `validated-witness`: a jump step takes its transition definitely.
    WitnessGuard,
    /// `validated-witness`: a decisive reading shows the violation.
    WitnessViolation,
    /// The item's work limit stopped the check.
    WorkLimit,
}

impl Rule {
    /// The rule's spelling.
    pub const fn spelling(self) -> &'static str {
        match self {
            Self::BoxShape => "box-shape",
            Self::A => "a",
            Self::B => "b",
            Self::C => "c",
            Self::D => "d",
            Self::Initial => "initial",
            Self::Picard => "picard",
            Self::Successor => "successor",
            Self::Jump => "jump",
            Self::Coverage => "coverage",
            Self::Claim => "claim",
            Self::WitnessStart => "witness-start",
            Self::WitnessPicard => "witness-picard",
            Self::WitnessUnique => "witness-unique",
            Self::WitnessGuard => "witness-guard",
            Self::WitnessViolation => "witness-violation",
            Self::WorkLimit => "work-limit",
        }
    }
}

impl serde::Serialize for Rule {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.spelling())
    }
}

impl Rule {
    /// Whether the rule is one of a proof certificate's eleven, the only
    /// hybrid rules FSpec FR-331 admits in a `certificate-rejected` cause.
    /// `work-limit` settles `incomplete`, and a `validated-witness` rule is
    /// recorded on the certificate record, never as a result cause.
    #[implements("FR-338-AC-13")]
    pub const fn is_proof_rule(self) -> bool {
        match self {
            Self::BoxShape
            | Self::A
            | Self::B
            | Self::C
            | Self::D
            | Self::Initial
            | Self::Picard
            | Self::Successor
            | Self::Jump
            | Self::Coverage
            | Self::Claim => true,
            Self::WitnessStart
            | Self::WitnessPicard
            | Self::WitnessUnique
            | Self::WitnessGuard
            | Self::WitnessViolation
            | Self::WorkLimit => false,
        }
    }
}
