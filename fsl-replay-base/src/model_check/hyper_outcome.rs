// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176, FR-177, FR-178 Outputs (ADR-023 HV-1 to HV-8): what an EN-1 run over
//! an HP-1, HP-2, HP-3 or HP-6 item returns, which FR-182 settles.
//!
//! It is FR-126's [`ModelCheckOutcome`](crate::model_check::outcome::ModelCheckOutcome) for a hyper
//! item: `Violated` carries a [`HyperCounterexample`], and `Undecided` the two
//! causes FR-182 adds, `MatchUndetermined` and `VacuousMatch`. Holding outcomes
//! carry product-closure certificates for independent core checking before
//! `settle_hyper_check` certifies a proof.

use filament_checked::model::hyper::HyperForm;

use crate::model_check::hyper_counterexample::HyperCounterexample;
use crate::model_check::outcome::AppliedReduction;
use crate::model_check::outcome::{RunStats, UndecidedCause};
use crate::proof_result::SymmetryBrokenCause;
use crate::result::terminal_data::IncompleteCause;
use filament_checked::key::DeclarationKey;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::ReductionKind;

/// Why a request's reduction settled the item (FR-174 "Preservation rows",
/// "Key symmetry and state constraints").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HyperReductionCause {
    /// ADR-023 §5's row for the item's form reads "no" for the reduction
    /// (V-6 `ReductionNotPreserving`).
    NotPreserving {
        /// The first selected reduction the table refuses.
        reduction: ReductionKind,
        /// The item's form.
        form: HyperForm,
    },
    /// The row reads "yes" but this engine does not offer the reduction for
    /// a hyper item (V-8).
    Unsupported {
        /// The first selected reduction not offered.
        reduction: ReductionKind,
    },
    /// The initial states are not closed under a selected symmetry
    /// declaration's group (V-6 `SymmetryBroken`); settled before any state
    /// is expanded.
    SymmetryBroken {
        /// The declaration's population.
        population: DeclarationKey,
        /// Why.
        cause: SymmetryBrokenCause,
    },
    /// The run completed with no counterexample and stored boundary states of
    /// its state constraint (V-6 `ConstraintReached`): a cut state may hide a
    /// violation.
    ConstraintReached {
        /// The product states a successor was cut at, summed over the item's
        /// instances.
        boundary_states: u64,
    },
}

/// What a V-5 bound covers (FR-182: a V-5 record states it).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BoundCovers {
    /// HP-2: no counterexample whose lasso has at most `depth` joint steps
    /// (ADR-023 HV-3).
    JointSteps,
    /// HP-3: every product state through depth `depth` was created and those
    /// shallower were expanded, and none of them settles a counterexample.
    /// It is not a bound on joint steps: the universal lasso of a
    /// `WitnessExhausted` counterexample is rotated to its canonical form
    /// (FR-177) and can be shorter than the product depth it was found at.
    ProductDepth,
    /// HP-6: no counterexample of at most `depth` moves, a skip move counting
    /// as one (ADR-023 PA-5).
    Moves,
}

/// The complete scope a reduced holding hyper run established.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HyperReducedScope {
    /// The infinite product, whose core closure certificates are required
    /// unless a selected key symmetry has no core checker.
    Product,
    /// Every orbit of closed finite execution tuples (FR-173), requiring no
    /// infinite-product closure certificate.
    ClosedExecutions,
}

/// One EN-1 run's outcome over an HP-1, HP-2, HP-3 or HP-6 item.
#[derive(Debug)]
pub enum HyperOutcome {
    /// Every reachable product state was examined and no fair accepting
    /// cycle (HP-2) or fair cycle with an empty witness set (HP-3) exists
    /// (V-1), with each binding's FR-163 certificate.
    Holds {
        /// Each object binding's independently checkable closed product.
        certificates: Vec<crate::model_check::outcome::ProductClosureCertificate>,
        /// The run's counts.
        stats: RunStats,
    },
    /// Every member of the reduced scope was examined and no violation exists
    /// (V-1 under ADR-023 CS-5). An infinite product under copy-swap carries each
    /// binding's FR-163 certificate; a key symmetry has no core checker and
    /// stays uncertified. Closed finite tuples use FR-173's complete scope.
    HoldsReduced {
        /// Each object binding's independently checkable reduced product.
        certificates: Vec<crate::model_check::outcome::ProductClosureCertificate>,
        /// Whether completeness is over the infinite product or a quotient of
        /// closed finite executions (FR-173).
        scope: HyperReducedScope,
        /// The applied reductions: a key symmetry, then the copy group's swap.
        reductions: Vec<AppliedReduction>,
        /// The run's counts.
        stats: RunStats,
    },
    /// The native product search completed and held without materializing
    /// optional product-closure certificates.
    HoldsProductUnchecked {
        /// Reductions applied by the native product search, absent for a full scope.
        reductions: Option<Vec<AppliedReduction>>,
        /// The run's counts.
        stats: RunStats,
    },
    /// Every tuple of closed finite executions the event-position clause ranges
    /// over was read and the body held on each matched one (FR-173 "Event-position
    /// form"): the decision scope is complete and closed, so no product-closure
    /// certificate stands between the run and its proof.
    HoldsClosed {
        /// The run's counts.
        stats: RunStats,
    },
    /// A step relation (FR-179) held on every tuple of the reachable transitions
    /// the run read. No FR-163 certificate was supplied for independent checking,
    /// so FR-182 settles it `incomplete` with `certificate-unchecked`.
    HoldsUnchecked {
        /// The run's counts.
        stats: RunStats,
    },
    /// An inexact fingerprint search completed without decisive evidence.
    /// It carries no proof basis, certificate, refutation, or trap.
    FingerprintComplete {
        /// The selected fingerprint width, in bits.
        fingerprint_bits: u8,
        /// The exact 32-byte HMAC seed.
        fingerprint_seed: [u8; 32],
        /// Every canonical-key input occurrence, including repeats.
        fingerprint_key_inputs: u64,
        /// The completed search's counts.
        stats: RunStats,
    },
    /// The request's reductions settled the item (V-6, V-8).
    Reduction {
        /// Why.
        cause: HyperReductionCause,
        /// The run's counts: none.
        stats: RunStats,
    },
    /// The canonical concrete counterexample (V-4).
    Violated {
        /// The counterexample.
        counterexample: Box<HyperCounterexample>,
        /// The run's counts.
        stats: RunStats,
    },
    /// The run completed every move up to its search horizon with no
    /// counterexample (V-5, ADR-023 HV-3).
    BoundReached {
        /// The horizon `max_depth`.
        depth: u64,
        /// What the horizon covers.
        covers: BoundCovers,
        /// The run's counts.
        stats: RunStats,
    },
    /// The run decided nothing (V-6).
    Undecided {
        /// Why.
        cause: UndecidedCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// The semantic family itself was incomplete; no execution bound or
    /// interruption stopped the run.
    Incomplete {
        /// Why the semantic result could not be established.
        cause: IncompleteCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// A run budget or cancellation stopped the run before it completed its
    /// method (V-7).
    Stopped {
        /// The named bound, deadline or cancellation that stopped the run.
        stop: StopRecord,
        /// The run's counts.
        stats: RunStats,
    },
}

impl HyperOutcome {
    /// The run's counts.
    pub fn stats(&self) -> RunStats {
        match self {
            Self::Holds { stats, .. }
            | Self::HoldsClosed { stats, .. }
            | Self::HoldsProductUnchecked { stats, .. }
            | Self::HoldsUnchecked { stats, .. }
            | Self::FingerprintComplete { stats, .. }
            | Self::HoldsReduced { stats, .. }
            | Self::Reduction { stats, .. }
            | Self::Violated { stats, .. }
            | Self::BoundReached { stats, .. }
            | Self::Undecided { stats, .. }
            | Self::Incomplete { stats, .. }
            | Self::Stopped { stats, .. } => *stats,
        }
    }
}
