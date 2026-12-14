// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain replay subject records shared by the certificate checker and engine
//! crates (FR-1051, ADR-039).

use filament_exact::ScalarLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::ProtocolSubjectData;
use fsl_eval::simulation::model::{
    ExpansionLimits, PackageModelInput, PopulationUniverse, ReferenceBudget,
};
use fsl_foundation::bound::ProofBound;
use fsl_package_base::{CheckedPackage, EmitLimits};
use fsl_package_read::source_read::SourceRead;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};
use ix_trace_rs::implements;

/// The original item-scoped clock choice, separate from package emission rows.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SettlementClockSelection {
    /// Use the selected owner's admitted native reading, never an empty fallback.
    RetainedNative,
    /// The complete original configured rows for this item, in admitted order.
    Configured(Vec<fsl_package_base::TemporalClockSelection>),
}

impl SettlementClockSelection {
    /// The explicitly selected rows, excluding package acquisition metadata.
    pub fn rows(&self) -> &[fsl_package_base::TemporalClockSelection] {
        match self {
            Self::RetainedNative => &[],
            Self::Configured(rows) => rows,
        }
    }
}

/// The subject members FR-128's request names beside FR-098's: the initial
/// states (documents of the byte provision), the universes, and the
/// per-expansion candidate bound the subject was checked under.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelTraceSubject {
    /// The subject's initial-state snapshots, in subject order.
    pub initial: Vec<DocumentRef>,
    /// The subject's universes.
    pub universes: Vec<PopulationUniverse>,
    /// The subject's expansion limits.
    pub expansion: ExpansionLimits,
    /// FR-237: the timed reading the counterexample was found under; `None`
    /// for an untimed subject, whose replay refuses every delay.
    pub timed: Option<TimedReplay>,
    /// The item's selected `stutter_closure` (FSpec FR-368), read from the
    /// admitted item's obligation identity: the only authority for accepting
    /// FSpec FR-364's `closure-stutter` step. An untimed ordinary model
    /// subject of a liveness item sets it; every other subject leaves it
    /// `false`.
    pub stutter_closure: bool,
}

/// FR-237: the timed reading of a model subject a replay re-executes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimedReplay {
    /// The alias of the model whose time source and timed model the
    /// subject is read under (FR-230), as `TimedSystem::new` names it.
    pub model: String,
    /// The bounds of the fresh exploration of a finite violation's endpoint
    /// or a non-local time-lock (FR-101's `max_states` and
    /// `max_transitions`).
    pub exploration: fsl_eval::simulation::ExplorationLimits,
    /// The bound on a state's live clocks the counterexample was found
    /// under (FSpec FR-415, `model_check.max_clocks`).
    pub max_clocks: std::num::NonZeroU64,
    /// Whether the evidence was produced by the integer-clock reading
    /// selected by EN-1's `digital-clocks` method.
    pub digital: bool,
}

/// FR-120's caller-supplied subject members other than the checked package.
///
/// The provider and analyze operations combine this value with the package
/// and their limits to admit one model system before running any item; a
/// check entry combines it with a [`SubjectPackage`] and
/// [`SubjectRunLimits`] in a [`CheckedSubject`].
#[derive(Clone)]
pub struct SubjectBinding<'a> {
    /// FR-056's domain package input.
    pub packages: &'a ModelPackageInput,
    /// The snapshot documents selected by `initial`.
    pub snapshots: &'a DocumentProvision,
    /// Initial states selected from `snapshots`, in request order.
    pub initial: Vec<DocumentRef>,
    /// Original ordered universe snapshot selections, before population binding.
    pub universe_selectors: Vec<DocumentRef>,
    /// The finite key sets for the subject's populations.
    pub universes: Vec<PopulationUniverse>,
}

/// The limits a checked subject's model system runs under: FR-106's
/// normalization and document limits, the per-expansion candidate bound,
/// the evaluation meter and the emission ceiling.
#[derive(Clone, Copy, Debug)]
pub struct SubjectRunLimits {
    /// The normalization limits FR-106 admission takes.
    pub normalization: ModelNormalizationLimits,
    /// FR-106's document limits.
    pub observation: ObservationLimits,
    /// The per-expansion candidate bound.
    pub expansion: ExpansionLimits,
    /// The evaluation meter budget; each clause evaluation gets a fresh meter.
    pub meter: ScalarLimits,
    /// The ceiling on the canonical bytes of each package emission the
    /// subject's analysis makes (`emit.output_bytes`, FR-264 Behavior 5).
    pub emit: EmitLimits,
}

/// The checked package a subject is over, by route.
#[derive(Clone, Copy)]
pub enum SubjectPackage<'p> {
    /// The source route (FR-531): the checked package and, where the run
    /// holds one, its strict read of the package's own emission. The read
    /// is a hint the checker validates against the package before use
    /// (`SourceRead::admitted_for`); without it, or when it does not stand
    /// for this package, the package is emitted and read back.
    Source {
        /// The checked package.
        package: &'p CheckedPackage,
        /// The run's held strict read, if any.
        read: Option<SourceRead<'p>>,
    },
    /// The package route (FR-940): the owner of the admitted package's
    /// tables.
    Package(&'p PackageModelInput<'p>),
}

/// A check entry's model subject: the package handle, the binding, the
/// limits and the ADR-014 B-4 proof bounds the item is qualified by.
#[derive(Clone)]
pub struct CheckedSubject<'a> {
    /// The checked package the subject is over.
    pub package: SubjectPackage<'a>,
    /// The caller-supplied subject members.
    pub binding: SubjectBinding<'a>,
    /// The limits its model system runs under.
    pub limits: SubjectRunLimits,
    /// The proof bounds the item is qualified by.
    pub proof_bounds: Vec<ProofBound>,
    /// The original invocation's resource ledger, when one is in use.
    /// It grants no declaration or evaluator authority.
    pub reference_budget: Option<ReferenceBudget>,
}

/// The native checked owner and per-alias bindings of a hyper or relation item.
/// The checker resolves semantic clause and alias facts from `claim`.
#[derive(Clone)]
pub struct CheckedProductSubject<'a> {
    /// Original model inputs, one per alias in declaration order.
    pub subjects: Vec<CheckedSubject<'a>>,
    /// The authored occurrence within their common checked owner.
    pub claim: OccurrenceKey,
    /// Original bound for rebuilding admitted package temporal positions.
    pub position_limit: u64,
}

/// A check entry's protocol subject (FR-205, ADR-027 PS-1): a
/// [`CheckedSubject`] together with one protocol clause of its package and
/// the clause's bindings, all plain data.
#[implements("FR-1051-AC-4")]
pub type ProtocolCheckSubject<'a> = ProtocolSubjectData<CheckedSubject<'a>>;
