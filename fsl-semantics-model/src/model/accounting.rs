// SPDX-License-Identifier: AGPL-3.0-or-later
//! `ModelNormalizationLimitsV1`: size and discrete visit limits, and the
//! incomplete record for FR-150 normalization. These bounds belong to model
//! normalization and are independent of the kernel's value limits.

use filament_exact::{Cancel, Stop};
use ix_trace_rs::implements;

/// `ModelNormalizationLimitsV1`. Every member is required; zero is a real
/// limit and never means unlimited.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ModelNormalizationLimits {
    /// High-water count of decoded declaration records.
    pub declaration_records: u64,
    /// High-water count of derivation facts.
    pub derivation_facts: u64,
    /// High-water count of effective declarations.
    pub effective_declarations: u64,
    /// High-water count of dispatch candidates.
    pub dispatch_candidates: u64,
    /// Cumulative work units.
    pub steps: u64,
    /// Ceiling on the `supertypes` edges one walk follows, charged before
    /// each edge is followed: one conformance walk (FR-082), or
    /// normalization's one pass over the direct supertype edges, each counted
    /// once however many paths reach its target (a type on or below a cycle
    /// is explored by path, one walk per type). Under multiple
    /// supertypes it counts the walk's closure, never a chain depth, and
    /// each walk starts a fresh count. A target or ancestor `n` edges up a
    /// chain is reached at `ancestor_steps == n`. Applies to normalization
    /// and to every conformance, dispatch-applicability, dominance and
    /// systems-flow check that owns a `NormalizationSteps`. Reaching it refuses
    /// `ModelRefusalCause::AncestorSteps` naming this bound.
    pub ancestor_steps: u64,
    /// Ceiling on the `redefines` edges one dispatch-family link follows,
    /// charged before each edge is followed and counted over all the link's
    /// walks together (FR-083): the family enumeration of
    /// `dispatch::link_dispatch` and the effective-precondition walks of
    /// `check::checked_dispatch_operation`, each distinct edge once. It
    /// counts edges, never a chain depth: a linear chain of `n`
    /// redefinitions is admitted at `family_steps == n`. A denied edge stops
    /// the family enumeration `Incomplete`; an effective-precondition walk
    /// refuses `ModelRefusalCause::FamilySteps`. Both name this bound.
    pub family_steps: u64,
    /// The byte limit one domain package document is read under
    /// (`intake.input_bytes`, FR-260): it rides here so every stage that
    /// admits a package carries it with the other model limits.
    pub intake: fsl_foundation::IntakeLimits,
}

/// NFR-012's finite default ceilings, which a caller may raise or
/// lower field by field. `spec/non-functional/NFR-012-*.md` states each
/// value and its derivation.
impl Default for ModelNormalizationLimits {
    fn default() -> Self {
        Self {
            declaration_records: 100_000,
            derivation_facts: 1_600_000,
            effective_declarations: 1_600_000,
            dispatch_candidates: 1_600_000,
            steps: 16_777_216,
            ancestor_steps: filament_semantic_value::declaration::DEFAULT_ANCESTOR_STEPS,
            family_steps: 16_777_216,
            intake: fsl_foundation::IntakeLimits::default(),
        }
    }
}

impl ModelNormalizationLimits {
    /// A limit set large enough that no charge in this rung is denied.
    /// Test-only: production callers start from [`Self::default`].
    #[cfg(any(test, feature = "test-support"))]
    pub const UNLIMITED: Self = Self {
        declaration_records: u64::MAX,
        derivation_facts: u64::MAX,
        effective_declarations: u64::MAX,
        dispatch_candidates: u64::MAX,
        steps: u64::MAX,
        ancestor_steps: u64::MAX,
        family_steps: u64::MAX,
        intake: fsl_foundation::IntakeLimits {
            input_bytes: u64::MAX,
            sequence_maximum: u32::MAX,
        },
    };
}

impl ModelNormalizationLimits {
    /// These limits with `declaration_records` set (`model.declaration_records`).
    #[must_use]
    pub const fn with_declaration_records(mut self, bound: u64) -> Self {
        self.declaration_records = bound;
        self
    }

    /// These limits with `derivation_facts` set (`model.derivation_facts`).
    #[must_use]
    pub const fn with_derivation_facts(mut self, bound: u64) -> Self {
        self.derivation_facts = bound;
        self
    }

    /// These limits with `effective_declarations` set
    /// (`model.effective_declarations`).
    #[must_use]
    pub const fn with_effective_declarations(mut self, bound: u64) -> Self {
        self.effective_declarations = bound;
        self
    }

    /// These limits with `dispatch_candidates` set
    /// (`model.dispatch_candidates`).
    #[must_use]
    pub const fn with_dispatch_candidates(mut self, bound: u64) -> Self {
        self.dispatch_candidates = bound;
        self
    }

    /// These limits with `steps` set (`model.steps`).
    #[must_use]
    pub const fn with_steps(mut self, bound: u64) -> Self {
        self.steps = bound;
        self
    }

    /// These limits with `ancestor_steps` set (`model.ancestor_steps`).
    #[must_use]
    pub const fn with_ancestor_steps(mut self, bound: u64) -> Self {
        self.ancestor_steps = bound;
        self
    }

    /// These limits with `family_steps` set (`model.family_steps`).
    #[must_use]
    pub const fn with_family_steps(mut self, bound: u64) -> Self {
        self.family_steps = bound;
        self
    }
}

impl NormalizationLimitKind {
    /// The setting that raises this counter (FR-255).
    pub const fn setting(self) -> fsl_foundation::Setting {
        use fsl_foundation::Setting;
        match self {
            Self::DeclarationRecords => Setting::ModelDeclarationRecords,
            Self::DerivationFacts => Setting::ModelDerivationFacts,
            Self::EffectiveDeclarations => Setting::ModelEffectiveDeclarations,
            Self::DispatchCandidates => Setting::ModelDispatchCandidates,
            Self::Steps => Setting::ModelSteps,
            Self::AncestorSteps => Setting::ModelAncestorSteps,
            Self::FamilySteps => Setting::ModelFamilySteps,
        }
    }
}

/// FR-255: the one mapping from each field to its setting.
impl fsl_foundation::SettingLimits for ModelNormalizationLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        use fsl_foundation::Setting;
        vec![
            (Setting::ModelDeclarationRecords, self.declaration_records),
            (Setting::ModelDerivationFacts, self.derivation_facts),
            (
                Setting::ModelEffectiveDeclarations,
                self.effective_declarations,
            ),
            (Setting::ModelDispatchCandidates, self.dispatch_candidates),
            (Setting::ModelSteps, self.steps),
            (Setting::ModelAncestorSteps, self.ancestor_steps),
            (Setting::ModelFamilySteps, self.family_steps),
            (Setting::IntakeInputBytes, self.intake.input_bytes),
            (
                Setting::ModelSequenceMaximum,
                u64::from(self.intake.sequence_maximum),
            ),
        ]
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        use fsl_foundation::Setting;
        match setting {
            Setting::ModelDeclarationRecords => self.declaration_records = bound,
            Setting::ModelDerivationFacts => self.derivation_facts = bound,
            Setting::ModelEffectiveDeclarations => self.effective_declarations = bound,
            Setting::ModelDispatchCandidates => self.dispatch_candidates = bound,
            Setting::ModelSteps => self.steps = bound,
            Setting::ModelAncestorSteps => self.ancestor_steps = bound,
            Setting::ModelFamilySteps => self.family_steps = bound,
            Setting::IntakeInputBytes | Setting::ModelSequenceMaximum => {
                return self.intake.set_bound(setting, bound)
            }
            _ => return false,
        }
        true
    }
}

/// One counter of [`ModelNormalizationLimits`].
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum NormalizationLimitKind {
    /// `declaration_records`.
    DeclarationRecords,
    /// `derivation_facts`.
    DerivationFacts,
    /// `effective_declarations`.
    EffectiveDeclarations,
    /// `dispatch_candidates`.
    DispatchCandidates,
    /// `steps`.
    Steps,
    /// Per-walk `ancestor_steps`; this is not a retained meter counter.
    AncestorSteps,
    /// Per-link `family_steps`; this is not a retained meter counter.
    FamilySteps,
}

impl NormalizationLimitKind {
    /// Every counter, in `ModelNormalizationLimitsV1` field order.
    pub const ALL: [Self; 5] = [
        Self::DeclarationRecords,
        Self::DerivationFacts,
        Self::EffectiveDeclarations,
        Self::DispatchCandidates,
        Self::Steps,
    ];

    /// Normative member name.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::DeclarationRecords => "declaration_records",
            Self::DerivationFacts => "derivation_facts",
            Self::EffectiveDeclarations => "effective_declarations",
            Self::DispatchCandidates => "dispatch_candidates",
            Self::Steps => "steps",
            Self::AncestorSteps => "ancestor_steps",
            Self::FamilySteps => "family_steps",
        }
    }

    /// Whether this counter is cumulative rather than a high-water size:
    /// the one table, [`fsl_foundation::Setting::count_kind`], decides.
    pub fn is_cumulative(self) -> bool {
        self.setting().count_kind() == fsl_foundation::CountKind::Cumulative
    }

    fn index(self) -> Option<usize> {
        match self {
            Self::DeclarationRecords => Some(0),
            Self::DerivationFacts => Some(1),
            Self::EffectiveDeclarations => Some(2),
            Self::DispatchCandidates => Some(3),
            Self::Steps => Some(4),
            Self::AncestorSteps => None,
            Self::FamilySteps => None,
        }
    }

    fn limit(self, limits: &ModelNormalizationLimits) -> u64 {
        match self {
            Self::DeclarationRecords => limits.declaration_records,
            Self::DerivationFacts => limits.derivation_facts,
            Self::EffectiveDeclarations => limits.effective_declarations,
            Self::DispatchCandidates => limits.dispatch_candidates,
            Self::Steps => limits.steps,
            Self::AncestorSteps => limits.ancestor_steps,
            Self::FamilySteps => limits.family_steps,
        }
    }
}

/// A normative named model-normalization charge point.
///
/// This rung charges the phase-1/2/3/5 points below, plus
/// phase 4's `normalize.redefinition-check`/`normalize.conflict-check`
/// (`filament.model.normalize.redefine/v2`, TC-195 N06); see
/// `crate::model::normalize` module docs for that pass's exact scope. FR-151
/// adds `conformance.axis` (`crate::model::conformance`) and
/// `dispatch.subtype`/`dispatch.candidate`/`dispatch.dominance`
/// (`crate::model::dispatch`); see those modules' docs for their scope —
/// notably, dispatch's own work-unit costing is this crate's own choice
/// where FR-151's exact prose figures depend on authored operation bodies
/// this rung does not model. FR-152 adds `systems.kind`,
/// `systems.connection-condition` and `systems.allocation`
/// (`crate::model::systems`) and `systems.resolve`
/// (`crate::model::qualified`); this rung does not charge `model.navigate`
/// (runtime navigation), which needs an object population this crate does
/// not build. FR-013 adds `frame.write` and
/// `frame.redefines-link` (`crate::model::population::decide_frame`), one
/// `steps` unit each.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum NormalizationStage {
    /// Reference catalog row inspection and identity joins.
    ReferenceCatalog,
    /// Canonical reference result construction and encoding.
    ReferenceResult,
    /// `normalize.record`.
    NormalizeRecord,
    /// `normalize.fact`.
    NormalizeFact,
    /// `normalize.cycle-check`.
    NormalizeCycleCheck,
    /// `normalize.redefinition-check`.
    NormalizeRedefinitionCheck,
    /// `normalize.conflict-check`.
    NormalizeConflictCheck,
    /// `normalize.declaration`.
    NormalizeDeclaration,
    /// `conformance.axis`.
    ConformanceAxis,
    /// Availability of the next edge in one ancestor walk.
    ModelAncestorEdge,
    /// `dispatch.subtype`.
    DispatchSubtype,
    /// `dispatch.candidate`.
    DispatchCandidate,
    /// One distinct `redefines` edge followed by a dispatch-family walk.
    ModelFamilyEdge,
    /// `dispatch.dominance`.
    DispatchDominance,
    /// `systems.kind`.
    SystemsKind,
    /// `systems.connection-condition`.
    SystemsConnectionCondition,
    /// `systems.allocation`.
    SystemsAllocation,
    /// `systems.resolve`.
    SystemsResolve,
    /// `frame.write`.
    FrameWrite,
    /// `frame.redefines-link`.
    FrameRedefinesLink,
}

impl NormalizationStage {
    /// Every named point this rung charges, in first-use order.
    pub const ALL: [Self; 20] = [
        Self::ReferenceCatalog,
        Self::ReferenceResult,
        Self::NormalizeRecord,
        Self::NormalizeFact,
        Self::NormalizeCycleCheck,
        Self::NormalizeRedefinitionCheck,
        Self::NormalizeConflictCheck,
        Self::NormalizeDeclaration,
        Self::ConformanceAxis,
        Self::ModelAncestorEdge,
        Self::DispatchSubtype,
        Self::DispatchCandidate,
        Self::ModelFamilyEdge,
        Self::DispatchDominance,
        Self::SystemsKind,
        Self::SystemsConnectionCondition,
        Self::SystemsAllocation,
        Self::SystemsResolve,
        Self::FrameWrite,
        Self::FrameRedefinesLink,
    ];

    /// Normative identifier.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::ReferenceCatalog => "reference.catalog",
            Self::ReferenceResult => "reference.result",
            Self::NormalizeRecord => "normalize.record",
            Self::NormalizeFact => "normalize.fact",
            Self::NormalizeCycleCheck => "normalize.cycle-check",
            Self::NormalizeRedefinitionCheck => "normalize.redefinition-check",
            Self::NormalizeConflictCheck => "normalize.conflict-check",
            Self::NormalizeDeclaration => "normalize.declaration",
            Self::ConformanceAxis => "conformance.axis",
            Self::ModelAncestorEdge => "model.ancestor-edge",
            Self::DispatchSubtype => "dispatch.subtype",
            Self::DispatchCandidate => "dispatch.candidate",
            Self::ModelFamilyEdge => "model.family-edge",
            Self::DispatchDominance => "dispatch.dominance",
            Self::SystemsKind => "systems.kind",
            Self::SystemsConnectionCondition => "systems.connection-condition",
            Self::SystemsAllocation => "systems.allocation",
            Self::SystemsResolve => "systems.resolve",
            Self::FrameWrite => "frame.write",
            Self::FrameRedefinesLink => "frame.redefines-link",
        }
    }
}

/// A named model limit and the count needed to continue.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ModelStepLimit {
    /// First unavailable counter in `ModelNormalizationLimitsV1` field order.
    pub(crate) limit_kind: NormalizationLimitKind,
    /// That counter's configured limit.
    pub(crate) limit: u64,
    /// The size or visit count needed to continue.
    pub(crate) actual: u128,
}

/// The FR-286 record of a reached model bound. The declaration records and the
/// intake sizes are inputs to admission; a walk is a search over edges.
#[implements("FR-255-AC-6", "FR-226-AC-13")]
pub(super) fn model_stop(
    setting: fsl_foundation::Setting,
    bound: u64,
    needed: u128,
    input: bool,
) -> fsl_foundation::stop_record::StopRecord {
    use fsl_foundation::stop_record::{StopCause, StopRecord, StopUnit};
    let cause = if input || setting == fsl_foundation::Setting::ModelDeclarationRecords {
        StopCause::InputLimit
    } else {
        StopCause::SearchLimit
    };
    let unit = match setting.kind() {
        fsl_foundation::diagnostic::LimitKind::EdgeCount => StopUnit::Edges,
        fsl_foundation::diagnostic::LimitKind::InputBytes => StopUnit::Bytes,
        _ => StopUnit::Count,
    };
    // A setting name is never empty, so the named constructor admits it.
    StopRecord::named_limit(cause, setting.name(), bound, needed, unit)
        .unwrap_or_else(|_| StopRecord::search_limit(setting.name(), bound, needed))
}

impl ModelStepLimit {
    /// The common FR-286 record for the named search bound.
    pub(crate) fn stop_record(&self) -> fsl_foundation::stop_record::StopRecord {
        model_stop(self.limit_kind.setting(), self.limit, self.actual, false)
    }
}

/// The reason a model visit could not proceed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NormalizationVisitFailure {
    /// A named model bound was reached.
    Limit(fsl_foundation::stop_record::StopRecord),
    /// The caller's cancellation was observed at this visit.
    Stopped(Stop),
}

/// One discrete model visit, optionally sizing one model-owned bound.
pub(super) struct StepVisit {
    stage: NormalizationStage,
    size: Option<(NormalizationLimitKind, u64)>,
    steps: u64,
}

impl StepVisit {
    pub(super) fn new(stage: NormalizationStage) -> Self {
        Self {
            stage,
            size: None,
            steps: 1,
        }
    }

    /// The one model-owned bound this visit sizes, and the amount.
    pub(super) fn size(mut self, kind: NormalizationLimitKind, amount: u64) -> Self {
        self.size = Some((kind, amount));
        self
    }

    /// A discrete visit count other than one.
    pub(super) fn steps(mut self, amount: u64) -> Self {
        self.steps = amount;
        self
    }
}

/// Per-run discrete step limits and counters for model normalization.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NormalizationSteps {
    counters: Counters,
    cancel: Option<Cancel>,
}

/// The fixed-size state a [`NormalizationSteps`] enforces.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Counters {
    limits: ModelNormalizationLimits,
    consumed: [u64; 5],
}

// The counters own no heap memory. A type with no drop glue holds no
// `Vec`, `Box` or `String`, so a heap-owning field added to it fails the
// build rather than a test.
const _: () = assert!(!std::mem::needs_drop::<Counters>());

impl NormalizationSteps {
    /// A fresh counter set with nothing consumed.
    pub fn new(limits: ModelNormalizationLimits) -> Self {
        Self {
            counters: Counters {
                limits,
                consumed: [0; 5],
            },
            cancel: None,
        }
    }

    /// Poll this counter's cancel handle at each discrete visit.
    #[must_use]
    pub fn with_cancel(mut self, cancel: Cancel) -> Self {
        self.cancel = Some(cancel);
        self
    }

    /// The configured limits.
    pub fn limits(&self) -> &ModelNormalizationLimits {
        &self.counters.limits
    }

    /// Consumed value of one retained counter. `AncestorSteps` belongs to
    /// a walk, so the operation counter retains no consumption for it.
    pub fn consumed(&self, kind: NormalizationLimitKind) -> u64 {
        kind.index()
            .map_or(0, |index| self.counters.consumed[index])
    }

    /// Number of discrete model steps visited so far.
    pub fn step_count(&self) -> u64 {
        self.consumed(NormalizationLimitKind::Steps)
    }

    fn limit_stop(
        &self,
        kind: NormalizationLimitKind,
        next: u64,
        _point: NormalizationStage,
    ) -> ModelStepLimit {
        ModelStepLimit {
            limit_kind: kind,
            limit: kind.limit(&self.counters.limits),
            actual: if kind.is_cumulative() {
                u128::from(self.consumed(kind)) + u128::from(next)
            } else {
                u128::from(next)
            },
        }
    }

    /// Record a discrete visit or return the first unavailable counter in
    /// `ModelNormalizationLimitsV1` field order. Every counter's resulting
    /// value is computed before any counter is mutated, so a denial leaves
    /// every counter exactly as it was.
    pub(super) fn visit(&mut self, visit: StepVisit) -> Result<(), NormalizationVisitFailure> {
        let stage = visit.stage;
        if let Some(cancel) = &self.cancel {
            if cancel.poll() {
                if let Some(cause) = cancel.cause() {
                    return Err(NormalizationVisitFailure::Stopped(Stop::Cancelled {
                        cause,
                    }));
                }
            }
        }
        let sized = match visit.size {
            None => None,
            Some((kind, amount)) => {
                let candidate = if kind.is_cumulative() {
                    self.consumed(kind).checked_add(amount)
                } else {
                    Some(amount.max(self.consumed(kind)))
                };
                match candidate {
                    Some(value) if value <= kind.limit(&self.counters.limits) => {
                        Some((kind, value))
                    }
                    _ => {
                        return Err(NormalizationVisitFailure::Limit(
                            self.limit_stop(kind, amount, stage).stop_record(),
                        ))
                    }
                }
            }
        };
        let work_total = match self
            .consumed(NormalizationLimitKind::Steps)
            .checked_add(visit.steps)
        {
            Some(total) if total <= self.counters.limits.steps => total,
            _ => {
                return Err(NormalizationVisitFailure::Limit(
                    self.limit_stop(NormalizationLimitKind::Steps, visit.steps, stage)
                        .stop_record(),
                ))
            }
        };
        if let Some((kind, value)) = sized {
            if let Some(index) = kind.index() {
                self.counters.consumed[index] = value;
            }
        }
        self.counters.consumed[4] = work_total;
        Ok(())
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    use super::*;

    /// A denied visit leaves the named size bounds as they were.
    #[trace("TC-434")]
    #[test]
    fn a_denied_visit_changes_nothing() {
        let mut meter = NormalizationSteps::new(ModelNormalizationLimits {
            effective_declarations: 10,
            ..ModelNormalizationLimits::UNLIMITED
        });
        meter
            .visit(
                StepVisit::new(NormalizationStage::NormalizeDeclaration)
                    .size(NormalizationLimitKind::EffectiveDeclarations, 6),
            )
            .expect("6 of 10 declarations is admitted");
        let denied = meter
            .visit(
                StepVisit::new(NormalizationStage::NormalizeDeclaration)
                    .size(NormalizationLimitKind::EffectiveDeclarations, 11),
            )
            .expect_err("11 of 10 declarations is denied");
        assert_eq!(
            denied,
            NormalizationVisitFailure::Limit(
                ModelStepLimit {
                    limit_kind: NormalizationLimitKind::EffectiveDeclarations,
                    limit: 10,
                    actual: 11,
                }
                .stop_record()
            )
        );
        assert_eq!(
            meter.consumed(NormalizationLimitKind::EffectiveDeclarations),
            6
        );
    }

    /// Cancellation preserves the observed cause, distinct from a bound (R8).
    #[test]
    fn a_cancelled_visit_returns_the_observed_cause() {
        let cancel = Cancel::new();
        let mut meter = NormalizationSteps::new(ModelNormalizationLimits::UNLIMITED)
            .with_cancel(cancel.clone());
        meter
            .visit(StepVisit::new(NormalizationStage::ConformanceAxis))
            .expect("a live handle admits the charge");
        cancel.cancel(CancelCause::Deadline);
        assert_eq!(
            meter.visit(StepVisit::new(NormalizationStage::ConformanceAxis)),
            Err(NormalizationVisitFailure::Stopped(Stop::Cancelled {
                cause: CancelCause::Deadline,
            }))
        );
        assert_eq!(meter.step_count(), 1);

        let mut bounded =
            NormalizationSteps::new(ModelNormalizationLimits::UNLIMITED.with_steps(0));
        assert_eq!(
            bounded.visit(StepVisit::new(NormalizationStage::ConformanceAxis)),
            Err(NormalizationVisitFailure::Limit(
                ModelStepLimit {
                    limit_kind: NormalizationLimitKind::Steps,
                    limit: 0,
                    actual: 1,
                }
                .stop_record()
            ))
        );
    }
}
