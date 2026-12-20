// SPDX-License-Identifier: AGPL-3.0-or-later
//! `ModelNormalizationLimitsV1`: exact `u64` limits, named ordered charge
//! points and the exact incomplete record for FR-150 normalization.
//!
//! Mirrors `crate::value::accounting`'s `Meter`/`ChargePoint`/`NormalizationIncomplete`
//! shape (same atomic-first-denial semantics), over this rung's own,
//! independent counter set — `ScalarLimitsV1` is A03's complete-value meter
//! and is not reused here, per `value-accounting.md`: "These counters are
//! independent of `ScalarLimitsV1`."

use filament_exact::{Cancel, CancelCause};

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
    pub work_units: u64,
    /// Ceiling on the `supertypes` edges one walk follows, charged before
    /// each edge is followed: one conformance walk (FR-082), or
    /// normalization's one pass over the direct supertype edges, each counted
    /// once however many paths reach its target (a type on or below a cycle
    /// is explored by path, one walk per type). Under multiple
    /// supertypes it counts the walk's closure, never a chain depth, and
    /// each walk starts a fresh count. A target or ancestor `n` edges up a
    /// chain is reached at `ancestor_steps == n`. Applies to normalization
    /// and to every conformance, dispatch-applicability, dominance and
    /// systems-flow check that owns a `NormalizationMeter`. Reaching it refuses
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
            work_units: 16_777_216,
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
        work_units: u64::MAX,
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

    /// These limits with `work_units` set (`model.work_units`).
    #[must_use]
    pub const fn with_work_units(mut self, bound: u64) -> Self {
        self.work_units = bound;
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
            Self::WorkUnits => Setting::ModelWorkUnits,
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
            (Setting::ModelWorkUnits, self.work_units),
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
            Setting::ModelWorkUnits => self.work_units = bound,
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
    /// `work_units`.
    WorkUnits,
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
        Self::WorkUnits,
    ];

    /// Normative member name.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::DeclarationRecords => "declaration_records",
            Self::DerivationFacts => "derivation_facts",
            Self::EffectiveDeclarations => "effective_declarations",
            Self::DispatchCandidates => "dispatch_candidates",
            Self::WorkUnits => "work_units",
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
            Self::WorkUnits => Some(4),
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
            Self::WorkUnits => limits.work_units,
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
/// `work_units` unit each.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum NormalizationChargePoint {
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

impl NormalizationChargePoint {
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

/// The exact incomplete record: `incomplete { limit_kind, limit, consumed,
/// next_charge, charge_point }`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct NormalizationIncomplete {
    /// First unavailable counter in `ModelNormalizationLimitsV1` field order.
    pub limit_kind: NormalizationLimitKind,
    /// That counter's configured limit.
    pub limit: u64,
    /// That counter's consumed value before the denied charge.
    pub consumed: u64,
    /// The denied amount.
    pub next_charge: u64,
    /// The named point whose charge was denied.
    pub charge_point: NormalizationChargePoint,
}

impl NormalizationIncomplete {
    /// This stop as the caller-budget denial FR-255 Behavior 1 describes
    /// (`resource_exhausted`/`insufficient-next-charge`): the counter's
    /// setting, effective limit, prior usage, the denied amount and the
    /// charge point.
    pub fn denial(&self) -> fsl_foundation::diagnostic::BudgetDenial {
        fsl_foundation::diagnostic::BudgetDenial::charge(
            self.limit_kind.setting(),
            self.limit,
            fsl_foundation::diagnostic::DeniedCharge {
                owner: MODEL_NORMALIZATION_OWNER,
                limit_kind: self.limit_kind.as_str(),
                charge_point: self.charge_point.as_str(),
                consumed: self.consumed,
                next_charge: self.next_charge,
            },
        )
    }
}

/// The owner of a `ModelNormalizationLimitsV1` charge: model normalization,
/// and the conformance and dispatch walks that share its meter.
pub const MODEL_NORMALIZATION_OWNER: fsl_foundation::diagnostic::BudgetOwner =
    fsl_foundation::diagnostic::BudgetOwner {
        stage: "model-normalization",
        accounting_contract: "ModelNormalizationLimitsV1",
    };

/// One exact `{ counter: amount }` charge vector: `work_units` plus at most
/// one sized counter, since no model charge point sizes more than one.
/// Fixed-size, so building and admitting a charge allocates nothing.
pub(super) struct Charge {
    point: NormalizationChargePoint,
    size: Option<(NormalizationLimitKind, u64)>,
    work_units: u64,
}

impl Charge {
    pub(super) fn new(point: NormalizationChargePoint) -> Self {
        Self {
            point,
            size: None,
            work_units: 1,
        }
    }

    /// The one counter this charge sizes, and the amount.
    pub(super) fn size(mut self, kind: NormalizationLimitKind, amount: u64) -> Self {
        self.size = Some((kind, amount));
        self
    }

    /// A `work_units` addition other than the default one.
    pub(super) fn work(mut self, amount: u64) -> Self {
        self.work_units = amount;
        self
    }
}

/// A per-normalization-run scalar meter.
///
/// **A count, not a log, as for the kernel meter.** A
/// production meter holds only fixed-size counters: the limits, the six
/// consumed values and the number of admitted charges. The counters own no
/// heap memory, so the meter that bounds normalization's work does not
/// itself grow with that work; the const assertion below holds that in every
/// production build. The meter also shares the caller's
/// [`Cancel`] handle, which is a reference count and not per-charge state.
/// The ordered charge log (`NormalizationMeter::admitted_charges`) exists only under
/// the `test-support` feature, which only a dev-dependency may enable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NormalizationMeter {
    counters: Counters,
    cancel: Option<Cancel>,
    /// The cause a charge was denied with, when the polled handle denied it.
    cancelled: Option<CancelCause>,
    #[cfg(feature = "test-support")]
    admitted: Vec<NormalizationChargePoint>,
}

/// The fixed-size state a [`NormalizationMeter`] charges against.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Counters {
    limits: ModelNormalizationLimits,
    consumed: [u64; 5],
    admissions: u64,
}

// The counters own no heap memory. A type with no drop glue holds no
// `Vec`, `Box` or `String`, so a heap-owning field added to it fails the
// build rather than a test.
const _: () = assert!(!std::mem::needs_drop::<Counters>());

impl NormalizationMeter {
    /// A fresh meter with nothing consumed.
    pub fn new(limits: ModelNormalizationLimits) -> Self {
        Self {
            counters: Counters {
                limits,
                consumed: [0; 5],
                admissions: 0,
            },
            cancel: None,
            cancelled: None,
            #[cfg(feature = "test-support")]
            admitted: Vec::new(),
        }
    }

    /// This meter, polling `cancel` at every charge (FR-276): a cancelled
    /// handle denies the charge, and the denial is no limit: the caller reads
    /// the observed cause from [`Self::cancelled`] and reports it as the stop.
    #[must_use]
    pub fn with_cancel(mut self, cancel: Cancel) -> Self {
        self.cancel = Some(cancel);
        self
    }

    /// The configured limits.
    pub fn limits(&self) -> &ModelNormalizationLimits {
        &self.counters.limits
    }

    /// The cause a charge was denied with, when the polled handle denied it:
    /// that denial is the cancellation, not an exhausted work bound, and the
    /// owner reports this cause as the stop (R8). `None` while every denial so
    /// far was a bound.
    #[must_use]
    pub fn cancelled(&self) -> Option<CancelCause> {
        self.cancelled
    }

    /// Consumed value of one retained counter. `AncestorSteps` belongs to
    /// a walk, so the operation meter retains no consumption for it.
    pub fn consumed(&self, kind: NormalizationLimitKind) -> u64 {
        kind.index()
            .map_or(0, |index| self.counters.consumed[index])
    }

    /// How many charges this meter has admitted.
    pub fn admission_count(&self) -> u64 {
        self.counters.admissions
    }

    /// Every admitted charge point in admission order. Test-only: a
    /// production meter keeps [`Self::admission_count`], not a log.
    #[cfg(feature = "test-support")]
    pub fn admitted_charges(&self) -> &[NormalizationChargePoint] {
        &self.admitted
    }

    fn incomplete(
        &self,
        kind: NormalizationLimitKind,
        next: u64,
        point: NormalizationChargePoint,
    ) -> NormalizationIncomplete {
        NormalizationIncomplete {
            limit_kind: kind,
            limit: kind.limit(&self.counters.limits),
            consumed: self.consumed(kind),
            next_charge: next,
            charge_point: point,
        }
    }

    /// Atomically admit `charge` or return the first unavailable counter in
    /// `ModelNormalizationLimitsV1` field order. Every counter's resulting
    /// value is computed before any counter is mutated, so a denial leaves
    /// every counter exactly as it was.
    pub(super) fn charge(&mut self, charge: Charge) -> Result<(), NormalizationIncomplete> {
        let point = charge.point;
        if self.cancel.as_ref().is_some_and(Cancel::poll) {
            self.cancelled = self.cancel.as_ref().and_then(Cancel::tripped);
            return Err(self.incomplete(
                NormalizationLimitKind::WorkUnits,
                charge.work_units,
                point,
            ));
        }
        let sized = match charge.size {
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
                    _ => return Err(self.incomplete(kind, amount, point)),
                }
            }
        };
        let work_total = match self
            .consumed(NormalizationLimitKind::WorkUnits)
            .checked_add(charge.work_units)
        {
            Some(total) if total <= self.counters.limits.work_units => total,
            _ => {
                return Err(self.incomplete(
                    NormalizationLimitKind::WorkUnits,
                    charge.work_units,
                    point,
                ))
            }
        };
        if let Some((kind, value)) = sized {
            if let Some(index) = kind.index() {
                self.counters.consumed[index] = value;
            }
        }
        self.counters.consumed[4] = work_total;
        self.counters.admissions = self.counters.admissions.saturating_add(1);
        #[cfg(feature = "test-support")]
        self.admitted.push(point);
        Ok(())
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// A production `NormalizationMeter` and `Charge` have no drop glue, so
    /// they own no `Vec`, `Box` or `String`: the meter holds no per-charge
    /// state however many charges it admits, and its admission count still
    /// counts every one. Built only without `test-support` (`cargo test -p
    /// fsl-semantics`, which `make ci` runs): with it, the meter keeps its
    /// ordered charge log, which allocates.
    #[cfg(not(feature = "test-support"))]
    #[trace("TC-434")]
    #[test]
    fn a_production_meter_owns_no_heap_memory_and_counts_every_charge() {
        assert!(!std::mem::needs_drop::<Counters>());
        assert!(!std::mem::needs_drop::<Charge>());
        let mut meter = NormalizationMeter::new(ModelNormalizationLimits::UNLIMITED);
        let mut admitted = 0_u64;
        for target in [1_u64, 1_000, 100_000] {
            while admitted < target {
                admitted += 1;
                meter
                    .charge(
                        Charge::new(NormalizationChargePoint::NormalizeFact)
                            .size(NormalizationLimitKind::DerivationFacts, admitted),
                    )
                    .expect("an unlimited meter admits every charge");
            }
            assert_eq!(meter.admission_count(), target);
            assert_eq!(
                meter.consumed(NormalizationLimitKind::DerivationFacts),
                target
            );
        }
    }

    /// A denied charge leaves every counter and the admission count as they
    /// were.
    #[trace("TC-434")]
    #[test]
    fn a_denied_charge_changes_nothing() {
        let mut meter = NormalizationMeter::new(ModelNormalizationLimits {
            effective_declarations: 10,
            ..ModelNormalizationLimits::UNLIMITED
        });
        meter
            .charge(
                Charge::new(NormalizationChargePoint::NormalizeDeclaration)
                    .size(NormalizationLimitKind::EffectiveDeclarations, 6),
            )
            .expect("6 of 10 declarations is admitted");
        let denied = meter
            .charge(
                Charge::new(NormalizationChargePoint::NormalizeDeclaration)
                    .size(NormalizationLimitKind::EffectiveDeclarations, 11),
            )
            .expect_err("11 of 10 declarations is denied");
        assert_eq!(
            denied,
            NormalizationIncomplete {
                limit_kind: NormalizationLimitKind::EffectiveDeclarations,
                limit: 10,
                consumed: 6,
                next_charge: 11,
                charge_point: NormalizationChargePoint::NormalizeDeclaration,
            }
        );
        assert_eq!(
            meter.consumed(NormalizationLimitKind::EffectiveDeclarations),
            6
        );
        assert_eq!(meter.consumed(NormalizationLimitKind::WorkUnits), 1);
        assert_eq!(meter.admission_count(), 1);
    }

    /// A charge denied by the polled handle records the handle's cause, and a
    /// denial by a bound records none (R8).
    #[test]
    fn a_cancelled_charge_names_the_cancel_cause_and_a_bound_denial_none() {
        let cancel = Cancel::new();
        let mut meter = NormalizationMeter::new(ModelNormalizationLimits::UNLIMITED)
            .with_cancel(cancel.clone());
        meter
            .charge(Charge::new(NormalizationChargePoint::ConformanceAxis))
            .expect("a live handle admits the charge");
        assert_eq!(meter.cancelled(), None);
        cancel.cancel(CancelCause::Deadline);
        meter
            .charge(Charge::new(NormalizationChargePoint::ConformanceAxis))
            .expect_err("a cancelled handle denies the charge");
        assert_eq!(meter.cancelled(), Some(CancelCause::Deadline));

        let mut bounded =
            NormalizationMeter::new(ModelNormalizationLimits::UNLIMITED.with_work_units(0));
        bounded
            .charge(Charge::new(NormalizationChargePoint::ConformanceAxis))
            .expect_err("a spent bound denies the charge");
        assert_eq!(bounded.cancelled(), None);
    }
}
