// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-515 "The in-process package", FR-516 and FR-532: the temporal evidence
//! call over a checked package.
//!
//! An [`EvidencePackage`] is the evaluation package of one checked package.
//! It is built from the [`Emission`] the emitter returned
//! ([`EvidencePackage::from_emission`]), from the emitted bytes read back
//! through the reader ([`EvidencePackage::from_read`]) or from a package read
//! from its bytes alone ([`EvidencePackage::from_package`], FR-531). On every
//! route the evaluator's [`ClauseFacts`] are built from the package's own
//! nodes and rows (FR-532): the two routes that hold a source keep it for
//! the cross-check of FR-515 that the package's `formula_graph()` equals the
//! source clause, and read nothing else from it.

use std::collections::{BTreeMap, BTreeSet};

use crate::context::EvalContext;
use crate::temporal::numbers::Numbers;
use filament_checked::model::temporal::{
    Activation, BinaryTemporal, CheckedFormula, CheckedInterval, FormulaNode, TemporalProfile,
    UnaryTemporal,
};
use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedOccurrence, CheckedPackageV2, CheckedSelection,
    ExactTypeProjection, ExactTypeProjectionError, NativeJoinBudget, SelectedExactIdentities,
    TemporalBinding,
};
use filament_eval::CallFailure;
use filament_exact::{Bounds, Stop, StorageBox, StorageBudget};
use fsl_package_base::Emission;
use fsl_package_base::TemporalClauseRef;
use fsl_package_read::checked_views::{
    activation_relation, instance_bound_atoms as view_bound_atoms, temporal_subject,
    ActivationArgument as WireActivation, ClauseOccurrence, FormulaNodeUse, FormulaOperation,
    TemporalSubjectView, ViewRefusal,
};
use fsl_package_read::source_read::AdmittedPackageRead;
use fsl_package_read::BarePackage;

use super::call::{
    evaluate_temporal_evidence, fault, refusal, select_occurrence, subject_stop, EvaluatedEvidence,
};
use super::request::{
    ActivationRow, ClockScale, EvidenceRequest, EvidenceSubject, SubjectOccurrence,
};
use crate::temporal::facts::{atom_numbers, counts_ticks, ClauseFacts, ClauseFormula};
use crate::temporal::ledger::LedgerBinding;
use crate::temporal::DEFAULT_COVERED_POSITIONS;

/// The declared name of one clause occurrence: a `temporal_clause_names` row.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseName {
    /// The clause's declaration node.
    pub declaration: CheckedNodeId,
    /// The occurrence's ordinal.
    pub occurrence: u64,
    /// The declared name.
    pub name: Box<str>,
}

/// The rows an evaluation package holds from construction (FR-515): the
/// `temporal_clause_names` rows, the lock's `profile_selections` and the
/// package's `temporal_bindings`, exactly as the package carries them. A
/// package recomputes none of them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackageRows {
    names: Vec<ClauseName>,
    profile_selections: Vec<CheckedSelection>,
    bindings: Vec<TemporalBinding>,
}

impl PackageRows {
    /// The rows of the package `read` admitted.
    ///
    /// # Errors
    ///
    /// [`PackageMismatch::AmbiguousName`] when two `temporal_clause_names`
    /// rows pair to one `{ declaration, occurrence }`.
    pub fn of_read(read: &AdmittedPackageRead<'_>) -> Result<Self, PackageMismatch> {
        Self::of_admitted(read.admitted())
    }

    /// The rows of a package read from its bytes alone.
    ///
    /// # Errors
    ///
    /// As [`Self::of_read`].
    pub fn of_bare(bare: &BarePackage<'_>) -> Result<Self, PackageMismatch> {
        Self::of_admitted(bare.package())
    }

    /// The rows of a package the I2 reader already admitted.
    fn of_admitted(package: &CheckedPackageV2) -> Result<Self, PackageMismatch> {
        let mut names: Vec<ClauseName> = Vec::new();
        for row in package.temporal_clause_names().unwrap_or_default() {
            if names.iter().any(|held| {
                held.declaration == row.declaration && held.occurrence == row.occurrence
            }) {
                return Err(PackageMismatch::AmbiguousName);
            }
            names.push(ClauseName {
                declaration: row.declaration.clone(),
                occurrence: row.occurrence,
                name: row.name.clone(),
            });
        }
        Ok(Self {
            names,
            profile_selections: package.lock().profile_selections.clone(),
            bindings: package.temporal_bindings().unwrap_or_default().to_vec(),
        })
    }

    /// One row per named clause occurrence.
    pub fn names(&self) -> &[ClauseName] {
        &self.names
    }

    /// The lock's `profile_selections` rows.
    pub fn profile_selections(&self) -> &[CheckedSelection] {
        &self.profile_selections
    }

    /// The `temporal_bindings` rows, one per clause occurrence.
    pub fn bindings(&self) -> &[TemporalBinding] {
        &self.bindings
    }
}

/// The rows are not the package's: an emission that is not the one the
/// package was read from, or names that cannot pair the package's clauses to
/// the checked graph's.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageMismatch {
    /// An emission clause occurrence is no `temporal_clause_names` row of
    /// the package, or the clause at its position carries another name.
    #[error("a clause reference of the emission is no name row of the package")]
    ClauseRow,
    /// The emission's `profile_selections` differ from the package lock's.
    #[error("the emission's profile selections differ from the package's")]
    ProfileSelections,
    /// The emission's `temporal_bindings` differ from the package's.
    #[error("the emission's temporal bindings differ from the package's")]
    Bindings,
    /// Two clauses of the checked graph carry one name, or two name rows pair
    /// to one clause occurrence.
    #[error("a clause name does not pair one name row to one clause")]
    AmbiguousName,
    /// The caller's native join work or storage budget was consumed while the
    /// package joined the source's selected identities (FR-358). IR's own
    /// refusal; the identities are neither empty nor unknown.
    #[error("the native join budget was consumed: {0}")]
    Exhausted(Box<fsl_package_base::NativeJoinFailure>),
    /// A bound or an interruption stopped reading the package.
    #[error("reading the package stopped")]
    Stopped(Stop),
}

/// The source a route that holds one keeps for the cross-check of FR-515:
/// the admitted read and, for each clause occurrence, the position of its
/// clause in the source graph.
struct SourceCheck<'p> {
    read: &'p AdmittedPackageRead<'p>,
    clauses: Vec<TemporalClauseRef>,
}

/// The time unit a clock counts in; none for an event-position clock, which
/// counts positions.
pub(super) fn clock_time_unit(clock: &filament_contract_model::ClockConfiguration) -> Option<&str> {
    match clock {
        filament_contract_model::ClockConfiguration::EventPosition { .. } => None,
        filament_contract_model::ClockConfiguration::FixedSample { unit, .. }
        | filament_contract_model::ClockConfiguration::Timed { unit } => Some(unit),
        filament_contract_model::ClockConfiguration::TimestampedEvent { timestamp_unit } => {
            Some(timestamp_unit)
        }
    }
}

/// Whether the package declares a unit named `unit`, whichever route built it.
#[ix_trace_rs::string_edge]
fn package_declares_unit(package: &CheckedPackageV2, unit: &str) -> bool {
    package.resolved_graph().nodes.iter().any(|node| {
        // The name filter runs first: `node_kind` searches the graph by id.
        node.declaration.as_ref().is_some_and(|declaration| {
            declaration
                .qualified_name
                .last()
                .is_some_and(|last| last.as_ref() == unit)
        }) && package.node_kind(&node.node_id)
            == Some(CheckedNodeKind::ScalarType(
                filament_contract_model::ScalarTypeForm::Unit,
            ))
    })
}

/// The one time-unit rule of FR-944, applied by both routes: only an
/// undeclared name counts steps; a declared unit that is no usable linear
/// time unit is refused, never counted.
fn collect_time_unit_scales(
    package: &CheckedPackageV2,
    rows: &PackageRows,
    source: Option<&SourceCheck<'_>>,
    bare: Option<&BarePackage<'_>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<BTreeMap<Box<str>, ClockScale>, Stop> {
    let held = |scale: &filament_exact::Rational| -> Result<ClockScale, Stop> {
        let scale = scale.checked_copy(bounds, storage)?;
        Ok(ClockScale::PerSecond(StorageBox::admitted(scale, bounds, storage)?))
    };
    use filament_checked::model::time_unit::TimeUnitScale;
    let mut scales = BTreeMap::new();
    for binding in &rows.bindings {
        let Some(unit) = clock_time_unit(&binding.clock) else {
            continue;
        };
        let declared = || package_declares_unit(package, unit);
        let scale = match (source, bare) {
            (Some(source), _) => match source.read.source().checked().time_unit_scale(unit) {
                TimeUnitScale::Scale(scale) => held(scale)?,
                TimeUnitScale::Unknown => ClockScale::Count,
                TimeUnitScale::NoTimeDimension if !declared() => ClockScale::Count,
                TimeUnitScale::NoTimeDimension | TimeUnitScale::Unreadable => {
                    ClockScale::Unreadable
                }
            },
            (None, Some(bare)) => match bare.time_unit_scale(unit) {
                Some(scale) => held(scale)?,
                None if declared() => ClockScale::Unreadable,
                None => ClockScale::Count,
            },
            (None, None) => ClockScale::Count,
        };
        scales.insert(unit.into(), scale);
    }
    Ok(scales)
}

/// The evaluation package of one checked package, whichever route built it.
///
/// ```compile_fail,E0599
/// // The instance-bound atoms are derived from the package; no caller
/// // supplies them.
/// fn call(package: &fsl_eval::temporal::evidence::EvidencePackage<'_>) {
///     let _ = package.with_instance_bound([0_u64]);
/// }
/// ```
pub struct EvidencePackage<'p> {
    package: &'p CheckedPackageV2,
    canonical_package_bytes: Option<&'p [u8]>,
    source: Option<SourceCheck<'p>>,
    /// Capture types projected once under the admission entry's native budget.
    /// The bare route borrows the projections retained by its owner.
    projections: std::borrow::Cow<
        'p,
        BTreeMap<CheckedNodeId, Result<ExactTypeProjection, ExactTypeProjectionError>>,
    >,
    rows: PackageRows,
    activation_map: Vec<ActivationRow>,
    time_unit_scales: BTreeMap<Box<str>, ClockScale>,
    progress_capacity: u64,
    max_window_values: u64,
}

impl<'p> EvidencePackage<'p> {
    /// The package constructed from `emission`: its rows and clause ids are
    /// the emitter's own. `read` is the package read back from the same
    /// emission's bytes, the reader's answer for the clause nodes.
    ///
    /// # Errors
    ///
    /// [`PackageMismatch`] when `emission` is not the one `read` was read
    /// from, or [`PackageMismatch::Exhausted`] when `budget`, the caller's one
    /// native allowance for the pass, runs out.
    pub fn from_emission(
        emission: &Emission,
        read: &'p AdmittedPackageRead<'p>,
        budget: &mut NativeJoinBudget,
    ) -> Result<Self, PackageMismatch> {
        let rows = PackageRows::of_read(read)?;
        let held = emission.temporal_rows();
        let graph = read.source().checked();
        if !held.clauses().iter().all(|found| {
            let (declaration, occurrence) =
                fsl_package_base::internal::temporal_clause_ref_fields(found);
            let source_name = graph
                .temporal_clauses()
                .get(fsl_package_base::internal::temporal_clause_ref_position(
                    found,
                ))
                .map(|node| node.clause().name());
            rows.names.iter().any(|row| {
                row.declaration == *declaration
                    && row.occurrence == occurrence
                    && source_name == Some(row.name.as_ref())
            })
        }) {
            return Err(PackageMismatch::ClauseRow);
        }
        if held.profile_selections() != rows.profile_selections {
            return Err(PackageMismatch::ProfileSelections);
        }
        if held.bindings() != rows.bindings {
            return Err(PackageMismatch::Bindings);
        }
        let clauses = held.clauses().to_vec();
        Self::with_rows(
            read.admitted(),
            Some(read.canonical_bytes()),
            Some(SourceCheck { read, clauses }),
            rows,
            budget,
        )
    }

    /// The package constructed from the emitted bytes read back, paired with
    /// the in-process package the read admitted them for. Each
    /// `temporal_clause_names` row names its clause by `{ declaration,
    /// occurrence }`, and the checked graph's clause of that name is the
    /// clause the cross-check compares.
    ///
    /// # Errors
    ///
    /// [`PackageMismatch::AmbiguousName`] when two clauses of the checked
    /// graph carry one name or two name rows pair to one occurrence, and
    /// [`PackageMismatch::Exhausted`] when `budget`, the caller's one native
    /// allowance for the pass, runs out.
    pub fn from_read(
        read: &'p AdmittedPackageRead<'p>,
        budget: &mut NativeJoinBudget,
    ) -> Result<Self, PackageMismatch> {
        let rows = PackageRows::of_read(read)?;
        let graph = read.source().checked();
        let mut clauses: Vec<TemporalClauseRef> = Vec::new();
        for row in &rows.names {
            let mut named = graph
                .temporal_clauses()
                .iter()
                .enumerate()
                .filter(|(_, node)| node.clause().name() == row.name.as_ref());
            let Some((clause, _)) = named.next() else {
                continue;
            };
            if named.next().is_some()
                || clauses.iter().any(|found| {
                    fsl_package_base::internal::temporal_clause_ref_position(found) == clause
                })
            {
                return Err(PackageMismatch::AmbiguousName);
            }
            clauses.push(fsl_package_base::internal::temporal_clause_ref(
                row.declaration.clone(),
                row.occurrence,
                clause,
            ));
        }
        Self::with_rows(
            read.admitted(),
            Some(read.canonical_bytes()),
            Some(SourceCheck { read, clauses }),
            rows,
            budget,
        )
    }

    /// The package constructed from a package read from its bytes alone
    /// (FR-531, FR-532). It holds no source, so no clause is cross-checked:
    /// the package is evaluated as admitted. The temporal call reads nothing
    /// but the package and its owner type projections. Projections the bare
    /// package already retained are borrowed. Otherwise capture types are
    /// projected once under `budget`, the caller's native allowance for the
    /// pass; evaluation neither projects nor copies them again.
    ///
    /// # Errors
    ///
    /// [`PackageMismatch::AmbiguousName`] when two `temporal_clause_names`
    /// rows pair to one `{ declaration, occurrence }`, or
    /// [`PackageMismatch::Exhausted`] when a capture projection consumes
    /// `budget`.
    pub fn from_package(
        bare: &'p BarePackage<'p>,
        budget: &mut NativeJoinBudget,
    ) -> Result<Self, PackageMismatch> {
        let rows = PackageRows::of_bare(bare)?;
        let retained = bare.exact_type_projections();
        let mut complete = true;
        for row in &rows.names {
            let subject = temporal_subject(
                bare.package(),
                &row.declaration,
                budget.bounds(),
                budget.storage(),
            )
            .map_err(PackageMismatch::Stopped)?;
            // Unreadable clauses keep their existing subject-stage refusal.
            if let Ok(view) = subject {
                if !view
                    .captures()
                    .iter()
                    .all(|initializer| retained.contains_key(initializer))
                {
                    complete = false;
                    break;
                }
            }
        }
        let projections = if complete {
            std::borrow::Cow::Borrowed(retained)
        } else {
            let empty = SelectedExactIdentities::empty();
            let identities = bare.identities().unwrap_or(&empty);
            std::borrow::Cow::Owned(Self::project_captures(
                bare.package(),
                &rows,
                identities,
                budget,
            )?)
        };
        let time_unit_scales = collect_time_unit_scales(
            bare.package(),
            &rows,
            None,
            Some(bare),
            budget.bounds(),
            budget.storage(),
        )
        .map_err(PackageMismatch::Stopped)?;
        Ok(Self::assemble(
            bare.package(),
            bare.canonical_bytes(),
            None,
            projections,
            time_unit_scales,
            rows,
        ))
    }

    fn with_rows(
        package: &'p CheckedPackageV2,
        canonical_package_bytes: Option<&'p [u8]>,
        source: Option<SourceCheck<'p>>,
        rows: PackageRows,
        budget: &mut NativeJoinBudget,
    ) -> Result<Self, PackageMismatch> {
        let identities = match source.as_ref().map(|held| {
            fsl_package_base::CheckedPackage::selected_rows(held.read.source())
                .exact_identities(held.read.admitted(), budget)
        }) {
            Some(Ok(identities)) => identities,
            Some(Err(refusal))
                if fsl_semantics::model::intake::is_native_budget_denial(&refusal) =>
            {
                return Err(PackageMismatch::Exhausted(Box::new(
                    fsl_package_base::NativeJoinFailure::from(refusal).with_budget(budget),
                )));
            }
            Some(Err(_)) | None => SelectedExactIdentities::empty(),
        };
        let projections = Self::project_captures(package, &rows, &identities, budget)?;
        let time_unit_scales = collect_time_unit_scales(
            package,
            &rows,
            source.as_ref(),
            None,
            budget.bounds(),
            budget.storage(),
        )
        .map_err(PackageMismatch::Stopped)?;
        Ok(Self::assemble(
            package,
            canonical_package_bytes,
            source,
            std::borrow::Cow::Owned(projections),
            time_unit_scales,
            rows,
        ))
    }

    fn project_captures(
        package: &CheckedPackageV2,
        rows: &PackageRows,
        identities: &SelectedExactIdentities,
        budget: &mut NativeJoinBudget,
    ) -> Result<
        BTreeMap<CheckedNodeId, Result<ExactTypeProjection, ExactTypeProjectionError>>,
        PackageMismatch,
    > {
        let mut projections = BTreeMap::new();
        for row in &rows.names {
            let subject =
                temporal_subject(package, &row.declaration, budget.bounds(), budget.storage())
                    .map_err(PackageMismatch::Stopped)?;
            let Ok(view) = subject else {
                // Unreadable clauses keep their existing subject-stage refusal.
                continue;
            };
            for initializer in view.captures() {
                if projections.contains_key(initializer) {
                    continue;
                }
                let projection = package.project_exact_type(initializer, identities, budget);
                let projection = match projection {
                    Err(denial)
                        if fsl_semantics::model::intake::is_native_budget_denial(&denial) =>
                    {
                        return Err(PackageMismatch::Exhausted(Box::new(
                            fsl_package_base::NativeJoinFailure::from(denial).with_budget(budget),
                        )));
                    }
                    projection => projection,
                };
                projections.insert(initializer.clone(), projection);
            }
        }
        Ok(projections)
    }

    fn assemble(
        package: &'p CheckedPackageV2,
        canonical_package_bytes: Option<&'p [u8]>,
        source: Option<SourceCheck<'p>>,
        projections: std::borrow::Cow<
            'p,
            BTreeMap<CheckedNodeId, Result<ExactTypeProjection, ExactTypeProjectionError>>,
        >,
        time_unit_scales: BTreeMap<Box<str>, ClockScale>,
        rows: PackageRows,
    ) -> Self {
        let activation_map = activation_relation(package)
            .into_iter()
            .map(|(control, clause)| ActivationRow { control, clause })
            .collect();
        Self {
            package,
            canonical_package_bytes,
            source,
            projections,
            rows,
            activation_map,
            time_unit_scales,
            progress_capacity: DEFAULT_COVERED_POSITIONS,
            max_window_values: crate::temporal::DEFAULT_MAX_WINDOW_VALUES,
        }
    }

    /// The package with `progress.covered_positions` (FR-255) set to
    /// `positions`.
    #[must_use]
    pub fn with_progress_capacity(mut self, positions: u64) -> Self {
        self.progress_capacity = positions;
        self
    }

    /// The package with the system's `monitor.max_window_values` ceiling.
    #[must_use]
    pub fn with_max_window_values(mut self, values: u64) -> Self {
        self.max_window_values = values;
        self
    }

    /// The rows the package holds.
    pub fn rows(&self) -> &PackageRows {
        &self.rows
    }

    /// The temporal subject view of `clause`, read from the package.
    ///
    /// # Errors
    ///
    /// [`ViewRefusal`] as `temporal_subject` states, inside the stop of
    /// reading the view under `bounds` and `storage`.
    pub fn temporal_subject(
        &self,
        clause: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<TemporalSubjectView<'p>, ViewRefusal>, Stop> {
        temporal_subject(self.package, clause, bounds, storage)
    }

    /// The held `profile_selections` row `view`'s clause selects.
    pub fn profile(&self, view: &TemporalSubjectView<'_>) -> Option<&CheckedSelection> {
        self.rows.profile_selections.iter().find(|row| {
            row.role == view.profile().role && row.definition == view.profile().definition
        })
    }

    /// The held `temporal_bindings` row of the node's only occurrence;
    /// `None` when the lock selects no clock configuration for it and `None`
    /// for a node with several occurrences, which [`Self::clock_of`] answers.
    pub fn clock(&self, view: &TemporalSubjectView<'_>) -> Option<&TemporalBinding> {
        match view.occurrences() {
            [only] => self.clock_of(only),
            _ => None,
        }
    }

    /// The held `temporal_bindings` row keyed by `occurrence`'s
    /// `{ declaration, role, ordinal }`, never by position.
    pub fn clock_of(&self, occurrence: &ClauseOccurrence) -> Option<&TemporalBinding> {
        self.rows
            .bindings
            .iter()
            .find(|row| row.declaration == occurrence.node && row.occurrence == occurrence.ordinal)
    }

    /// The facts the call reads about `clause`'s occurrence `occurrence`
    /// (FR-515, FR-532): the held rows, the [`ClauseFacts`] built from the
    /// package's nodes and rows and the instance-bound atoms derived from the
    /// view's `binders()`.
    ///
    /// # Errors
    ///
    /// `Err(CallFailure::Admission)` with cause `clause-root-unresolved` for
    /// a clause the package does not hold, `occurrence-required` or
    /// `occurrence-unknown` as FR-516 states, and `clause-unreadable` for a
    /// clause whose name, profile, captures or atoms cannot be read.
    pub fn subject(
        &self,
        clause: &CheckedNodeId,
        occurrence: Option<&CheckedOccurrence>,
        ctx: &EvalContext<'_>,
    ) -> Result<EvidenceSubject<'_>, CallFailure> {
        let unresolved = || refusal("clause-root-unresolved", "clause", &[]);
        let unreadable = |reason: &'static str| {
            refusal(
                "clause-unreadable",
                "clause",
                &[("reason", reason.to_owned())],
            )
        };
        let view = self
            .temporal_subject(clause, ctx.bounds(), ctx.builder())
            .map_err(subject_stop)?
            .map_err(|_| unresolved())?;
        let occurrences: Vec<SubjectOccurrence<'_>> = view
            .occurrences()
            .iter()
            .map(|found| {
                let source_map = self
                    .package
                    .source_map()
                    .iter()
                    .find(|entry| {
                        entry.node_id == found.node
                            && entry.role == found.role
                            && entry.ordinal == found.ordinal
                    })
                    .ok_or_else(|| fault("admitted-occurrence-has-a-source-map-entry"))?;
                Ok(SubjectOccurrence {
                    occurrence: CheckedOccurrence {
                        role: found.role.clone(),
                        ordinal: found.ordinal,
                    },
                    clock: self.clock_of(found),
                    source_map,
                })
            })
            .collect::<Result<_, CallFailure>>()?;
        let chosen = select_occurrence(&occurrences, occurrence)?;
        let ordinal = chosen.occurrence.ordinal;
        let clock_name: Box<str> = chosen
            .clock
            .map(|row| row.clock_name.clone())
            .unwrap_or_default();
        let named = self
            .rows
            .names
            .iter()
            .find(|row| row.declaration == *clause && row.occurrence == ordinal)
            .ok_or_else(|| unreadable("clause-name"))?;
        let profile_row = self
            .profile(&view)
            .ok_or_else(|| unreadable("profile-selection"))?;
        let profile = finite_window_profile(profile_row.definition.identity.as_ref())
            .ok_or_else(|| unreadable("profile-unknown"))?;
        let graph = view.formula_graph();
        let formula = ClauseFormula::of_graph(graph, ctx).map_err(subject_stop)?;
        let reads = view_bound_atoms(&view, ctx.bounds(), ctx.builder())
            .map_err(subject_stop)?
            .map_err(|_| unreadable("atom-count"))?;
        let instance_bound =
            bound_atom_indices(graph, &reads).ok_or_else(|| unreadable("atom-count"))?;
        let mut captures: Vec<(Box<str>, StorageBox<filament_exact::ValueType>)> = Vec::new();
        for (initializer, name) in view.captures().iter().zip(view.capture_names()) {
            let projected = self
                .projections
                .get(initializer)
                .and_then(|projection| projection.as_ref().ok())
                .ok_or_else(|| unreadable("capture-type"))?;
            let declared = projected
                .value_type()
                .checked_copy(ctx.bounds(), ctx.builder())
                .and_then(|declared| StorageBox::admitted(declared, ctx.bounds(), ctx.builder()))
                .map_err(subject_stop)?;
            captures.push((name.as_str().into(), declared));
        }
        if let Some(source) = &self.source {
            let found = source
                .clauses
                .iter()
                .find(|found| {
                    let (declaration, occurrence) =
                        fsl_package_base::internal::temporal_clause_ref_fields(found);
                    declaration == clause && occurrence == ordinal
                })
                .ok_or_else(unresolved)?;
            let node = source
                .read
                .source()
                .checked()
                .temporal_clauses()
                .get(fsl_package_base::internal::temporal_clause_ref_position(
                    found,
                ))
                .ok_or_else(unresolved)?;
            let evaluator_clause = node.clause();
            let same = same_formula(graph, evaluator_clause.formula(), &Numbers::of(ctx))
                .map_err(subject_stop)?;
            if !same {
                return Err(unreadable("formula-differs"));
            }
        }
        let activation = match view.activation() {
            WireActivation::Origin => Activation::Origin,
            WireActivation::Each { guard, .. } => Activation::Each {
                guarded: guard.is_some(),
            },
        };
        let facts = ClauseFacts::new(
            named.name.clone(),
            activation,
            profile,
            clock_name.clone(),
            captures,
            formula,
        );
        let key = view
            .declaration_key(ctx.bounds(), ctx.builder())
            .map_err(subject_stop)?
            .ok_or_else(unresolved)?;
        let time_unit_scale = chosen
            .clock
            .and_then(|clock| {
                let unit = clock_time_unit(&clock.clock)?;
                self.time_unit_scales.get(unit).cloned()
            })
            .unwrap_or(ClockScale::Count);
        Ok(EvidenceSubject {
            package_identity: self.package.name().to_owned(),
            canonical_package_bytes: self.canonical_package_bytes,
            time_unit_scale,
            declaration: &named.declaration,
            signal: view.over(),
            profile: profile_row,
            occurrences,
            facts,
            instance_bound,
            activation_map: &self.activation_map,
            progress: LedgerBinding {
                package: self.package.name().to_owned(),
                clause: key,
                occurrence: ordinal,
                clock: clock_name.to_string(),
                profile: profile.identity().to_owned(),
            },
            progress_capacity: self.progress_capacity,
            max_window_values: self.max_window_values,
        })
    }

    /// Evaluate the temporal clause `clause` over `request` (FR-516): the
    /// call of [`evaluate_temporal_evidence`] over [`Self::subject`], with
    /// the request's `occurrence` selecting the clause occurrence and its
    /// clock row by key.
    ///
    /// # Errors
    ///
    /// As [`Self::subject`] and [`evaluate_temporal_evidence`] state.
    pub fn evaluate_temporal_evidence(
        &self,
        producer: &filament_observation::AdmittedStaticBundle,
        clause: &CheckedNodeId,
        request: &EvidenceRequest,
        ctx: &mut EvalContext<'_>,
    ) -> Result<EvaluatedEvidence, CallFailure> {
        let subject = self.subject(clause, request.occurrence.as_ref(), &*ctx)?;
        evaluate_temporal_evidence(producer, &subject, request, ctx)
    }
}

/// The evaluator profile a lock row's definition identity names. The timed
/// profile is named too: the evaluator refuses it as the in-process route
/// does (`not-finite-window-profile`).
fn finite_window_profile(identity: &str) -> Option<TemporalProfile> {
    filament_checked::model::temporal::TemporalProfile::ALL
        .into_iter()
        .find(|profile| profile.identity() == identity)
}

/// The atom indices of the instance-bound atoms (FR-532 "Atom index"), given
/// for each atom use of `graph` in pre-order whether its inputs read an
/// instance binder (`reads`, FR-515 `instance_bound_atoms`). A shared atom
/// node has one index. `None` when `reads` and the atom entries differ in
/// number (FR-516 `clause-unreadable` `atom-count`).
#[doc(hidden)]
pub fn bound_atom_indices(graph: &[FormulaNodeUse<'_>], reads: &[bool]) -> Option<BTreeSet<u64>> {
    let atoms = graph
        .iter()
        .filter(|entry| entry.kind().is_some_and(FormulaOperation::is_atom))
        .count();
    if atoms != reads.len() {
        return None;
    }
    let numbers = atom_numbers(graph);
    Some(
        graph
            .iter()
            .zip(numbers)
            .filter(|(entry, _)| entry.kind().is_some_and(FormulaOperation::is_atom))
            .zip(reads)
            .filter_map(|((_, number), bound)| bound.then_some(number).flatten())
            .collect(),
    )
}

/// The part of an interval the two formulas compare.
#[derive(Clone, Debug, Eq, PartialEq)]
enum IntervalKey {
    Steps {
        lower: u64,
        upper: Option<u64>,
    },
    Timed {
        lower: (String, String),
        upper: Option<(String, String)>,
        closed: (bool, bool),
    },
}

/// The operation identity of `node` and its interval.
fn operation_of(
    node: &FormulaNode,
    numbers: &Numbers<'_>,
) -> Result<Option<(&'static str, Option<IntervalKey>)>, Stop> {
    use filament_semantic_value::bound::TemporalUpper;
    let pair = |ratio: &filament_exact::Rational| -> Result<(String, String), Stop> {
        Ok((
            numbers.decimal(ratio.numerator())?,
            numbers.decimal(ratio.denominator())?,
        ))
    };
    let key = |interval: &Option<CheckedInterval>| -> Result<Option<IntervalKey>, Stop> {
        Ok(match interval {
            None => None,
            Some(CheckedInterval::Steps(steps)) => Some(IntervalKey::Steps {
                lower: steps.lower(),
                upper: match steps.upper() {
                    TemporalUpper::Finite(upper) => Some(upper),
                    TemporalUpper::Open => None,
                },
            }),
            // A finite-window clause holds only step intervals (FR-326): a
            // timed interval is the timed profile's, in its rational form.
            Some(CheckedInterval::Timed(timed)) => Some(IntervalKey::Timed {
                lower: pair(timed.lower())?,
                upper: match timed.upper() {
                    Some(upper) => Some(pair(upper)?),
                    None => None,
                },
                closed: (timed.lower_closed(), timed.upper_closed()),
            }),
        })
    };
    Ok(Some(match node {
        FormulaNode::Constant(true) => ("filament.op.temporal.true", None),
        FormulaNode::Constant(false) => ("filament.op.temporal.false", None),
        FormulaNode::Holds => ("filament.op.temporal.holds", None),
        FormulaNode::Aggregate => ("filament.op.temporal.aggregate", None),
        FormulaNode::Not(_) => ("filament.op.temporal.not", None),
        FormulaNode::And(..) => ("filament.op.temporal.and", None),
        FormulaNode::Or(..) => ("filament.op.temporal.or", None),
        FormulaNode::Implies(..) => ("filament.op.temporal.implies", None),
        FormulaNode::Unary {
            operator, interval, ..
        } => (
            match operator {
                UnaryTemporal::Eventually => "filament.op.temporal.eventually",
                UnaryTemporal::Always => "filament.op.temporal.always",
                UnaryTemporal::Once => "filament.op.temporal.once",
                UnaryTemporal::Historically => "filament.op.temporal.historically",
            },
            key(interval)?,
        ),
        FormulaNode::Binary {
            operator, interval, ..
        } => (
            match operator {
                BinaryTemporal::Until => "filament.op.temporal.until",
                BinaryTemporal::Release => "filament.op.temporal.release",
                BinaryTemporal::Since => "filament.op.temporal.since",
                BinaryTemporal::Triggered => "filament.op.temporal.triggered",
            },
            key(interval)?,
        ),
    }))
}

/// The interval of a package entry as [`operation_of`] keys the checked one;
/// `None` for a bound that is no step count.
fn graph_key(
    node: &FormulaNodeUse<'_>,
    numbers: &Numbers<'_>,
) -> Result<Option<Option<IntervalKey>>, Stop> {
    use filament_contract_model::CheckedIntervalEnd::Closed;
    use filament_contract_model::CheckedOperationInterval as Interval;
    let pair = |bound: &filament_contract_model::CheckedOperationRational| {
        Ok::<_, Stop>((
            numbers.decimal(&bound.numerator)?,
            numbers.decimal(&bound.denominator)?,
        ))
    };
    let count = |value: &filament_exact::Integer| value.to_u64();
    Ok(Some(match node.interval.as_ref() {
        None => None,
        Some(Interval::Integer { lower, upper }) => {
            let Some(lower) = count(lower) else {
                return Ok(None);
            };
            let upper = match upper {
                None => None,
                Some(upper) => match count(upper) {
                    Some(upper) => Some(upper),
                    None => return Ok(None),
                },
            };
            Some(IntervalKey::Steps { lower, upper })
        }
        Some(Interval::Timed {
            lower,
            upper,
            lower_end,
            upper_end,
        }) => match upper {
            Some(upper) if counts_ticks(lower, upper, lower_end, upper_end) => {
                match (count(&lower.numerator), count(&upper.numerator)) {
                    (Some(lower), Some(upper)) => Some(IntervalKey::Steps {
                        lower,
                        upper: Some(upper),
                    }),
                    _ => return Ok(None),
                }
            }
            _ => Some(IntervalKey::Timed {
                lower: pair(lower)?,
                upper: match upper.as_ref() {
                    Some(upper) => Some(pair(upper)?),
                    None => None,
                },
                closed: (*lower_end == Closed, *upper_end == Closed),
            }),
        },
    }))
}

/// Whether the package's `graph` and the in-process `formula` are the same
/// formula: walked in pre-order, one entry per use of a node, each entry has
/// the same operation, interval and operand positions, and the two have the
/// same length. The evaluator's truth is computed on the in-process formula
/// and its work counters and atom mapping on the package's, so the two must
/// agree for the call to assess the clause the package holds (FR-515 "One
/// evaluator formula"). A bound or an interruption of rendering an interval
/// is the stop.
fn same_formula(
    graph: &[FormulaNodeUse<'_>],
    formula: &CheckedFormula,
    numbers: &Numbers<'_>,
) -> Result<bool, Stop> {
    let mut position = 0_usize;
    let mut operands: Vec<Vec<usize>> = vec![Vec::new(); graph.len()];
    let mut pending = vec![(formula.root(), None::<usize>)];
    while let Some((id, parent)) = pending.pop() {
        let (Some(entry), Some(node)) = (graph.get(position), formula.nodes().get(id.index()))
        else {
            return Ok(false);
        };
        let Some((operation, interval)) = operation_of(node, numbers)? else {
            return Ok(false);
        };
        if entry.operation != operation || graph_key(entry, numbers)? != Some(interval) {
            return Ok(false);
        }
        if let Some(parent) = parent {
            let Some(listed) = operands.get_mut(parent) else {
                return Ok(false);
            };
            listed.push(position);
        }
        let own: Vec<_> = node.operands().collect();
        pending.extend(
            own.into_iter()
                .rev()
                .map(|operand| (operand, Some(position))),
        );
        position += 1;
    }
    Ok(position == graph.len()
        && graph
            .iter()
            .zip(&operands)
            .all(|(entry, listed)| entry.operands == *listed))
}

/// The checked `holds` operand for each native atom index. Aggregate atoms
/// have no Boolean operand. Shared atoms keep their one evaluator index.
pub fn native_atom_operands(view: &TemporalSubjectView<'_>) -> Vec<Option<CheckedNodeId>> {
    let graph = view.formula_graph();
    let numbers = atom_numbers(graph);
    let mut operands = Vec::new();
    let mut leaves = view.predicate_leaves().iter();
    for (entry, number) in graph.iter().zip(numbers) {
        let operand = if entry.kind() == Some(FormulaOperation::Holds) {
            leaves.next().cloned()
        } else {
            None
        };
        if let Some(number) = number.and_then(|number| usize::try_from(number).ok()) {
            if operands.len() <= number {
                operands.resize(number + 1, None);
            }
            if operand.is_some() {
                operands[number] = operand;
            }
        }
    }
    operands
}

#[cfg(test)]
mod tests {
    use super::{finite_window_profile, operation_of, Numbers};
    use filament_checked::model::temporal::{FormulaNode, TemporalProfile};

    /// FR-516 "Window aggregate atoms": the package cross-check reads no
    /// aggregate node, so `same_formula` never takes it for a `holds` atom.
    #[test]
    fn an_aggregate_node_has_a_package_operation() {
        // The provider's `Aggregate` and `Holds` are unit variants; their
        // source spans are read from `TemporalClauseFacts`, asserted in
        // `an_aggregate_and_a_holds_atom_read_their_source_spans_from_the_clause_facts`
        // (tests/it/package_aggregate_route.rs).
        let bounds = crate::temporal::testing::bounds();
        crate::temporal::testing::with_context(&bounds, |ctx| {
            let numbers = Numbers::of(&*ctx);
            assert_eq!(
                operation_of(&FormulaNode::Aggregate, &numbers),
                Ok(Some(("filament.op.temporal.aggregate", None)))
            );
            assert_eq!(
                operation_of(&FormulaNode::Holds, &numbers)
                    .map(|operation| operation.map(|(identity, _)| identity)),
                Ok(Some("filament.op.temporal.holds"))
            );
        });
    }

    /// FR-532 `profile`, FR-531-AC-6: the closed table of the finite-window
    /// profile identities and the infinite-trace profile; any other identity
    /// is `profile-unknown`.
    #[test]
    fn only_the_finite_window_and_infinite_trace_identities_name_a_profile() {
        for (identity, profile) in [
            (
                "filament.temporal.event-position.false-extension/v1",
                TemporalProfile::EventPositionFalseExtension,
            ),
            (
                "filament.temporal.fixed-sample.false-extension/v1",
                TemporalProfile::FixedSampleFalseExtension,
            ),
            (
                "filament.temporal.timestamped-event.finite-window/v1",
                TemporalProfile::TimestampedEventFiniteWindow,
            ),
            (
                "filament.temporal.infinite-trace/v1",
                TemporalProfile::InfiniteTrace,
            ),
        ] {
            assert_eq!(finite_window_profile(identity), Some(profile));
        }
        assert_eq!(
            finite_window_profile("filament.temporal.timed/v1"),
            Some(TemporalProfile::Timed)
        );
        for unknown in ["filament.temporal.event-position.false-extension/v2", ""] {
            assert_eq!(finite_window_profile(unknown), None, "{unknown}");
        }
    }
}
