// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]

//! FR-940: source attribution of an explicitly selected admitted occurrence.
//!
//! Child paths identify semantic visits; only the source map supplies byte
//! regions. This reader never obtains source text or selects an occurrence
//! merely because its structural node matches.

use std::cmp::Ordering;

use filament_contract_model::{
    CheckedBodyLocationOrigin, CheckedBodyLocationReadError, CheckedKeyOrdinal, CheckedNodeId,
    CheckedOccurrence, CheckedPackageV2, NativeJoinLocus,
};
use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::provenance::SourceRegion;
use ix_trace_rs::implements;

use crate::native_row::{self, NativeLedger, NativeRowError};

mod visits;
pub(crate) use visits::{NativeKeys, VisitFunding, VisitKeys};

/// One exact admitted occurrence and its selected source region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OccurrenceSource {
    /// Structural occurrence identity, including its role and ordinal.
    pub occurrence: OccurrenceKey,
    /// The source map's byte region, without source text.
    pub region: SourceRegion,
}

impl OccurrenceSource {
    /// Compare source positions only when both regions name the same source.
    /// Equal starts are broken by end, then the explicit occurrence origin.
    /// Different source identities carry no declaration-order relationship.
    pub fn same_source_order(&self, other: &Self) -> Option<Ordering> {
        (self.region.source() == other.region.source()).then(|| {
            self.region
                .start()
                .cmp(&other.region.start())
                .then_with(|| self.region.end().cmp(&other.region.end()))
                .then_with(|| self.occurrence.origin().cmp(other.occurrence.origin()))
        })
    }
}

/// The complete identity of a captured function-body visit.
pub struct BodySourceCoordinate<'a> {
    /// The owning local function, never a function from a different package.
    pub function: &'a CheckedNodeId,
    /// The application reached by this visit.
    pub application: &'a CheckedNodeId,
    /// The application's explicit role and ordinal.
    pub occurrence: &'a CheckedOccurrence,
    /// The captured term coordinate within that occurrence.
    pub term_ordinal: u64,
    /// The reconstructed semantic child path, not a byte span.
    pub path: &'a [CheckedKeyOrdinal],
}

/// Why an admitted occurrence has no unique selected source attribution.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum OccurrenceSourceRefusal {
    /// The selected node is absent from the owning admitted package.
    #[error("unknown source node")]
    UnknownNode,
    /// The explicit role and ordinal are not one of the node's occurrences.
    #[error("unknown source occurrence")]
    UnknownOccurrence,
    /// The source map contains no region for the selected occurrence.
    #[error("source region is unavailable")]
    MissingRegion,
    /// More than one region requires an explicit region selection.
    #[error("source region selection is ambiguous")]
    AmbiguousRegion,
    /// The supplied region is not one of the occurrence's admitted regions.
    #[error("selected region does not belong to the occurrence")]
    UnknownRegion,
    /// The existing bounded body-location reader refused the visit.
    #[error(transparent)]
    Body(#[from] CheckedBodyLocationReadError),
    /// The admitted consuming-use reader refused the exact root or visit.
    #[error(transparent)]
    Use(#[from] filament_contract_model::CheckedUseLocationReadError),
    /// The caller's bounds, cancellation or storage stopped the read.
    #[error("occurrence source read stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

/// The complete selection of one consuming-use source row.
pub struct UseSourceCoordinate<'a> {
    /// Actual declaration, claim occurrence and closed consuming slot.
    pub root: &'a filament_contract_model::CheckedUseLocationRoot,
    /// Raw row-bearing wire visit within that exact root.
    pub visit: u64,
}

/// An exact-use read preserves its native allowance and original IR refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum UseSourceRefusal {
    /// A prepaid explicit collection reservation failed in its original units.
    #[error("consuming-use reservation of {additional} additional entries failed: {source}")]
    Allocation {
        /// Additional entry capacity requested from the owning collection.
        additional: u128,
        /// Original opaque capacity/allocation error.
        source: std::collections::TryReserveError,
    },
    /// A checked native size or capacity cannot be represented.
    #[error("consuming-use size overflow")]
    SizeOverflow,
    /// An admitted source association is unavailable.
    #[error(transparent)]
    Source(#[from] OccurrenceSourceRefusal),
    /// The invocation's original work or storage owner denied a charge.
    #[error(transparent)]
    Native(#[from] NativeRowError),
    /// The existing structural-key owner refused materialization.
    #[error(transparent)]
    Key(#[from] crate::wire_id::StructuralKeyMaterializationError),
    /// Setup failed before IR exposed its successfully paid prefix.
    #[error("consuming-use reconstruction accounting is unavailable ({followup})")]
    SetupAccountingUnavailable {
        /// The narrowly scoped owner followup supplying setup accounting.
        followup: &'static str,
    },
}

impl UseSourceRefusal {
    /// The caller's stop this refusal retains, if a stop refused the read.
    pub fn stop(&self) -> Option<&filament_exact::Stop> {
        use crate::wire_id::StructuralKeyMaterializationError as Key;
        match self {
            Self::Source(OccurrenceSourceRefusal::Stopped(stop))
            | Self::Source(OccurrenceSourceRefusal::Use(
                filament_contract_model::CheckedUseLocationReadError::Stopped(stop),
            ))
            | Self::Key(Key::Stopped { stop, .. }) => Some(stop),
            Self::Native(error) => error.stop(),
            _ => None,
        }
    }

    /// Stable cause spelling without allocating a diagnostic envelope.
    #[implements("FR-531-AC-69")]
    pub fn catalog_cause(&self) -> &'static str {
        self.catalog_entry().1
    }

    /// The stable existing catalog family of the untouched owner refusal.
    #[implements("FR-531-AC-69")]
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        let (code, cause) = self.catalog_entry();
        filament_semantic_value::catalog::CatalogCode::new(code.as_str(), cause)
    }

    fn catalog_entry(&self) -> (fsl_foundation::Code, &'static str) {
        use crate::wire_id::StructuralKeyMaterializationError as Key;
        use fsl_foundation::Code;
        if let Some(stop) = self.stop() {
            return (stop_code(stop), stop_cause(stop));
        }
        match self {
            Self::Source(OccurrenceSourceRefusal::Use(
                filament_contract_model::CheckedUseLocationReadError::VisitLimit { .. },
            )) => (Code::StageLimitExceeded, "exhausted_work"),
            Self::Key(Key::Allocation(_)) | Self::Allocation { .. } => {
                (Code::ResourceExhausted, "allocation-failed")
            }
            Self::SizeOverflow => (Code::ResourceExhausted, "size-overflow"),
            Self::SetupAccountingUnavailable { .. } => {
                (Code::UnknownRequiredFeature, "helper-unavailable")
            }
            Self::Source(_) | Self::Native(_) | Self::Key(_) => {
                (Code::InvalidPackage, "invalid-value")
            }
        }
    }
}

/// The catalog family of a read the caller's owners stopped with `stop`.
fn stop_code(stop: &filament_exact::Stop) -> fsl_foundation::Code {
    use fsl_foundation::Code;
    match stop {
        filament_exact::Stop::Cancelled { .. } => Code::Cancelled,
        filament_exact::Stop::ValueLimit { .. } => Code::StageLimitExceeded,
        filament_exact::Stop::Physical(_) => Code::ResourceExhausted,
        filament_exact::Stop::Semantic(_) => Code::RuntimeInvariant,
    }
}

/// The closed cause tag of a read the caller's owners stopped with `stop`.
fn stop_cause(stop: &filament_exact::Stop) -> &'static str {
    use filament_exact::{PhysicalStop, Stop};
    match stop {
        Stop::Physical(PhysicalStop::Allocation { .. }) => "allocation-failed",
        Stop::Physical(PhysicalStop::Capacity { .. }) => "reservation-size-overflow",
        Stop::ValueLimit { .. } | Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => {
            "insufficient-next-charge"
        }
        Stop::Cancelled { .. } => "cancelled",
        Stop::Semantic(_) => "established-invariant-broken",
    }
}

/// One immutable, strictly admitted root range, without a second semantic walk.
pub(crate) struct AdmittedUseRows<'p> {
    rows: &'p [filament_contract_model::CheckedUseSemanticLocation],
}

impl<'p> AdmittedUseRows<'p> {
    pub(crate) fn rows(&self) -> &'p [filament_contract_model::CheckedUseSemanticLocation] {
        self.rows
    }
}

/// Select one exact root from the provider's already admitted typed sidecar.
/// Every row inspection belongs to the invocation's original allowance.
#[implements("FR-531-AC-65", "FR-531-AC-69")]
pub(crate) fn admitted_use_rows<'p, B: VisitFunding>(
    package: &'p CheckedPackageV2,
    root: &filament_contract_model::CheckedUseLocationRoot,
    budget: &mut B,
) -> Result<AdmittedUseRows<'p>, B::Failure> {
    admitted_use_rows_using(package, budget, |held, _| Ok(held == root))
}

pub(crate) fn admitted_use_rows_native<'p>(
    package: &'p CheckedPackageV2,
    declaration: &CheckedNodeId,
    occurrence: u64,
    slot: filament_contract_model::CheckedUseLocationSlot,
    input: &mut crate::input_preparation::InputPreparation<'_>,
) -> Result<AdmittedUseRows<'p>, crate::bare_term::ImportedClauseFailure> {
    use crate::input_preparation::InputPreparationFailure;
    admitted_use_rows_using(package, input, |held, input| {
        if held.occurrence != occurrence || held.slot != slot {
            return Ok(false);
        }
        let order = crate::wire_id::compare_node_ids_with(&held.declaration, declaration, input)
            .map_err(|failure| {
                input.first_stop().map_or(
                    InputPreparationFailure::Codec(failure),
                    InputPreparationFailure::Stop,
                )
            })?;
        Ok(order.is_eq())
    })
}

fn admitted_use_rows_using<'p, B: VisitFunding>(
    package: &'p CheckedPackageV2,
    budget: &mut B,
    mut same_root: impl FnMut(
        &filament_contract_model::CheckedUseLocationRoot,
        &mut B,
    ) -> Result<bool, B::Failure>,
) -> Result<AdmittedUseRows<'p>, B::Failure> {
    use filament_contract_model::CheckedUseLocationReadError as ReadError;
    let locus = budget.begin("admitted_use_rows")?;
    let all = package
        .checked_term_data()
        .and_then(|data| data.use_locations.as_deref())
        .ok_or(OccurrenceSourceRefusal::Use(ReadError::Unavailable))?;
    let mut first = None;
    let mut end = 0;
    let mut closed = false;
    for (index, row) in all.iter().enumerate() {
        native_row::work(budget, locus, 1)?;
        if same_root(&row.root, budget)? {
            if closed {
                return Err(OccurrenceSourceRefusal::Use(ReadError::MissingRow).into());
            }
            first.get_or_insert(index);
            end = index + 1;
        } else if first.is_some() {
            closed = true;
        }
    }
    Ok(AdmittedUseRows {
        rows: first.map_or(&all[..0], |start| &all[start..end]),
    })
}

/// Copy only the selected row's admitted source facts, sharing the existing
/// structural-key owner across every visit in a projection.
#[implements("FR-531-AC-66", "FR-531-AC-69")]
pub(crate) fn source_from_use_row<B: VisitFunding>(
    package: &CheckedPackageV2,
    row: &filament_contract_model::CheckedUseSemanticLocation,
    keys: &mut impl VisitKeys<B>,
    budget: &mut B,
) -> Result<OccurrenceSource, B::Failure> {
    let locus = budget.begin("consuming_use_source")?;
    let node = keys.application_key(package, &row.application, budget, locus)?;
    let role = row.occurrence.role.as_wire();
    native_row::text(budget, locus, role)?;
    native_row::text(budget, locus, &row.region.source.authority)?;
    native_row::text(budget, locus, &row.region.source.identity)?;
    let region = crate::read::source_region(&row.region)
        .map_err(|_| OccurrenceSourceRefusal::MissingRegion)?;
    Ok(OccurrenceSource {
        occurrence: OccurrenceKey::new(node, budget.origin(role, row.occurrence.ordinal)?),
        region,
    })
}

/// Resolve one explicit visit without repeating provider admission or entering
/// an opaque cursor setup whose failed paid prefix cannot be retained.
#[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
pub fn use_source(
    package: &CheckedPackageV2,
    coordinate: UseSourceCoordinate<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<OccurrenceSource, UseSourceRefusal> {
    let mut ledger = NativeLedger::new(bounds, storage)
        .map_err(crate::row_ledger::stopped("use_source"))?;
    let budget = &mut ledger;
    let selected = admitted_use_rows(package, coordinate.root, budget)?;
    let index = usize::try_from(coordinate.visit).map_err(|_| {
        OccurrenceSourceRefusal::Use(
            filament_contract_model::CheckedUseLocationReadError::MissingRow,
        )
    })?;
    let row = selected
        .rows()
        .get(index)
        .filter(|row| row.visit == coordinate.visit)
        .ok_or(OccurrenceSourceRefusal::Use(
            filament_contract_model::CheckedUseLocationReadError::MissingRow,
        ))?;
    source_from_use_row(package, row, &mut NativeKeys::new(), budget)
}

/// Incrementally decode the admitted source-relative path. The caller supplies
/// a legitimate projection root; no declaration name or index is inferred.
pub struct UsePathState {
    current: filament_semantic_value::location::ExpressionLocation,
    failed: bool,
}

impl UsePathState {
    #[implements("FR-531-AC-66", "FR-531-AC-69")]
    pub fn new(root: filament_semantic_value::location::ExpressionLocation) -> Self {
        Self {
            current: root,
            failed: false,
        }
    }

    fn copy_origin<B: VisitFunding>(
        location: &filament_semantic_value::location::ExpressionLocation,
        budget: &mut B,
        locus: NativeJoinLocus,
    ) -> Result<(), B::Error> {
        use filament_semantic_value::location::ExpressionOwner as Owner;
        match &location.origin {
            Owner::Body { function, .. } | Owner::Measure { function, .. } => {
                native_row::text(budget, locus, function)
            }
            Owner::TypeDeclaration { name } => native_row::text(budget, locus, name),
            Owner::StateClause { clause, .. } => native_row::text(budget, locus, clause),
            Owner::ModelOperationClause { operation, .. } => {
                native_row::text(budget, locus, operation)
            }
            Owner::Expression | Owner::ProtocolAttempt { .. } => Ok(()),
        }
    }

    #[implements("FR-531-AC-66", "FR-531-AC-69")]
    pub fn advance(
        &mut self,
        delta: &filament_contract_model::CheckedUseLocation,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<filament_semantic_value::location::ExpressionLocation, UseSourceRefusal> {
        let mut ledger =
            NativeLedger::new(bounds, storage)
                .map_err(crate::row_ledger::stopped("consuming_use_path"))?;
        self.advance_with(delta, &mut ledger)
    }

    #[implements("FR-531-AC-66", "FR-531-AC-69", "FR-940-AC-85")]
    pub(crate) fn advance_with<B: VisitFunding>(
        &mut self,
        delta: &filament_contract_model::CheckedUseLocation,
        budget: &mut B,
    ) -> Result<filament_semantic_value::location::ExpressionLocation, B::Failure> {
        let result = (|| {
            use filament_contract_model::CheckedUseLocationReadError as ReadError;
            let missing = || OccurrenceSourceRefusal::Use(ReadError::MissingRow);
            if self.failed {
                return Err(missing().into());
            }
            let locus = budget.begin("consuming_use_path")?;
            Self::copy_origin(&self.current, budget, locus)?;
            let mut current = self.current.clone();
            for _ in 0..delta.up {
                native_row::work(budget, locus, 1)?;
                Self::copy_origin(&current, budget, locus)?;
                current = current.parent().ok_or_else(missing)?;
            }
            for step in &delta.down {
                native_row::work(budget, locus, 1)?;
                let index = match step {
                    filament_contract_model::CheckedKeyOrdinal::Safe(value) => {
                        usize::try_from(*value).map_err(|_| missing())?
                    }
                    filament_contract_model::CheckedKeyOrdinal::BeyondSafe(text) => {
                        native_row::work(budget, locus, text.len() as u128)?;
                        text.parse::<usize>().map_err(|_| missing())?
                    }
                };
                native_row::items(budget, locus, 1)?;
                Self::copy_origin(&current, budget, locus)?;
                current = current.child(index);
            }
            Self::copy_origin(&current, budget, locus)?;
            self.current = current.clone();
            Ok(current)
        })();
        if result.is_err() {
            self.failed = true;
        }
        result
    }
}

/// Read the exact source region of an explicit occurrence in its owning
/// admitted package. Multiple regions require `selected`; none is guessed.
#[doc(hidden)]
pub fn occurrence_source(
    package: &CheckedPackageV2,
    application: &CheckedNodeId,
    occurrence: &CheckedOccurrence,
    selected: Option<&SourceRegion>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<OccurrenceSource, OccurrenceSourceRefusal> {
    let key = occurrence_key(package, application, occurrence, bounds, storage)?;
    source_for_key(
        package,
        application,
        occurrence,
        key,
        selected,
        &mut Unmetered,
    )
}

/// A metered attribution preserves the native denial separately from a
/// semantic attribution refusal, without changing legacy callers' enum.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub(crate) enum MeteredOccurrenceSourceRefusal {
    #[error(transparent)]
    Source(#[from] OccurrenceSourceRefusal),
    #[error(transparent)]
    Native(#[from] NativeRowError),
}

struct Unmetered;

trait SourceWork {
    type Error: From<OccurrenceSourceRefusal>;
    fn visit(&mut self) -> Result<(), Self::Error>;
    fn items(&mut self, count: usize) -> Result<(), Self::Error>;
    fn text(&mut self, value: &str) -> Result<(), Self::Error>;
}

impl SourceWork for Unmetered {
    type Error = OccurrenceSourceRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn items(&mut self, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
}

struct Metered<'a, 'l> {
    budget: &'a mut NativeLedger<'l>,
    locus: NativeJoinLocus,
}

impl SourceWork for Metered<'_, '_> {
    type Error = MeteredOccurrenceSourceRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(native_row::work(self.budget, self.locus, 1)?)
    }
    fn items(&mut self, count: usize) -> Result<(), Self::Error> {
        Ok(native_row::items(self.budget, self.locus, count)?)
    }
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        Ok(native_row::text(self.budget, self.locus, value)?)
    }
}

/// Read an occurrence on a composition whose admitted declaration and
/// structural key the caller already retained. No graph or body walk repeats.
pub(crate) fn composition_occurrence_source(
    package: &CheckedPackageV2,
    application: &CheckedNodeId,
    occurrence: &CheckedOccurrence,
    node: &NodeKey,
    budget: &mut NativeLedger<'_>,
) -> Result<OccurrenceSource, MeteredOccurrenceSourceRefusal> {
    let locus = native_row::start(budget, "component_composition")?;
    let mut work = Metered { budget, locus };
    let role = occurrence.role.as_wire();
    work.text(role)?;
    let origin = crate::exact::origin(role, occurrence.ordinal, work.budget.bounds(), work.budget.owner())
        .map_err(crate::row_ledger::stopped("component_composition"))?;
    let key = OccurrenceKey::new(node.clone(), origin);
    source_for_key(package, application, occurrence, key, None, &mut work)
}

fn source_for_key<W: SourceWork>(
    package: &CheckedPackageV2,
    application: &CheckedNodeId,
    occurrence: &CheckedOccurrence,
    key: OccurrenceKey,
    selected: Option<&SourceRegion>,
    work: &mut W,
) -> Result<OccurrenceSource, W::Error> {
    let mut found = None;
    for entry in package.source_map() {
        work.visit()?;
        if entry.node_id == *application
            && entry.role == occurrence.role
            && entry.ordinal == occurrence.ordinal
        {
            found = Some(entry);
            break;
        }
    }
    let entry = found.ok_or(OccurrenceSourceRefusal::MissingRegion)?;
    work.items(entry.regions.len())?;
    let mut regions = Vec::with_capacity(entry.regions.len());
    for region in &entry.regions {
        work.visit()?;
        work.text(&region.source.authority)?;
        work.text(&region.source.identity)?;
        regions.push(
            crate::read::source_region(region)
                .map_err(|_| OccurrenceSourceRefusal::MissingRegion)?,
        );
    }
    let region = match (selected, regions.as_slice()) {
        (Some(selected), _) => {
            let mut found = None;
            for region in &regions {
                work.visit()?;
                if region == selected {
                    found = Some(region);
                    break;
                }
            }
            found.ok_or(OccurrenceSourceRefusal::UnknownRegion)?
        }
        (None, [only]) => only,
        (None, []) => return Err(OccurrenceSourceRefusal::MissingRegion.into()),
        (None, _) => return Err(OccurrenceSourceRefusal::AmbiguousRegion.into()),
    };
    work.text(region.source().authority())?;
    work.text(region.source().identity())?;
    Ok(OccurrenceSource {
        occurrence: key,
        region: region.clone(),
    })
}

/// Validate the explicit occurrence even when a consumer needs its identity
/// alone, such as a captured function-body quantifier's witness.
pub(crate) fn occurrence_key(
    package: &CheckedPackageV2,
    application: &CheckedNodeId,
    occurrence: &CheckedOccurrence,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<OccurrenceKey, OccurrenceSourceRefusal> {
    let node = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.node_id == *application)
        .ok_or(OccurrenceSourceRefusal::UnknownNode)?;
    if application.package.as_ref() != package.name() {
        return Err(OccurrenceSourceRefusal::UnknownNode);
    }
    if !node.occurrences.contains(occurrence) {
        return Err(OccurrenceSourceRefusal::UnknownOccurrence);
    }
    let structural = package
        .structural_key(application)
        .ok_or(OccurrenceSourceRefusal::UnknownNode)?;
    let node = match crate::wire_id::structural_key(structural, bounds, storage) {
        Ok(node) => node,
        Err(crate::wire_id::WireIdError::Stopped(stop)) => {
            return Err(OccurrenceSourceRefusal::Stopped(stop));
        }
        Err(_) => return Err(OccurrenceSourceRefusal::UnknownNode),
    };
    let origin =
        crate::exact::origin(occurrence.role.as_wire(), occurrence.ordinal, bounds, storage)
            .map_err(OccurrenceSourceRefusal::Stopped)?;
    Ok(OccurrenceKey::new(node, origin))
}

/// Validate a complete body visit through the existing lending cursor before
/// resolving its occurrence. The cursor observes the caller's cancellation and
/// reserves its working storage from the caller's live owner.
#[doc(hidden)]
pub fn body_source(
    package: &CheckedPackageV2,
    coordinate: BodySourceCoordinate<'_>,
    selected: Option<&SourceRegion>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<OccurrenceSource, UseSourceRefusal> {
    use filament_contract_model::CheckedBodyLocationCursorError as CursorError;
    let mut ledger =
        NativeLedger::new(bounds, storage).map_err(crate::row_ledger::stopped("body_source"))?;
    let refused = |error: CursorError<filament_exact::Stop>| match error {
        CursorError::Read(error) => UseSourceRefusal::from(OccurrenceSourceRefusal::from(error)),
        CursorError::Budget(stop) => crate::row_ledger::stopped("body_source")(stop).into(),
        CursorError::Allocation { requested, source } => UseSourceRefusal::Allocation {
            additional: requested as u128,
            source,
        },
    };
    let mut cursor = package
        .body_locations_with_budget(coordinate.function, &mut ledger)
        .map_err(refused)?;
    let mut found = false;
    while let Some(view) = cursor.next_location().map_err(refused)? {
        let row = view.row;
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &row.location.origin;
        if function == coordinate.function
            && row.application == *coordinate.application
            && row.occurrence == *coordinate.occurrence
            && row.term_ordinal == coordinate.term_ordinal
            && view.path == coordinate.path
        {
            found = true;
        }
    }
    if !found {
        return Err(OccurrenceSourceRefusal::from(CheckedBodyLocationReadError::MissingRow).into());
    }
    Ok(occurrence_source(
        package,
        coordinate.application,
        coordinate.occurrence,
        selected,
        ledger.bounds(),
        ledger.owner(),
    )?)
}
