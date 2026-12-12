// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native points prepared before an invocation can stop.

use ix_trace_rs::implements;

use std::cell::{Cell, RefCell};

use filament_checked::CheckedGraph;
use filament_exact::{Charge, ChargePoint, Integer, NodeKey, Origin};
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::DiagnosticBudget;
use fsl_foundation::diagnostic::DiagnosticFrameError;
use fsl_package_read::BareWorld;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;

/// Original native location and occurrence products for one admitted context.
///
/// Construction is confined to the native diagnostic setup. This table cannot
/// authenticate caller-created points: its owner is the original checked source
/// or original package world, and rows borrow that owner's retained metadata.
/// The setup retains native node backings through the same request ledger before
/// adding rows. A native stop only moves an already prepared product.
pub struct PreparedDiagnosticPoints<'a> {
    owner: Owner<'a>,
    budget: &'a DiagnosticBudget,
    sources: Vec<&'a CheckedGraph>,
    rows: Vec<Row<'a>>,
    selected: Cell<Option<usize>>,
    lookup_admitted: Cell<bool>,
}

#[derive(Clone, Copy)]
pub(crate) enum Owner<'a> {
    Source(&'a CheckedGraph),
    Package(&'a BareWorld),
}

struct Row<'a> {
    scope: Scope<'a>,
    location: &'a ExpressionLocation,
    occurrence: Option<(&'a NodeKey, &'a Origin)>,
    ready: RefCell<Option<(ExpressionLocation, Option<OccurrenceKey>)>>,
}

#[derive(Clone, Copy)]
enum Scope<'a> {
    Source(&'a CheckedGraph),
    Package(&'a ReaderProtocolProjection, usize),
}

/// An opaque ephemeral selection from ONE actual prepared table. There is no
/// public/raw-index constructor, copy operation or arbitrary restore target.
/// The borrow keeps that original table (and its funding owner) alive.
pub(crate) struct PreparedDiagnosticSelection<'table, 'authority> {
    table: &'table PreparedDiagnosticPoints<'authority>,
    selected: Option<usize>,
}

impl PreparedDiagnosticSelection<'_, '_> {
    /// Restore the original selected row ONLY to the captured native table.
    /// Success moves only this ephemeral selection: no row refill, cause or
    /// point clone, location lookup, allocation, work charge or token poll.
    /// A foreign owner leaves the table cleared and retains its native fault.
    #[implements("FR-226-AC-13")]
    pub(crate) fn restore(self, owner: &DiagnosticBudget) -> Result<(), DiagnosticFrameError> {
        self.table.clear_invocation();
        self.table.check_budget(owner)?;
        self.table.selected.set(self.selected);
        Ok(())
    }
}

impl<'a> PreparedDiagnosticPoints<'a> {
    #[implements("FR-226-AC-13", "FR-400-AC-66")]
    pub(crate) fn prepare(
        owner: Owner<'a>,
        budget: &'a DiagnosticBudget,
    ) -> Result<Self, DiagnosticFrameError> {
        let mut prepared = Self::new(owner, budget)?;
        if let Owner::Source(graph) = owner {
            prepared.include_source(graph)?;
            let mut cursor = 0;
            loop {
                work(budget, 1)?;
                let Some(graph) = prepared.sources.get(cursor).copied() else {
                    break;
                };
                work(budget, 1)?;
                let mut imports = graph.scope().imported_graphs();
                loop {
                    work(budget, 1)?;
                    let Some(imported) = imports.next() else {
                        break;
                    };
                    prepared.include_source(imported)?;
                }
                cursor = cursor
                    .checked_add(1)
                    .ok_or(DiagnosticFrameError::SizeOverflow)?;
            }
        }
        Ok(prepared)
    }

    fn new(owner: Owner<'a>, budget: &'a DiagnosticBudget) -> Result<Self, DiagnosticFrameError> {
        // One retained reference to the actual authority. Empty rows allocate
        // nothing; each actual row and outgoing native product is admitted below.
        budget.retain(16).map_err(DiagnosticFrameError::Budget)?;
        Ok(Self {
            owner,
            budget,
            sources: Vec::new(),
            rows: Vec::new(),
            selected: Cell::new(None),
            lookup_admitted: Cell::new(false),
        })
    }

    fn include_source(&mut self, graph: &'a CheckedGraph) -> Result<(), DiagnosticFrameError> {
        for held in &self.sources {
            work(self.budget, 1)?;
            if held.shares_checked_owner_with(graph) {
                return Ok(());
            }
        }
        let count = self
            .sources
            .len()
            .checked_add(1)
            .ok_or(DiagnosticFrameError::SizeOverflow)?;
        let requested = count
            .checked_mul(std::mem::size_of::<&CheckedGraph>())
            .ok_or(DiagnosticFrameError::SizeOverflow)?;
        self.budget
            .retain(256 + 8)
            .map_err(DiagnosticFrameError::Budget)?;
        self.sources
            .try_reserve_exact(1)
            .map_err(|_| DiagnosticFrameError::Allocation { requested })?;
        self.sources.push(graph);
        Ok(())
    }

    pub(crate) fn source_graph(&self, index: usize) -> Option<&'a CheckedGraph> {
        self.sources.get(index).copied()
    }

    /// Admit an actual owner row. Its native node backing has already been
    /// registered with the request ledger; only this row's references and ready
    /// copies are additional ownership. Absence remains absence.
    pub(crate) fn push_source(
        &mut self,
        graph: &'a CheckedGraph,
        location: &'a ExpressionLocation,
        occurrence: Option<(&'a NodeKey, &'a Origin)>,
    ) -> Result<usize, DiagnosticFrameError> {
        for (index, row) in self.rows.iter().enumerate() {
            work(self.budget, 1)?;
            if matches!(row.scope, Scope::Source(original) if original.shares_checked_owner_with(graph))
            {
                fsl_semantics::model::footprint::admit_location_match_with_work(
                    row.location,
                    &mut |units| work(self.budget, units),
                )?;
                if row.location == location {
                    return Ok(index);
                }
            }
        }
        self.push(Scope::Source(graph), location, occurrence)
    }

    pub(crate) fn push_package(
        &mut self,
        projection: &'a ReaderProtocolProjection,
        node_index: usize,
        location: &'a ExpressionLocation,
        occurrence: Option<(&'a NodeKey, &'a Origin)>,
    ) -> Result<usize, DiagnosticFrameError> {
        self.push(Scope::Package(projection, node_index), location, occurrence)
    }

    fn push(
        &mut self,
        scope: Scope<'a>,
        location: &'a ExpressionLocation,
        occurrence: Option<(&'a NodeKey, &'a Origin)>,
    ) -> Result<usize, DiagnosticFrameError> {
        let budget = self.budget;
        work(budget, 1)?;
        let rows = &mut self.rows;
        let count = rows
            .len()
            .checked_add(1)
            .ok_or(DiagnosticFrameError::SizeOverflow)?;
        let requested = count
            .checked_mul(std::mem::size_of::<Row<'_>>())
            .ok_or(DiagnosticFrameError::SizeOverflow)?;
        let references = if occurrence.is_some() { 32 } else { 16 };
        budget
            .retain(256 + references)
            .map_err(DiagnosticFrameError::Budget)?;
        rows.try_reserve_exact(1)
            .map_err(|_| DiagnosticFrameError::Allocation { requested })?;
        let index = rows.len();
        rows.push(Row {
            scope,
            location,
            occurrence,
            ready: RefCell::new(None),
        });
        self.lookup_admitted.set(false);
        Ok(index)
    }

    /// Whether the source port borrows the exact source authority used at setup.
    pub fn authenticates_source(&self, graph: &CheckedGraph) -> bool {
        matches!(self.owner, Owner::Source(original) if original.shares_checked_owner_with(graph))
    }

    /// Whether a clause host belongs to the original source or an actual
    /// admitted transitive import. The root protocol port still requires the
    /// exact root check above. This consults the admitted owner relationship,
    /// never point-row membership or equal graph contents.
    pub fn authenticates_source_clause(
        &self,
        graph: &CheckedGraph,
        budget: &DiagnosticBudget,
    ) -> Result<bool, DiagnosticFrameError> {
        self.check_budget(budget)?;
        for original in &self.sources {
            work(budget, 1)?;
            if original.shares_checked_owner_with(graph) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether the package port borrows the exact original prepared world.
    pub fn authenticates_package(&self, world: &BareWorld) -> bool {
        matches!(self.owner, Owner::Package(original) if std::ptr::eq(original, world))
    }

    /// Visit every original row in index order, including rows with no occurrence.
    /// Charge each visit to the table's owner and return callback errors separately.
    #[implements("FR-226-AC-13")]
    pub(crate) fn try_for_each_occurrence<E>(
        &self,
        budget: &DiagnosticBudget,
        visit: &mut impl FnMut(usize, Option<(&'a NodeKey, &'a Origin)>) -> Result<(), E>,
    ) -> Result<Result<(), E>, DiagnosticFrameError> {
        self.check_budget(budget)?;
        for (index, row) in self.rows.iter().enumerate() {
            work(budget, 1)?;
            if let Err(error) = visit(index, row.occurrence) {
                return Ok(Err(error));
            }
        }
        Ok(Ok(()))
    }

    /// Check every native source arena location before entering that body.
    /// Called/imported bodies are covered by the same trusted setup using their
    /// original admitted graph. This check does not claim an absent occurrence
    /// exists; a location row can genuinely have no native occurrence.
    pub fn covers_source_body(
        &self,
        graph: &CheckedGraph,
        body: &filament_checked::CheckedBody,
        budget: &DiagnosticBudget,
    ) -> Result<(), DiagnosticFrameError> {
        self.clear_invocation();
        self.check_budget(budget)?;
        if !self.authenticates_source_clause(graph, budget)? {
            return Err(fault(
                "source-body-belongs-to-the-original-root-or-admitted-import",
            ));
        }
        if !graph.authenticates_checked_body_with_work(body, &mut |units| work(budget, units))? {
            return Err(fault("source-body-was-checked-by-the-original-graph"));
        }
        body.try_for_each_location_with_work(&mut |units| work(budget, units), &mut |location| {
            self.require_row(Scope::Source(graph), location, budget)
        })
    }

    /// Check the actual checked clause root's original arena, without making
    /// a replacement body or a copy of its native nodes.
    pub fn covers_source_node(
        &self,
        graph: &CheckedGraph,
        node: filament_checked::CheckedNode<'_>,
        budget: &DiagnosticBudget,
    ) -> Result<(), DiagnosticFrameError> {
        self.covers_source_body(graph, node.body(), budget)
    }

    /// Check every original reader arena index before entering its projection.
    /// Equal locations never erase distinct node-index or projection ownership.
    pub fn covers_package(
        &self,
        projection: &ReaderProtocolProjection,
        budget: &DiagnosticBudget,
    ) -> Result<(), DiagnosticFrameError> {
        self.clear_invocation();
        self.check_budget(budget)?;
        let mut index = 0;
        loop {
            work(budget, 1)?;
            if projection.kind(index).is_none() {
                return Ok(());
            }
            if let Some(location) = projection.location(index) {
                self.require_row(Scope::Package(projection, index), location, budget)?;
            }
            index = index
                .checked_add(1)
                .ok_or(DiagnosticFrameError::SizeOverflow)?;
        }
    }

    fn check_budget(&self, budget: &DiagnosticBudget) -> Result<(), DiagnosticFrameError> {
        if self.budget.shares_owner_with(budget) {
            Ok(())
        } else {
            Err(fault("prepared-points-share-the-invocation-owner"))
        }
    }

    fn require_row(
        &self,
        scope: Scope<'_>,
        location: &ExpressionLocation,
        budget: &DiagnosticBudget,
    ) -> Result<(), DiagnosticFrameError> {
        for row in &self.rows {
            work(budget, 1)?;
            let same_scope = match (row.scope, scope) {
                (Scope::Source(original), Scope::Source(graph)) => {
                    original.shares_checked_owner_with(graph)
                }
                (Scope::Package(original, old_index), Scope::Package(projection, index)) => {
                    old_index == index && std::ptr::eq(original, projection)
                }
                (Scope::Source(_), Scope::Package(_, _))
                | (Scope::Package(_, _), Scope::Source(_)) => false,
            };
            if same_scope {
                fsl_semantics::model::footprint::admit_location_match_with_work(
                    row.location,
                    &mut |units| work(budget, units),
                )?;
                if row.location == location {
                    return Ok(());
                }
            }
        }
        Err(fault("every-native-body-location-has-a-prepared-point-row"))
    }

    /// Refill moved native points and admit one complete native lookup before VM
    /// entry. A dominated clause can consume a row; the next invocation refills
    /// it here. No previous selection survives, including on admission failure.
    pub fn before_invocation(&self, budget: &DiagnosticBudget) -> Result<(), DiagnosticFrameError> {
        self.clear_invocation();
        self.check_budget(budget)?;
        for row in &self.rows {
            work(budget, 1)?;
            let missing = row.ready.borrow().is_none();
            if missing {
                *row.ready.borrow_mut() = Some(copy_point(row, budget)?);
            }
            // Admit the original native equality algorithm for the worst case
            // of matching this row. This original owner helper never builds a
            // path or invokes ExpressionLocation::Ord.
            fsl_semantics::model::footprint::admit_location_match_with_work(
                row.location,
                &mut |units| work(budget, units),
            )?;
        }
        self.lookup_admitted.set(true);
        Ok(())
    }

    /// Start an entry attempt before its authority/frame preparation can fail.
    /// This resets only ephemeral selection and lookup state, without dropping
    /// prepared rows, changing accounting or polling either cancellation token.
    pub(crate) fn clear_invocation(&self) {
        self.selected.set(None);
        self.lookup_admitted.set(false);
    }

    /// Move the genuine native point selected by this invocation. This performs
    /// no cloning, allocation, budget charge or cancellation poll after a stop.
    /// A port must call `before_invocation` before driving the native machine.
    pub fn take_source(
        &self,
        graph: &CheckedGraph,
        location: &ExpressionLocation,
    ) -> Option<(ExpressionLocation, Option<OccurrenceKey>)> {
        self.take_matching(
            location,
            |scope| matches!(scope, Scope::Source(original) if original.shares_checked_owner_with(graph)),
        )
    }

    /// Move the point of the actual admitted reader projection. Equal native
    /// locations in two different projections never select one another's row.
    pub fn take_package(
        &self,
        projection: &ReaderProtocolProjection,
        node_index: usize,
        location: &ExpressionLocation,
    ) -> Option<(ExpressionLocation, Option<OccurrenceKey>)> {
        self.take_matching(location, |scope| {
            matches!(scope, Scope::Package(original, index)
                if index == node_index && std::ptr::eq(original, projection))
        })
    }

    fn take_matching(
        &self,
        location: &ExpressionLocation,
        matches_scope: impl Fn(Scope<'_>) -> bool,
    ) -> Option<(ExpressionLocation, Option<OccurrenceKey>)> {
        self.selected.set(None);
        if !self.lookup_admitted.replace(false) {
            return None;
        }
        for (index, row) in self.rows.iter().enumerate() {
            if matches_scope(row.scope) && row.location == location {
                let ready = row.ready.borrow_mut().take()?;
                self.selected.set(Some(index));
                return Some(ready);
            }
        }
        None
    }

    /// Move this invocation's selected row into a token bound to THIS table.
    /// A conjunction can retain it beside the first original stop while later
    /// native clauses run, then restore it only if that same stop wins.
    /// Capturing never refills rows or copies any native diagnostic data.
    #[implements("FR-226-AC-13")]
    pub(crate) fn take_selection(&self) -> PreparedDiagnosticSelection<'_, 'a> {
        self.lookup_admitted.set(false);
        PreparedDiagnosticSelection {
            table: self,
            selected: self.selected.take(),
        }
    }

    /// The actual row whose native product was moved at the final stop. The
    /// outer setup uses the same index for its pre-admitted wire point column.
    pub(crate) fn selected_index(&self) -> Option<usize> {
        self.selected.get()
    }
}

fn copy_point(
    row: &Row<'_>,
    budget: &DiagnosticBudget,
) -> Result<(ExpressionLocation, Option<OccurrenceKey>), DiagnosticFrameError> {
    let owner_text = match &row.location.origin {
        ExpressionOwner::Body { function, .. } | ExpressionOwner::Measure { function, .. } => {
            Some(function.as_str())
        }
        ExpressionOwner::TypeDeclaration { name } => Some(name.as_str()),
        ExpressionOwner::StateClause { clause, .. } => Some(clause.as_str()),
        ExpressionOwner::ModelOperationClause { operation, .. } => Some(operation.as_str()),
        ExpressionOwner::Expression | ExpressionOwner::ProtocolAttempt { .. } => None,
    };
    if let Some(text) = owner_text {
        text_copy(budget, text)?;
    }
    if row.location.depth() != 0 {
        budget.retain(8).map_err(DiagnosticFrameError::Budget)?;
    }
    let occurrence = match row.occurrence {
        Some((node, origin)) => {
            text_copy(budget, origin.role().as_str())?;
            budget.retain(8).map_err(DiagnosticFrameError::Budget)?;
            Some(OccurrenceKey::new(node.clone(), origin.clone()))
        }
        None => None,
    };
    // These original native clones retain their native allocation contract.
    // Admission precedes the copy; it does not claim fallible allocator recovery.
    Ok((row.location.clone(), occurrence))
}

fn text_copy(budget: &DiagnosticBudget, text: &str) -> Result<(), DiagnosticFrameError> {
    for _ in text.bytes() {
        work(budget, 1)?;
    }
    let bytes = u64::try_from(text.len()).map_err(|_| DiagnosticFrameError::SizeOverflow)?;
    budget.retain(bytes).map_err(DiagnosticFrameError::Budget)
}

fn work(budget: &DiagnosticBudget, units: u64) -> Result<(), DiagnosticFrameError> {
    budget
        .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::from(units)))
        .map_err(DiagnosticFrameError::Budget)
}

fn fault(invariant: &'static str) -> DiagnosticFrameError {
    DiagnosticFrameError::Fault(filament_semantic_value::catalog::InternalFault::new(
        "diagnostic-points",
        invariant,
    ))
}

#[cfg(test)]
mod imports_tests;
