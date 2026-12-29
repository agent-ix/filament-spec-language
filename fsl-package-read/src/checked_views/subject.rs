// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]

//! FR-515 "The temporal subject": the view of one temporal clause of an
//! admitted checked package.

use filament_contract_model::{
    CheckedBindingNameKind, CheckedLiteralValue, CheckedNodeId, CheckedNodeKind,
    CheckedOccurrenceRole, CheckedOperationInterval, CheckedOperationMember, CheckedPackageV2,
    CheckedSelection, CheckedSelectionRole, CheckedSemanticNodeV2, CheckedSourceMapEntry,
    CheckedTerm, LawRole, ModelForm, TemporalBinding, TemporalClauseName, TemporalForm, ValueForm,
};
use filament_semantic_value::provenance::OccurrenceKey;
use ix_trace_rs::implements;

use super::graph::Graph;
use super::ViewRefusal;
use crate::native_row::{self, NativeLedger, NativeRowError};
use crate::read::{unless_stopped, wire_graph};
use crate::source_read::resolve_clause_root_base as resolve_clause_root;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, Stop, StorageBudget};

/// The separate per-view expansion ceiling required by FR-515-AC-31. This is
/// a structural view bound; caller-owned execution stops are still polled
/// during traversal.
pub const FORMULA_VISITS: u64 = 1_000_000;

/// The temporal operation a checked formula node applies (FR-337). A package
/// spells it as an operation identity; [`FormulaOperation::of`] is the one
/// conversion of that spelling, so no other code compares it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FormulaOperation {
    /// `filament.op.temporal.true`.
    True,
    /// `filament.op.temporal.false`.
    False,
    /// `filament.op.temporal.holds`: an atom.
    Holds,
    /// `filament.op.temporal.aggregate`: a window aggregate atom.
    Aggregate,
    /// `filament.op.temporal.not`.
    Not,
    /// `filament.op.temporal.and`.
    And,
    /// `filament.op.temporal.or`.
    Or,
    /// `filament.op.temporal.implies`.
    Implies,
    /// `filament.op.temporal.eventually`.
    Eventually,
    /// `filament.op.temporal.always`.
    Always,
    /// `filament.op.temporal.once`.
    Once,
    /// `filament.op.temporal.historically`.
    Historically,
    /// `filament.op.temporal.until`.
    Until,
    /// `filament.op.temporal.release`.
    Release,
    /// `filament.op.temporal.since`.
    Since,
    /// `filament.op.temporal.triggered`.
    Triggered,
}

impl FormulaOperation {
    /// The operation an identity names, `None` for an identity that is no
    /// temporal operation.
    #[ix_trace_rs::string_edge]
    pub fn of(identity: &str) -> Option<Self> {
        match identity {
            "filament.op.temporal.true" => Some(Self::True),
            "filament.op.temporal.false" => Some(Self::False),
            "filament.op.temporal.holds" => Some(Self::Holds),
            "filament.op.temporal.aggregate" => Some(Self::Aggregate),
            "filament.op.temporal.not" => Some(Self::Not),
            "filament.op.temporal.and" => Some(Self::And),
            "filament.op.temporal.or" => Some(Self::Or),
            "filament.op.temporal.implies" => Some(Self::Implies),
            "filament.op.temporal.eventually" => Some(Self::Eventually),
            "filament.op.temporal.always" => Some(Self::Always),
            "filament.op.temporal.once" => Some(Self::Once),
            "filament.op.temporal.historically" => Some(Self::Historically),
            "filament.op.temporal.until" => Some(Self::Until),
            "filament.op.temporal.release" => Some(Self::Release),
            "filament.op.temporal.since" => Some(Self::Since),
            "filament.op.temporal.triggered" => Some(Self::Triggered),
            _ => None,
        }
    }

    /// Whether this operation is an atom of a formula.
    pub fn is_atom(self) -> bool {
        matches!(self, Self::Holds | Self::Aggregate)
    }

    /// The direction of a bounded temporal operator; `None` for `holds`, the
    /// connectives and the constants.
    pub fn direction(self) -> Option<OperatorDirection> {
        match self {
            Self::Eventually | Self::Always | Self::Until | Self::Release => {
                Some(OperatorDirection::Future)
            }
            Self::Once | Self::Historically | Self::Since | Self::Triggered => {
                Some(OperatorDirection::Past)
            }
            Self::True
            | Self::False
            | Self::Holds
            | Self::Aggregate
            | Self::Not
            | Self::And
            | Self::Or
            | Self::Implies => None,
        }
    }
}

/// One declaration of a clause node: FR-337's identity triple.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseOccurrence {
    /// The clause node.
    pub node: CheckedNodeId,
    /// The occurrence role, `claim` for every declaration.
    pub role: CheckedOccurrenceRole,
    /// The occurrence ordinal.
    pub ordinal: u64,
}

/// The arena handle of one occurrence of a [`TemporalSubjectView`]'s
/// declaration (FR-515-AC-29). It is opaque and only the view's
/// [`TemporalSubjectView::arena_of`] makes one: it names the declaration node
/// and the slot of the occurrence in the view's occurrence order, and is
/// derived from no formula bytes, digest or hash.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArenaHandle {
    declaration: CheckedNodeId,
    slot: usize,
}

/// How a clause is activated, read from its activation argument.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ActivationArgument {
    /// `on origin`.
    Origin,
    /// `on each (q: T) [when (g)]`.
    Each {
        /// The `value`/`parameter` node of the trigger binder.
        trigger: CheckedNodeId,
        /// The guard's Boolean node, when one is written.
        guard: Option<CheckedNodeId>,
    },
}

/// One temporal operator application of a clause's formula.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperatorUse<'p> {
    /// The `filament.op.temporal.*` operation identity.
    pub operation: &'p str,
    /// The interval member, `None` for an unbounded or interval-free operator.
    pub interval: Option<CheckedOperationInterval>,
}

/// Whether a bounded temporal operator looks forward or back (FSpec FR-092).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OperatorDirection {
    /// `eventually`, `always`, `until` or `release`.
    Future,
    /// `once`, `historically`, `since` or `triggered`.
    Past,
}

/// One formula node of a clause with the positions of its operands.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FormulaNodeUse<'p> {
    /// The checked node this entry is a use of. Equal terms share one node
    /// (FR-337), so two entries with one `node` are two uses of one formula
    /// node, which FR-532 counts as one atom or one operator.
    pub node: &'p CheckedNodeId,
    /// The `filament.op.temporal.*` operation identity.
    pub operation: &'p str,
    /// The interval member, `None` for an unbounded or interval-free node.
    pub interval: Option<CheckedOperationInterval>,
    /// The checked aggregate argument of an aggregate atom, including its
    /// bindings. `None` for every other formula operation.
    pub aggregate: Option<&'p CheckedTerm>,
    /// The positions, in [`TemporalSubjectView::formula_graph`], of the
    /// node's operand entries.
    pub operands: Vec<usize>,
}

impl FormulaNodeUse<'_> {
    /// The temporal operation of the node, `None` for an identity that is no
    /// temporal operation.
    pub fn kind(&self) -> Option<FormulaOperation> {
        FormulaOperation::of(self.operation)
    }

    /// The direction of the node when it is a bounded temporal operator;
    /// `None` for `holds`, the connectives and the constants.
    pub fn direction(&self) -> Option<OperatorDirection> {
        self.kind().and_then(FormulaOperation::direction)
    }
}

/// The temporal clause `declaration` of one admitted checked package.
///
/// The view borrows the package, is built only by [`temporal_subject`] and
/// evaluates nothing. It carries no digest, document bytes or identity label.
/// Its borrow-location check is [`Self::belongs_to`]; [`Self::admission_binding`]
/// forwards the owner's capability for consumers that retain admission authority.
///
/// A view cannot be built outside this module:
///
/// ```compile_fail,E0451
/// use fsl_package_read::checked_views::TemporalSubjectView;
/// fn construct(package: &filament_contract_model::CheckedPackageV2) -> TemporalSubjectView<'_> {
///     TemporalSubjectView { package }
/// }
/// ```
///
/// It has none of `digest`, `bytes`, `identity` or `package_digest`, and no
/// method that takes a closure. Each call below fails for the missing method
/// alone; the control call shows the same shape compiles with a real accessor.
///
/// ```
/// fn call(view: &fsl_package_read::checked_views::TemporalSubjectView<'_>) {
///     let _ = (view.declaration(), view.occurrences(), view.formula());
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn call(view: &fsl_package_read::checked_views::TemporalSubjectView<'_>) {
///     let _ = view.digest();
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn call(view: &fsl_package_read::checked_views::TemporalSubjectView<'_>) {
///     let _ = view.bytes();
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn call(view: &fsl_package_read::checked_views::TemporalSubjectView<'_>) {
///     let _ = view.identity();
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn call(view: &fsl_package_read::checked_views::TemporalSubjectView<'_>) {
///     let _ = view.package_digest();
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn call(view: &fsl_package_read::checked_views::TemporalSubjectView<'_>) {
///     let _ = view.evaluate(|_| true);
/// }
/// ```
#[derive(Clone, Debug)]
pub struct TemporalSubjectView<'p> {
    package: &'p CheckedPackageV2,
    declaration: &'p CheckedNodeId,
    occurrences: Vec<ClauseOccurrence>,
    over: &'p CheckedNodeId,
    requirements: Vec<&'p CheckedNodeId>,
    source_span: &'p CheckedSourceMapEntry,
    profile: &'p CheckedSelection,
    activation: ActivationArgument,
    captures: Vec<CheckedNodeId>,
    capture_names: Vec<String>,
    capture_parameters: Vec<Option<&'p CheckedNodeId>>,
    formula: Vec<OperatorUse<'p>>,
    formula_graph: Vec<FormulaNodeUse<'p>>,
    predicate_leaves: Vec<CheckedNodeId>,
    predicate_leaf_refs: Vec<&'p CheckedNodeId>,
}

impl<'p> TemporalSubjectView<'p> {
    /// The package this view was read from.
    pub(super) fn package(&self) -> &'p CheckedPackageV2 {
        self.package
    }

    /// The view with `profile` as its profile row, so a test can present a
    /// selection the reader would not admit.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn with_profile(mut self, profile: &'p CheckedSelection) -> Self {
        self.profile = profile;
        self
    }

    /// The clause node.
    pub fn declaration(&self) -> &'p CheckedNodeId {
        self.declaration
    }

    /// One entry per declaration of the clause node, in occurrence order.
    pub fn occurrences(&self) -> &[ClauseOccurrence] {
        &self.occurrences
    }

    /// The declared temporal-clause name for a uniquely named occurrence.
    /// A view with several occurrences has no single name; a missing
    /// `temporal_clause_names` row remains absent rather than being inferred.
    pub fn name(&self) -> Option<&str> {
        let [occurrence] = self.occurrences.as_slice() else {
            return None;
        };
        self.name_of(occurrence)
    }

    /// The declared temporal-clause name for this exact occurrence. The
    /// declaration, claim role and producer-assigned ordinal all participate
    /// in the lookup; an occurrence from another node or an absent ordinal
    /// has no name.
    pub fn name_of(&self, occurrence: &ClauseOccurrence) -> Option<&str> {
        self.name_row_of(occurrence).map(|row| row.name.as_ref())
    }

    /// The `temporal_clause_names` row of a uniquely named occurrence: its
    /// name and whole-declaration region (FSpec FR-322 "Clause declaration
    /// regions").
    pub fn name_row(&self) -> Option<&'p TemporalClauseName> {
        let [occurrence] = self.occurrences.as_slice() else {
            return None;
        };
        self.name_row_of(occurrence)
    }

    /// The `temporal_clause_names` row of this exact occurrence, looked up
    /// as [`Self::name_of`] looks up its name.
    pub fn name_row_of(&self, occurrence: &ClauseOccurrence) -> Option<&'p TemporalClauseName> {
        if occurrence.node != *self.declaration
            || occurrence.role != CheckedOccurrenceRole::Claim
            || !self.occurrences.contains(occurrence)
        {
            return None;
        }
        self.package.temporal_clause_names()?.iter().find(|row| {
            row.declaration == *self.declaration && row.occurrence == occurrence.ordinal
        })
    }

    /// The arena handle of `occurrence`, the one handle the view's
    /// declaration-to-arena relation holds for it (FR-515-AC-29). The key is
    /// a lookup key, accepted only when it equals an occurrence the view
    /// declares.
    ///
    /// # Errors
    ///
    /// [`ViewRefusal::OccurrenceNotDeclared`] for a key the declaration does
    /// not hold.
    pub fn arena_of(&self, occurrence: &ClauseOccurrence) -> Result<ArenaHandle, ViewRefusal> {
        let slot = self
            .occurrences
            .iter()
            .position(|declared| declared == occurrence)
            .ok_or(ViewRefusal::OccurrenceNotDeclared)?;
        Ok(ArenaHandle {
            declaration: self.declaration.clone(),
            slot,
        })
    }

    /// The occurrence `handle` is the arena handle of (FR-515-AC-29).
    ///
    /// # Errors
    ///
    /// [`ViewRefusal::ArenaHandleNotDeclared`] for a handle no row of this
    /// view declares.
    pub fn occurrence_of(&self, handle: ArenaHandle) -> Result<ClauseOccurrence, ViewRefusal> {
        if handle.declaration != *self.declaration {
            return Err(ViewRefusal::ArenaHandleNotDeclared);
        }
        self.occurrences
            .get(handle.slot)
            .cloned()
            .ok_or(ViewRefusal::ArenaHandleNotDeclared)
    }

    /// The `value`/`parameter` node the clause is `over`.
    pub fn over(&self) -> &'p CheckedNodeId {
        self.over
    }

    /// The protocol clauses whose `requirements` name this clause, in
    /// FR-449's row order.
    pub fn requirements(&self) -> &[&'p CheckedNodeId] {
        &self.requirements
    }

    /// The package source map entry of the clause node.
    pub fn source_span(&self) -> &'p CheckedSourceMapEntry {
        self.source_span
    }

    /// The lock's `profile_selections` row the clause's `temporal_profile` law selects.
    pub fn profile(&self) -> &'p CheckedSelection {
        self.profile
    }

    /// The `temporal_bindings` row of the node's only occurrence. `None`
    /// when the lock selects no clock configuration for it and `None` for a
    /// node with several occurrences, whose rows [`Self::clock_of`] returns.
    pub fn clock(&self) -> Option<&'p TemporalBinding> {
        match self.occurrences.as_slice() {
            [only] => self.clock_of(only),
            _ => None,
        }
    }

    /// The `temporal_bindings` row keyed by `occurrence`'s `{ declaration,
    /// role, ordinal }`, `None` when the lock selects no clock configuration
    /// for it. The row is never paired by the position of the occurrence or
    /// of the row: producer-assigned ordinals need not run consecutively
    /// from zero, and the node's occurrence order need not match the lock's.
    pub fn clock_of(&self, occurrence: &ClauseOccurrence) -> Option<&'p TemporalBinding> {
        if occurrence.role != CheckedOccurrenceRole::Claim {
            return None;
        }
        self.package
            .temporal_bindings()?
            .iter()
            .find(|row| row.declaration == occurrence.node && row.occurrence == occurrence.ordinal)
    }

    /// The clause's activation.
    pub fn activation(&self) -> &ActivationArgument {
        &self.activation
    }

    /// The initializer node of each capture, in source order.
    pub fn captures(&self) -> &[CheckedNodeId] {
        &self.captures
    }

    /// The `filament.op.temporal.*` applications of the formula in pre-order.
    pub fn formula(&self) -> &[OperatorUse<'p>] {
        &self.formula
    }

    /// The declared name of each capture, in source order.
    pub fn capture_names(&self) -> &[String] {
        &self.capture_names
    }

    pub(crate) fn capture_parameters(&self) -> &[Option<&'p CheckedNodeId>] {
        &self.capture_parameters
    }

    /// Every formula node the clause reads in pre-order, with the positions
    /// in this list of its operand entries: the temporal applications, the
    /// `holds` applications, the connectives and the constants. A `holds`
    /// atom and a constant have no operands. A node shared by several parents
    /// is listed once per use, like [`Self::formula`], which lists the same
    /// nodes without their operand edges.
    pub fn formula_graph(&self) -> &[FormulaNodeUse<'p>] {
        &self.formula_graph
    }

    /// The Boolean operand node of every `holds` atom in formula pre-order.
    /// The guard is a node of the activation argument; equal terms share one
    /// node, so a guard equal to a `holds` operand is among these entries.
    pub fn predicate_leaves(&self) -> &[CheckedNodeId] {
        &self.predicate_leaves
    }

    /// Borrow each checked `holds` operand identity in formula pre-order.
    /// Repeated references to one package node retain the same identity
    /// pointer, allowing linear identity classification without path copies.
    pub fn predicate_leaf_refs(&self) -> &[&'p CheckedNodeId] {
        &self.predicate_leaf_refs
    }

    /// The structural key of the clause node (FR-502 `clause`).
    ///
    /// # Errors
    ///
    /// The caller's stop while the key is built under `bounds` and `storage`.
    pub fn declaration_key(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_exact::NodeKey>, Stop> {
        let Ok(wire) = unless_stopped(wire_graph(self.package, bounds, storage), || ())? else {
            return Ok(None);
        };
        Ok(unless_stopped(wire.key(self.declaration, bounds, storage), || ())?.ok())
    }

    /// Each read capture's declared parameter type, in source order. An unread
    /// capture absent from the reachable graph keeps its initializer's type.
    /// The actual checked package
    /// is the projection authority; caller-created maps cannot supply types.
    /// Every capture uses the caller's bounds and storage owner.
    ///
    /// # Errors
    ///
    /// The original projection refusal or caller stop.
    /// A map containing owner results from another package is not an input:
    ///
    /// ```compile_fail,E0308
    /// fn foreign_results(
    ///     view: &fsl_package_read::checked_views::TemporalSubjectView<'_>,
    ///     foreign: &std::collections::BTreeMap<
    ///         filament_contract_model::CheckedNodeId,
    ///         Result<filament_contract_model::ExactTypeProjection,
    ///             filament_contract_model::ExactTypeProjectionError>>,
    ///     bounds: &filament_exact::Bounds,
    ///     storage: &filament_exact::StorageBudget,
    /// ) {
    ///     let _ = view.capture_value_types(foreign, bounds, storage);
    /// }
    /// ```
    #[implements("FR-337-AC-12", "FR-338-AC-27")]
    pub fn capture_value_types(
        &self,
        identities: &filament_contract_model::SelectedExactIdentities,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        Vec<filament_exact::ValueType>,
        filament_contract_model::ExactTypeProjectionBoundedError,
    > {
        self.captures
            .iter()
            .enumerate()
            .map(|(index, initializer)| {
                let projected = self.package.project_exact_type_bounded(
                    self.capture_parameters[index].unwrap_or(initializer),
                    identities,
                    bounds,
                    storage,
                )?;
                projected
                    .value_type()
                    .checked_copy(bounds, storage)
                    .map_err(filament_contract_model::ExactTypeProjectionBoundedError::Stopped)
            })
            .collect()
    }

    /// Whether `package` is the package this view was read from.
    pub fn belongs_to(&self, package: &CheckedPackageV2) -> bool {
        std::ptr::eq(self.package, package)
    }

    /// The opaque owner capability of the package from which this view was read.
    /// Cloning the capability preserves admission identity, without copying the package.
    pub fn admission_binding(&self) -> filament_contract_model::AdmissionBinding {
        self.package.admission_binding()
    }
}

/// Read the temporal clause `clause` of `package`.
///
/// Refuses [`ViewRefusal::UnresolvedClause`] for a node the package does not
/// hold, one that is no clause root, or one whose body lacks a fact FR-337
/// states, and [`ViewRefusal::FormulaTooLarge`] when its per-use expansion
/// exceeds the view's `FORMULA_VISITS` ceiling; no refusal leaves a partial
/// view. Formula traversal polls the caller's `bounds`, and the read's keys
/// and literals are built under the caller's `bounds` and `storage`; their
/// stop is the outer error.
///
/// The view's lifetime is the package's borrow: the package cannot be moved
/// or dropped while the view is in use.
///
/// ```
/// use fsl_package_read::checked_views::temporal_subject;
/// fn read(
///     package: filament_contract_model::CheckedPackageV2,
///     id: filament_contract_model::CheckedNodeId,
///     bounds: &filament_exact::Bounds,
///     storage: &filament_exact::StorageBudget,
/// ) {
///     let view = temporal_subject(&package, &id, bounds, storage).unwrap().unwrap();
///     let _ = view.declaration();
///     drop(package);
/// }
/// ```
///
/// ```compile_fail,E0505
/// use fsl_package_read::checked_views::temporal_subject;
/// fn read(
///     package: filament_contract_model::CheckedPackageV2,
///     id: filament_contract_model::CheckedNodeId,
///     bounds: &filament_exact::Bounds,
///     storage: &filament_exact::StorageBudget,
/// ) {
///     let view = temporal_subject(&package, &id, bounds, storage).unwrap().unwrap();
///     drop(package);
///     let _ = view.declaration();
/// }
/// ```
///
/// # Errors
///
/// The caller's stop outermost; the view's refusal inside.
pub fn temporal_subject<'p>(
    package: &'p CheckedPackageV2,
    clause: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<TemporalSubjectView<'p>, ViewRefusal>, Stop> {
    subject_in(
        &Graph::new(package),
        clause,
        Some(FORMULA_VISITS),
        bounds,
        storage,
    )
}

/// The same bounded formula walk for a hyper clause's body wrapper.
#[implements("FR-940-AC-16", "FR-940-AC-17")]
pub(super) fn formula_graph_of<'p>(
    package: &'p CheckedPackageV2,
    root: &CheckedNodeId,
) -> Result<Vec<FormulaNodeUse<'p>>, ViewRefusal> {
    formula_graph_with_predicates(package, root).map(|(formula, _)| formula)
}

/// The shared bounded syntax walk, retaining the expression node of each
/// `holds` use in the same pre-order as its formula arena.
#[implements("FR-940-AC-16", "FR-940-AC-17", "FR-940-AC-39", "FR-940-AC-58")]
pub(crate) fn formula_graph_with_predicates<'p>(
    package: &'p CheckedPackageV2,
    root: &CheckedNodeId,
) -> Result<(Vec<FormulaNodeUse<'p>>, Vec<CheckedNodeId>), ViewRefusal> {
    let graph = Graph::new(package);
    let at = graph.position(root).ok_or(ViewRefusal::UnresolvedClause)?;
    formula_reads(&graph, at, FORMULA_VISITS)
}

/// [`temporal_subject`] with an explicit visit limit for testing the
/// [`ViewRefusal::FormulaTooLarge`] path.
#[cfg(feature = "test-support")]
pub fn temporal_subject_within<'p>(
    package: &'p CheckedPackageV2,
    clause: &CheckedNodeId,
    visits: u64,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<TemporalSubjectView<'p>, ViewRefusal>, Stop> {
    subject_in(&Graph::new(package), clause, Some(visits), bounds, storage)
}

/// The view of `clause` over a graph index the caller built once; the
/// caller's stop is the outer error.
pub(super) fn subject_in<'p>(
    graph: &Graph<'p>,
    clause: &CheckedNodeId,
    visits: Option<u64>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Result<TemporalSubjectView<'p>, ViewRefusal>, Stop> {
    SubjectFailure::split(subject_read(graph, clause, visits, bounds, storage))
}

#[implements("FR-337-AC-12", "FR-338-AC-27")]
fn subject_read<'p>(
    graph: &Graph<'p>,
    clause: &CheckedNodeId,
    visits: Option<u64>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<TemporalSubjectView<'p>, SubjectFailure> {
    let package = graph.package();
    let at = graph
        .position(clause)
        .ok_or(ViewRefusal::UnresolvedClause)?;
    let (node, kind) = graph
        .node(at)
        .zip(graph.kind(at))
        .ok_or(ViewRefusal::UnresolvedClause)?;
    if kind != CheckedNodeKind::Temporal(TemporalForm::TemporalClause) {
        return Err(ViewRefusal::UnresolvedClause.into());
    }
    let declaration = &node.node_id;
    let occurrences = occurrences(package, node, bounds, storage)?;
    let operation = match graph.term(at) {
        Some(CheckedTerm::Application { operation, .. }) => operation
            .read()
            .map_err(|_| ViewRefusal::UnresolvedClause)?,
        _ => return Err(ViewRefusal::UnresolvedClause.into()),
    };
    let [over, _clock, activation, captures, _fairness, formula] =
        graph.arguments(at).ok_or(ViewRefusal::UnresolvedClause)?
    else {
        return Err(ViewRefusal::UnresolvedClause.into());
    };
    let over = parameter_reference(graph, over)?;
    let formula_at = reference_position(graph, formula)?;
    let profile = operation
        .laws
        .iter()
        .find(|law| law.role == LawRole::TemporalProfile)
        .and_then(|law| {
            package.lock().profile_selections.iter().find(|selection| {
                selection.role == CheckedSelectionRole::TemporalProfile
                    && selection.definition == law.definition
            })
        })
        .ok_or(ViewRefusal::UnresolvedClause)?;
    let source_span = package
        .source_map()
        .iter()
        .find(|entry| entry.node_id == *declaration && entry.role == CheckedOccurrenceRole::Claim)
        .ok_or(ViewRefusal::UnresolvedClause)?;
    let (formula_graph, predicate_leaves, predicate_leaf_refs) = formula_reads_with(
        graph,
        formula_at,
        visits,
        &mut ExactFormula { bounds, storage },
    )?;
    let formula = formula_graph
        .iter()
        .map(|node| OperatorUse {
            operation: node.operation,
            interval: node.interval.clone(),
        })
        .collect();
    let activation = read_activation(activation, bounds, storage)?;
    let capture_names = read_capture_names(captures)?;
    let capture_parameters = select_capture_parameters(
        graph,
        &formula_graph,
        &capture_names,
        &activation,
        (bounds, storage),
        None,
    )
    .map_err(|error| match error {
        ClauseBodyRefusal::View(error) => SubjectFailure::View(error),
        ClauseBodyRefusal::Native(native) => match native.stop() {
            Some(stop) => SubjectFailure::Stopped(stop.clone()),
            None => unreachable!("the unmetered selector's only native refusal is a stop"),
        },
        _ => unreachable!("the unmetered selector performs no funded operation"),
    })?;
    Ok(TemporalSubjectView {
        package,
        declaration,
        occurrences,
        over,
        requirements: requirements(graph, declaration),
        source_span,
        profile,
        activation,
        captures: read_captures(captures)?,
        capture_names,
        capture_parameters,
        formula,
        formula_graph,
        predicate_leaves,
        predicate_leaf_refs,
    })
}

/// The `claim` occurrences of the clause node that FR-337's lookup resolves.
fn occurrences(
    package: &CheckedPackageV2,
    node: &CheckedSemanticNodeV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<ClauseOccurrence>, SubjectFailure> {
    let unresolved = || ViewRefusal::UnresolvedClause;
    let declaration = &node.node_id;
    let wire = unless_stopped(wire_graph(package, bounds, storage), unresolved)??;
    let key = unless_stopped(wire.key(declaration, bounds, storage), unresolved)??;
    // Each lookup below rebuilds its own graph.
    drop(wire);
    let mut found = Vec::new();
    for occurrence in node
        .occurrences
        .iter()
        .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Claim)
    {
        let triple = OccurrenceKey::new(
            key.clone(),
            crate::exact::origin(
                CheckedOccurrenceRole::Claim.as_wire(),
                occurrence.ordinal,
                bounds,
                storage,
            )?,
        );
        if resolve_clause_root(package, &triple, bounds, storage)?.is_ok() {
            found.push(ClauseOccurrence {
                node: declaration.clone(),
                role: CheckedOccurrenceRole::Claim,
                ordinal: occurrence.ordinal,
            });
        }
    }
    if found.is_empty() {
        return Err(ViewRefusal::UnresolvedClause.into());
    }
    Ok(found)
}

/// The protocol clauses whose requirements name `declaration`, from the
/// package's own FR-449 relation.
fn requirements<'p>(graph: &Graph<'p>, declaration: &CheckedNodeId) -> Vec<&'p CheckedNodeId> {
    graph
        .package()
        .protocol_activation_relation()
        .into_iter()
        .filter(|row| row.required_temporal == *declaration)
        .filter_map(|row| {
            let (node, _) = graph.resolve(&row.clause)?;
            Some(&node.node_id)
        })
        .collect()
}

/// The target of the reference term `term`.
fn reference_target(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}

fn reference_position(graph: &Graph<'_>, term: &CheckedTerm) -> Result<usize, ViewRefusal> {
    reference_target(term)
        .and_then(|target| graph.position(target))
        .ok_or(ViewRefusal::UnresolvedClause)
}

/// The id of the `value`/`parameter` node or object-free hyper clause's
/// `model_root` anchor that `term` references.
fn parameter_reference<'p>(
    graph: &Graph<'p>,
    term: &'p CheckedTerm,
) -> Result<&'p CheckedNodeId, ViewRefusal> {
    let at = reference_position(graph, term)?;
    match graph.kind(at) {
        Some(CheckedNodeKind::Value(ValueForm::Parameter))
        | Some(CheckedNodeKind::Model(ModelForm::ModelRoot)) => graph
            .node(at)
            .map(|node| &node.node_id)
            .ok_or(ViewRefusal::UnresolvedClause),
        _ => Err(ViewRefusal::UnresolvedClause),
    }
}

/// The members of the aggregate `term`.
fn members(term: &CheckedTerm) -> Result<&[CheckedTerm], ViewRefusal> {
    match term {
        CheckedTerm::Aggregate { members, .. } => Ok(members),
        _ => Err(ViewRefusal::UnresolvedClause),
    }
}

/// The value of the binding named `name` among `members`.
fn binding<'t>(members: &'t [CheckedTerm], name: &str) -> Option<&'t CheckedTerm> {
    members.iter().find_map(|member| match member {
        CheckedTerm::Binding {
            name: bound, value, ..
        } if bound.kind() == CheckedBindingNameKind::Other(name) => Some(&**value),
        _ => None,
    })
}

fn read_activation(
    term: &CheckedTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ActivationArgument, SubjectFailure> {
    read_activation_with(term, &mut ExactFormula { bounds, storage })
}

fn binding_with<'t, W: FormulaWork>(
    fields: &'t [CheckedTerm],
    name: &str,
    work: &mut W,
) -> Result<Option<&'t CheckedTerm>, W::Error> {
    for field in fields {
        work.visit()?;
        if let CheckedTerm::Binding {
            name: bound, value, ..
        } = field
        {
            if bound.kind() == CheckedBindingNameKind::Other(name) {
                return Ok(Some(value));
            }
        }
    }
    Ok(None)
}

fn read_activation_with<W: LiteralWork>(
    term: &CheckedTerm,
    work: &mut W,
) -> Result<ActivationArgument, W::Error> {
    let fields = members(term)?;
    let kind = match binding_with(fields, "kind", work)? {
        Some(kind) => work.literal(kind)?,
        None => None,
    };
    match kind {
        Some(CheckedLiteralValue::Text("origin")) => Ok(ActivationArgument::Origin),
        Some(CheckedLiteralValue::Text("each")) => {
            let trigger = binding_with(fields, "trigger", work)?
                .and_then(reference_target)
                .ok_or(ViewRefusal::UnresolvedClause)?;
            let guard = binding_with(fields, "guard", work)?
                .map(|term| reference_target(term).ok_or(ViewRefusal::UnresolvedClause))
                .transpose()?;
            work.node(trigger)?;
            if let Some(guard) = guard {
                work.node(guard)?;
            }
            Ok(ActivationArgument::Each {
                trigger: trigger.clone(),
                guard: guard.cloned(),
            })
        }
        _ => Err(ViewRefusal::UnresolvedClause.into()),
    }
}

fn read_capture_names(term: &CheckedTerm) -> Result<Vec<String>, ViewRefusal> {
    read_capture_names_with(term, &mut UnmeteredFormula)
}

fn read_capture_names_with<W: FormulaWork>(
    term: &CheckedTerm,
    work: &mut W,
) -> Result<Vec<String>, W::Error> {
    let mut names = Vec::new();
    for member in members(term)? {
        work.visit()?;
        let CheckedTerm::Binding { name, .. } = member else {
            return Err(ViewRefusal::UnresolvedClause.into());
        };
        let CheckedBindingNameKind::Other(name) = name.kind() else {
            return Err(ViewRefusal::UnresolvedClause.into());
        };
        work.text(name)?;
        work.room(&mut names)?;
        names.push(name.to_owned());
    }
    Ok(names)
}

/// The declared name of the `value`/`parameter` node `term` is the body of,
/// read under the caller's bounds and storage owner; a stop is the error.
pub(super) fn parameter_name<'t>(
    term: &'t CheckedTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<&'t str>, Stop> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return Ok(None);
    };
    let Some(name) = binding(members, "name") else {
        return Ok(None);
    };
    Ok(match name.literal_read(bounds, storage)? {
        Some(read) => match read.value {
            CheckedLiteralValue::Text(name) => Some(name),
            _ => None,
        },
        None => None,
    })
}

fn read_captures(term: &CheckedTerm) -> Result<Vec<CheckedNodeId>, ViewRefusal> {
    read_captures_with(term, &mut UnmeteredFormula)
}

fn read_captures_with<W: FormulaWork>(
    term: &CheckedTerm,
    work: &mut W,
) -> Result<Vec<CheckedNodeId>, W::Error> {
    let mut captures = Vec::new();
    for member in members(term)? {
        work.visit()?;
        let CheckedTerm::Binding { value, .. } = member else {
            return Err(ViewRefusal::UnresolvedClause.into());
        };
        let id = reference_target(value).ok_or(ViewRefusal::UnresolvedClause)?;
        work.node(id)?;
        work.room(&mut captures)?;
        captures.push(id.clone());
    }
    Ok(captures)
}

/// A body read failure keeps the original native denial separate from an
/// unsupported or malformed admitted view.
#[derive(Debug, thiserror::Error)]
pub enum ClauseBodyRefusal {
    #[error(transparent)]
    View(#[from] ViewRefusal),
    #[error(transparent)]
    Native(#[from] NativeRowError),
    #[error("clause-body allocation failed: {0}")]
    Allocation(#[from] std::collections::TryReserveError),
    #[error("native clause continuation allocation of {requested} bytes failed: {source}")]
    NativeAllocation {
        requested: usize,
        source: std::collections::TryReserveError,
    },
}

/// The native locus of every clause-body read.
const CLAUSE_BODIES: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "temporal_clause_bodies",
};

impl From<crate::wire_id::WireGraphPreparationError> for ClauseBodyRefusal {
    fn from(error: crate::wire_id::WireGraphPreparationError) -> Self {
        use crate::wire_id::WireGraphPreparationError as Error;
        match error {
            Error::Stopped(stop) => Self::Native(NativeRowError::stopped(stop, CLAUSE_BODIES)),
            Error::Allocation(source) => Self::Allocation(source),
            Error::NativeAllocation { requested, source } => {
                Self::NativeAllocation { requested, source }
            }
            Error::References(_)
            | Error::Body(_)
            | Error::Integer(_)
            | Error::TextPayload(_)
            | Error::TextStorage(_)
            | Error::Fields(_)
            | Error::SizeOverflow
            | Error::Wire(_) => unreachable!(
                "the native scope entry only orders borrowed IDs and reserves its own work lists"
            ),
        }
    }
}

/// One owner index shared by the requested clause bodies. No source graph or
/// effective model is built, and no foreign-held key is used as a position.
pub struct ClauseBodies<'p> {
    graph: Graph<'p>,
    locus: NativeJoinLocus,
}

/// Borrowed admitted declaration facts plus the one shared formula walk.
pub struct ClauseBody<'p> {
    pub over: &'p CheckedNodeId,
    pub activation: ActivationArgument,
    pub captures: Vec<CheckedNodeId>,
    pub capture_names: Vec<String>,
    pub capture_parameters: Vec<Option<&'p CheckedNodeId>>,
    pub profile: &'p CheckedSelection,
    pub formula: Vec<FormulaNodeUse<'p>>,
}

#[implements("FR-337-AC-12", "FR-338-AC-27", "FR-226-AC-13")]
fn select_capture_parameters<'p>(
    graph: &Graph<'p>,
    formula: &[FormulaNodeUse<'p>],
    names: &[String],
    activation: &ActivationArgument,
    (bounds, storage): (&Bounds, &StorageBudget),
    mut native: Option<(&mut NativeLedger<'_>, NativeJoinLocus)>,
) -> Result<Vec<Option<&'p CheckedNodeId>>, ClauseBodyRefusal> {
    if names.is_empty() {
        return Ok(Vec::new());
    }
    if let Some((budget, locus)) = &mut native {
        native_row::items(budget, *locus, names.len())?;
    }
    let mut parameters = Vec::new();
    if native.is_some() {
        parameters.try_reserve_exact(names.len())?;
    }
    parameters.resize(names.len(), None);
    let first = match activation {
        ActivationArgument::Origin => 1,
        ActivationArgument::Each { .. } => 2,
    };
    for atom in formula {
        bounds
            .poll()
            .map_err(|stop| NativeRowError::stopped(stop, CLAUSE_BODIES))?;
        if !atom.kind().is_some_and(FormulaOperation::is_atom) {
            continue;
        }
        let mut selected = None;
        for candidate in &graph.package().resolved_graph().nodes {
            bounds
                .poll()
                .map_err(|stop| NativeRowError::stopped(stop, CLAUSE_BODIES))?;
            if let Some((budget, locus)) = &mut native {
                native_row::poll(budget, *locus)?;
            }
            // Formula metadata borrows the exact original owner's node id.
            if std::ptr::eq(&candidate.node_id, atom.node) {
                selected = Some(candidate);
                break;
            }
        }
        let node = selected.ok_or(ViewRefusal::UnresolvedClause)?;
        match &mut native {
            Some((budget, locus)) => {
                let result = crate::introduced_binders::reach_term_native(
                    &mut |id, budget| {
                        for candidate in &graph.package().resolved_graph().nodes {
                            bounds
                                .poll()
                                .map_err(|stop| NativeRowError::stopped(stop, *locus))?;
                            native_row::poll(budget, *locus)?;
                            if crate::introduced_binders::compare_ids_native(
                                &candidate.node_id,
                                id,
                                budget,
                            )?
                            .is_eq()
                            {
                                return Ok::<_, ClauseBodyRefusal>(Some(candidate));
                            }
                        }
                        Ok(None)
                    },
                    &node.body,
                    None,
                    &mut |parameter, budget| {
                        record_capture_parameter(
                            parameter,
                            names,
                            first,
                            &mut parameters,
                            Some((budget, *locus)),
                        )
                    },
                    budget,
                );
                result?;
            }
            None => {
                let mut failure = None;
                crate::introduced_binders::reach_term(
                    &|id| graph.position(id).and_then(|at| graph.node(at)),
                    &node.body,
                    None,
                    &mut |parameter| {
                        if failure.is_none() {
                            failure = record_capture_parameter(
                                parameter,
                                names,
                                first,
                                &mut parameters,
                                None,
                            )
                            .err();
                        }
                    },
                    bounds,
                    storage,
                )
                .map_err(|stop| NativeRowError::stopped(stop, CLAUSE_BODIES))?;
                if let Some(failure) = failure {
                    return Err(failure);
                }
            }
        }
    }
    Ok(parameters)
}

#[implements("FR-337-AC-12", "FR-338-AC-27", "FR-226-AC-13")]
fn record_capture_parameter<'p>(
    parameter: &'p CheckedSemanticNodeV2,
    names: &[String],
    first: usize,
    parameters: &mut [Option<&'p CheckedNodeId>],
    mut native: Option<(&mut NativeLedger<'_>, NativeJoinLocus)>,
) -> Result<(), ClauseBodyRefusal> {
    let CheckedTerm::Aggregate { members, .. } = &parameter.body else {
        return Err(ViewRefusal::UnresolvedClause.into());
    };
    if let Some((budget, locus)) = &mut native {
        native_row::poll(budget, *locus)?;
    }
    let name = binding(members, "name")
        .and_then(crate::protocol_view::text)
        .ok_or(ViewRefusal::UnresolvedClause)?;
    let level = binding(members, "level").ok_or(ViewRefusal::UnresolvedClause)?;
    if let Some((budget, locus)) = &mut native {
        native_row::poll(budget, *locus)?;
    }
    let level = crate::protocol_view::integer(level)
        .and_then(|level| usize::try_from(level).ok())
        .ok_or(ViewRefusal::UnresolvedClause)?;
    let Some(index) = level
        .checked_sub(first)
        .filter(|index| *index < names.len())
    else {
        return Ok(());
    };
    if let Some((budget, locus)) = &mut native {
        native_row::poll(budget, *locus)?;
    }
    if names[index] != name {
        return Ok(());
    }
    if parameters[index].is_some_and(|previous| !std::ptr::eq(previous, &parameter.node_id)) {
        return Err(ViewRefusal::UnresolvedClause.into());
    }
    parameters[index] = Some(&parameter.node_id);
    Ok(())
}

impl<'p> ClauseBodies<'p> {
    pub fn new(
        package: &'p CheckedPackageV2,
        budget: &mut NativeLedger<'_>,
    ) -> Result<Self, NativeRowError> {
        let locus = native_row::start(budget, CLAUSE_BODIES.form)?;
        Ok(Self {
            graph: Graph::with_budget(package, budget, locus)?,
            locus,
        })
    }

    #[implements("FR-337-AC-12", "FR-338-AC-27", "FR-226-AC-13")]
    pub fn body(
        &self,
        declaration: &CheckedNodeId,
        budget: &mut NativeLedger<'_>,
    ) -> Result<ClauseBody<'p>, ClauseBodyRefusal> {
        let graph = &self.graph;
        let mut work = MeteredFormula {
            budget,
            locus: self.locus,
        };
        work.visit()?;
        let at = graph
            .position(declaration)
            .ok_or(ViewRefusal::UnresolvedClause)?;
        if graph.kind(at) != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause)) {
            return Err(ViewRefusal::UnresolvedClause.into());
        }
        let Some(CheckedTerm::Application {
            operation,
            arguments,
            ..
        }) = graph.term(at)
        else {
            return Err(ViewRefusal::UnresolvedClause.into());
        };
        let operation = operation
            .read()
            .map_err(|_| ViewRefusal::UnresolvedClause)?;
        let [over, clock, activation, captures, _fairness, formula] = arguments.as_slice() else {
            return Err(ViewRefusal::UnresolvedClause.into());
        };
        let mut profile = None;
        for law in operation.laws {
            work.visit()?;
            if law.role != LawRole::TemporalProfile {
                continue;
            }
            for selection in &graph.package().lock().profile_selections {
                work.visit()?;
                if selection.role == CheckedSelectionRole::TemporalProfile
                    && selection.definition == law.definition
                {
                    profile = Some(selection);
                    break;
                }
            }
            if profile.is_some() {
                break;
            }
        }
        let over = parameter_reference(graph, over)?;
        if !matches!(work.literal(clock)?, Some(CheckedLiteralValue::Text(_))) {
            return Err(ViewRefusal::UnresolvedClause.into());
        }
        let activation = read_activation_with(activation, &mut work)?;
        let capture_names = read_capture_names_with(captures, &mut work)?;
        let captures = read_captures_with(captures, &mut work)?;
        let root = reference_position(graph, formula)?;
        let (formula, _leaves, _leaf_refs) = formula_reads_with(graph, root, None, &mut work)?;
        let capture_parameters = select_capture_parameters(
            graph,
            &formula,
            &capture_names,
            &activation,
            (work.budget.bounds(), work.budget.owner()),
            Some((work.budget, work.locus)),
        )?;
        Ok(ClauseBody {
            over,
            activation,
            captures,
            capture_names,
            capture_parameters,
            profile: profile.ok_or(ViewRefusal::UnresolvedClause)?,
            formula,
        })
    }

    pub fn node(&self, id: &CheckedNodeId) -> Option<&'p CheckedSemanticNodeV2> {
        self.graph.position(id).and_then(|at| self.graph.node(at))
    }
}

trait FormulaWork {
    type Error: From<ViewRefusal>;
    fn visit(&mut self) -> Result<(), Self::Error>;
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error>;
    fn node(&mut self, id: &CheckedNodeId) -> Result<(), Self::Error>;
    fn canonicalize_leaves<'p>(
        &mut self,
        graph: &Graph<'p>,
        leaves: &mut Vec<&'p CheckedNodeId>,
    ) -> Result<(), Self::Error>;
    fn text(&mut self, text: &str) -> Result<(), Self::Error>;
    fn interval(&mut self, interval: &CheckedOperationInterval) -> Result<(), Self::Error>;
}

enum CanonicalLeafFailure {
    Stopped(Stop),
    View(ViewRefusal),
    Allocation {
        requested_bytes: usize,
        source: std::collections::TryReserveError,
    },
}

fn canonicalize_leaf_ids<'p>(
    graph: &Graph<'p>,
    leaves: &mut Vec<&'p CheckedNodeId>,
    budget: &mut NativeLedger<'_>,
) -> Result<(), CanonicalLeafFailure> {
    let nodes = &graph.package().resolved_graph().nodes;
    let count = nodes
        .len()
        .checked_add(leaves.len())
        .ok_or(CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause))?;
    let identity_bytes = count
        .checked_mul(std::mem::size_of::<&CheckedNodeId>())
        .ok_or(CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause))?;
    let canonical_bytes = count
        .checked_mul(std::mem::size_of::<Option<&CheckedNodeId>>())
        .ok_or(CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause))?;
    let requested_bytes = identity_bytes
        .checked_add(canonical_bytes)
        .ok_or(CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause))?;
    budget
        .reserve_bytes(requested_bytes as u128)
        .map_err(CanonicalLeafFailure::Stopped)?;

    let mut identities = Vec::new();
    identities
        .try_reserve_exact(count)
        .map_err(|source| CanonicalLeafFailure::Allocation {
            requested_bytes,
            source,
        })?;
    identities.extend(nodes.iter().map(|node| &node.node_id));
    identities.extend(leaves.iter().copied());

    let ranks = crate::wire_id::rank_node_ids_native(&identities, budget).map_err(|error| {
        use crate::wire_id::NativeWireGraphError;
        match error {
            NativeWireGraphError::Funding(stop) => CanonicalLeafFailure::Stopped(stop),
            NativeWireGraphError::Allocation(source) => CanonicalLeafFailure::Allocation {
                requested_bytes,
                source,
            },
            NativeWireGraphError::NativeAllocation { requested, source } => {
                CanonicalLeafFailure::Allocation {
                    requested_bytes: requested,
                    source,
                }
            }
            NativeWireGraphError::Wire(_)
            | NativeWireGraphError::Preparation(_)
            | NativeWireGraphError::SizeOverflow => {
                CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause)
            }
        }
    })?;

    let mut canonical = Vec::new();
    canonical
        .try_reserve_exact(count)
        .map_err(|source| CanonicalLeafFailure::Allocation {
            requested_bytes,
            source,
        })?;
    canonical.resize(count, None);
    for (position, node) in nodes.iter().enumerate() {
        let rank = ranks
            .rank_at(position)
            .ok_or(CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause))?;
        canonical[rank] = Some(&node.node_id);
    }
    for (position, leaf) in leaves.iter_mut().enumerate() {
        let rank = ranks
            .rank_at(nodes.len() + position)
            .ok_or(CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause))?;
        if canonical[rank].is_none() {
            canonical[rank] = Some(*leaf);
        }
        *leaf = canonical
            .get(rank)
            .and_then(|identity| *identity)
            .ok_or(CanonicalLeafFailure::View(ViewRefusal::UnresolvedClause))?;
    }
    Ok(())
}

struct UnmeteredFormula;
impl FormulaWork for UnmeteredFormula {
    type Error = ViewRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        list.reserve(1);
        Ok(())
    }
    fn node(&mut self, _: &CheckedNodeId) -> Result<(), Self::Error> {
        Ok(())
    }
    fn canonicalize_leaves<'p>(
        &mut self,
        graph: &Graph<'p>,
        leaves: &mut Vec<&'p CheckedNodeId>,
    ) -> Result<(), Self::Error> {
        for leaf in leaves {
            let position = graph.position(leaf).ok_or(ViewRefusal::UnresolvedClause)?;
            *leaf = &graph
                .node(position)
                .ok_or(ViewRefusal::UnresolvedClause)?
                .node_id;
        }
        Ok(())
    }
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn interval(&mut self, _: &CheckedOperationInterval) -> Result<(), Self::Error> {
        Ok(())
    }
}

/// A formula walk that also decodes literals under its caller's bounds and
/// storage owner.
trait LiteralWork: FormulaWork {
    fn literal<'t>(
        &mut self,
        term: &'t CheckedTerm,
    ) -> Result<Option<CheckedLiteralValue<'t>>, Self::Error>;
}

/// Why the unmetered subject read stopped: the view's refusal, or the
/// caller's stop.
pub(super) enum SubjectFailure {
    View(ViewRefusal),
    Stopped(Stop),
}

impl From<ViewRefusal> for SubjectFailure {
    fn from(refusal: ViewRefusal) -> Self {
        Self::View(refusal)
    }
}

impl From<Stop> for SubjectFailure {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl SubjectFailure {
    /// The stop outermost, the view's refusal inside.
    pub(super) fn split<T>(read: Result<T, Self>) -> Result<Result<T, ViewRefusal>, Stop> {
        match read {
            Ok(value) => Ok(Ok(value)),
            Err(Self::View(refusal)) => Ok(Err(refusal)),
            Err(Self::Stopped(stop)) => Err(stop),
        }
    }
}

/// The unmetered walk with the caller's bounds for its literal reads.
struct ExactFormula<'b> {
    bounds: &'b Bounds,
    storage: &'b StorageBudget,
}

impl FormulaWork for ExactFormula<'_> {
    type Error = SubjectFailure;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.bounds.poll()?;
        Ok(())
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        list.reserve(1);
        Ok(())
    }
    fn node(&mut self, _: &CheckedNodeId) -> Result<(), Self::Error> {
        Ok(())
    }
    fn canonicalize_leaves<'p>(
        &mut self,
        graph: &Graph<'p>,
        leaves: &mut Vec<&'p CheckedNodeId>,
    ) -> Result<(), Self::Error> {
        let mut budget =
            NativeLedger::new(self.bounds, self.storage).map_err(SubjectFailure::Stopped)?;
        canonicalize_leaf_ids(graph, leaves, &mut budget).map_err(|failure| match failure {
            CanonicalLeafFailure::Stopped(stop) => SubjectFailure::Stopped(stop),
            CanonicalLeafFailure::View(refusal) => SubjectFailure::View(refusal),
            CanonicalLeafFailure::Allocation {
                requested_bytes, ..
            } => {
                SubjectFailure::Stopped(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes,
                }))
            }
        })
    }
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn interval(&mut self, _: &CheckedOperationInterval) -> Result<(), Self::Error> {
        Ok(())
    }
}

impl LiteralWork for ExactFormula<'_> {
    fn literal<'t>(
        &mut self,
        term: &'t CheckedTerm,
    ) -> Result<Option<CheckedLiteralValue<'t>>, Self::Error> {
        Ok(term
            .literal_read(self.bounds, self.storage)?
            .map(|read| read.value))
    }
}

struct MeteredFormula<'a, 'l> {
    budget: &'a mut NativeLedger<'l>,
    locus: NativeJoinLocus,
}

impl LiteralWork for MeteredFormula<'_, '_> {
    fn literal<'t>(
        &mut self,
        term: &'t CheckedTerm,
    ) -> Result<Option<CheckedLiteralValue<'t>>, Self::Error> {
        term.literal_read(self.budget.bounds(), self.budget.owner())
            .map(|read| read.map(|read| read.value))
            .map_err(|stop| NativeRowError::stopped(stop, self.locus).into())
    }
}
impl FormulaWork for MeteredFormula<'_, '_> {
    type Error = ClauseBodyRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(native_row::poll(self.budget, self.locus)?)
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        if list.len() == list.capacity() {
            let additional = list.len().max(1);
            native_row::items(
                self.budget,
                self.locus,
                list.len().saturating_add(additional),
            )?;
            list.try_reserve_exact(additional)?;
        }
        Ok(())
    }
    fn node(&mut self, id: &CheckedNodeId) -> Result<(), Self::Error> {
        Ok(native_row::node(self.budget, self.locus, id)?)
    }
    fn canonicalize_leaves<'p>(
        &mut self,
        graph: &Graph<'p>,
        leaves: &mut Vec<&'p CheckedNodeId>,
    ) -> Result<(), Self::Error> {
        canonicalize_leaf_ids(graph, leaves, self.budget).map_err(|failure| match failure {
            CanonicalLeafFailure::Stopped(stop) => {
                ClauseBodyRefusal::Native(NativeRowError::stopped(stop, self.locus))
            }
            CanonicalLeafFailure::View(refusal) => ClauseBodyRefusal::View(refusal),
            CanonicalLeafFailure::Allocation {
                requested_bytes,
                source,
            } => ClauseBodyRefusal::NativeAllocation {
                requested: requested_bytes,
                source,
            },
        })
    }
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        Ok(native_row::text(self.budget, self.locus, text)?)
    }
    fn interval(&mut self, interval: &CheckedOperationInterval) -> Result<(), Self::Error> {
        match interval {
            CheckedOperationInterval::Integer { lower, upper } => {
                native_row::integer(self.budget, self.locus, lower)?;
                if let Some(upper) = upper {
                    native_row::integer(self.budget, self.locus, upper)?;
                }
            }
            CheckedOperationInterval::Timed { lower, upper, .. } => {
                native_row::integer(self.budget, self.locus, &lower.numerator)?;
                native_row::integer(self.budget, self.locus, &lower.denominator)?;
                if let Some(upper) = upper {
                    native_row::integer(self.budget, self.locus, &upper.numerator)?;
                    native_row::integer(self.budget, self.locus, &upper.denominator)?;
                }
            }
        }
        Ok(())
    }
}

/// The formula nodes rooted at `root` in pre-order with their operand
/// positions, and the Boolean operand of each `holds` among them.
fn formula_reads<'p>(
    graph: &Graph<'p>,
    root: usize,
    visits: u64,
) -> Result<(Vec<FormulaNodeUse<'p>>, Vec<CheckedNodeId>), ViewRefusal> {
    formula_reads_with(graph, root, Some(visits), &mut UnmeteredFormula)
        .map(|(formula, leaves, _leaf_refs)| (formula, leaves))
}

fn formula_reads_with<'p, W: FormulaWork>(
    graph: &Graph<'p>,
    root: usize,
    visits: Option<u64>,
    work: &mut W,
) -> Result<
    (
        Vec<FormulaNodeUse<'p>>,
        Vec<CheckedNodeId>,
        Vec<&'p CheckedNodeId>,
    ),
    W::Error,
> {
    let mut uses: Vec<FormulaNodeUse<'p>> = Vec::new();
    let mut leaves = Vec::new();
    let mut leaf_refs = Vec::new();
    // Each pending entry is a node and the position of the parent that
    // listed it; operands pop in operand order, so they append in that order.
    let mut pending: Vec<(usize, Option<usize>)> = Vec::new();
    work.room(&mut pending)?;
    pending.push((root, None));
    while let Some((at, parent)) = pending.pop() {
        work.visit()?;
        if visits
            .is_some_and(|visits| u64::try_from(uses.len()).map_or(true, |read| read >= visits))
        {
            return Err(ViewRefusal::FormulaTooLarge.into());
        }
        if graph.kind(at) != Some(CheckedNodeKind::Temporal(TemporalForm::Formula)) {
            return Err(ViewRefusal::UnresolvedClause.into());
        }
        let operation = graph.operation(at).ok_or(ViewRefusal::UnresolvedClause)?;
        let interval = match graph.member(at) {
            Some(CheckedOperationMember::TemporalInterval { interval }) => {
                if let Some(interval) = interval {
                    work.interval(interval)?;
                }
                interval.clone()
            }
            _ => None,
        };
        let arguments = graph.arguments(at).ok_or(ViewRefusal::UnresolvedClause)?;
        let aggregate = if FormulaOperation::of(operation) == Some(FormulaOperation::Aggregate) {
            let [CheckedTerm::Aggregate { .. }] = arguments else {
                return Err(ViewRefusal::UnresolvedClause.into());
            };
            Some(&arguments[0])
        } else {
            None
        };
        let position = uses.len();
        if let Some(parent) = parent {
            let operands = &mut uses
                .get_mut(parent)
                .ok_or(ViewRefusal::UnresolvedClause)?
                .operands;
            work.room(operands)?;
            operands.push(position);
        }
        work.room(&mut uses)?;
        uses.push(FormulaNodeUse {
            node: graph
                .node(at)
                .map(|node| &node.node_id)
                .ok_or(ViewRefusal::UnresolvedClause)?,
            operation,
            interval,
            aggregate,
            operands: Vec::new(),
        });
        if FormulaOperation::of(operation) == Some(FormulaOperation::Holds) {
            let [operand] = arguments else {
                return Err(ViewRefusal::UnresolvedClause.into());
            };
            let leaf = reference_target(operand).ok_or(ViewRefusal::UnresolvedClause)?;
            work.node(leaf)?;
            work.room(&mut leaves)?;
            work.room(&mut leaf_refs)?;
            leaves.push(leaf.clone());
            leaf_refs.push(leaf);
        } else if aggregate.is_none() {
            for operand in arguments.iter().rev() {
                work.visit()?;
                work.room(&mut pending)?;
                pending.push((reference_position(graph, operand)?, Some(position)));
            }
        }
    }
    work.canonicalize_leaves(graph, &mut leaf_refs)?;
    Ok((uses, leaves, leaf_refs))
}

/// The package's FR-449 activation map: each protocol clause with the
/// temporal clause its `requirements` name, in the package's row order.
pub fn activation_relation(package: &CheckedPackageV2) -> Vec<(CheckedNodeId, CheckedNodeId)> {
    package
        .protocol_activation_relation()
        .into_iter()
        .map(|row| (row.clause, row.required_temporal))
        .collect()
}

#[cfg(test)]
mod formula_operation_tests {
    use super::*;

    #[test]
    fn identities_decode_to_operations_with_their_direction() {
        assert_eq!(
            FormulaOperation::of("filament.op.temporal.holds"),
            Some(FormulaOperation::Holds)
        );
        assert!(FormulaOperation::Holds.is_atom());
        assert!(FormulaOperation::Aggregate.is_atom());
        assert!(!FormulaOperation::And.is_atom());
        assert_eq!(
            FormulaOperation::of("filament.op.temporal.until")
                .and_then(FormulaOperation::direction),
            Some(OperatorDirection::Future)
        );
        assert_eq!(
            FormulaOperation::of("filament.op.temporal.triggered")
                .and_then(FormulaOperation::direction),
            Some(OperatorDirection::Past)
        );
        assert_eq!(FormulaOperation::And.direction(), None);
        assert_eq!(FormulaOperation::of("filament.op.integer.add"), None);
    }
}
