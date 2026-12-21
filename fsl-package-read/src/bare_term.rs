// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940 "Package forms of the source-checked evaluators": the `holds`
//! conditions and the activation guard of a temporal clause, read from the
//! package's own nodes.
//!
//! A clause term is located by the clause node's key and, for a `holds`
//! condition, by the atom's use position in the clause's `formula_graph()`
//! pre-order (FR-515), which FR-515 "One evaluator formula" makes the source
//! formula's pre-order. The term's free binders are the clause's `over`
//! parameter, the trigger binder of an `on each` activation and the binders
//! of its captures, each classified by the clause the view reads. Nothing
//! here names a `CheckedPackage`, a `CheckedBody` or a source graph.

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_model::{
    CheckedFairnessGranularity, CheckedFairnessKind, CheckedFairnessTarget, CheckedNodeId,
    CheckedNodeKind, CheckedOperationMember, CheckedSemanticNodeV2, CheckedTerm,
    CheckedTraversalBudget, NativeJoinBudget, NativeJoinLocus, ProtocolForm, SelectedExactIdentity,
    StateForm, TemporalForm,
};
use filament_exact::{Bounds, EffectiveId, NodeKey, StorageBudget, StorageLease};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{
    FairnessConstraint, FairnessGranularity, FairnessKind, FairnessOperation,
};
use ix_trace_rs::implements;

type ClauseProtocolFairness = (
    Vec<(
        filament_checked::model::protocol::CheckedProtocolFairness,
        fsl_foundation::Span,
    )>,
    Vec<fsl_semantics::check::PackageFairnessMember>,
);

use crate::analysis_view::AnalysisView;
use crate::bare::BarePackage;
use crate::bare_slot::{
    BareProtocolPreparationError, BareSelectionFailure, SlotAdmission, SlotFailure,
};
use crate::checked_views::{temporal_subject, ActivationArgument, FormulaOperation};
use crate::native_row::{self, NativeLedger, NativeRowError};
use crate::protocol_selection::SlotSelectionFailure;
use crate::protocol_view::{group_member, text};
use crate::read::{wire_graph, wire_graph_with};
use crate::reader_protocol_projection::{
    preparation_finish, BareWalker, PreparationCaller, ReaderProtocolProjection, UnsupportedView,
    WalkFailure,
};

#[path = "bare_term_aggregate.rs"]
mod aggregate;
mod clause_inventory;
mod declaration;
pub(crate) use declaration::{declaration_index, declaration_index_with};
mod frame;

mod imported;
pub use imported::{BareImportedOperationClause, ImportedClauseFailure};
mod process;
mod transition;

#[path = "bare_term/interval_conversion.rs"]
mod interval_conversion;
pub(crate) use interval_conversion::checked_interval;

/// Which binder of its temporal clause a clause term reads (FR-337 "Captures
/// at S3": `over` first, then the trigger binder, then the captures).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseBinder {
    /// The clause's `over` parameter.
    Over,
    /// The trigger binder of an `on each` activation.
    Trigger,
    /// The binder of the clause's capture at this source-order index.
    Capture(usize),
}

/// A projected clause term and the clause binder each of its local slots
/// reads.
pub struct BareClauseTerm {
    projection: ReaderProtocolProjection,
    binders: Vec<(usize, ClauseBinder)>,
    names: Vec<String>,
}

/// A rooted projection keeps selection, source attribution and allocation
/// refusals distinct from evaluator faults.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum BareUseProjectionRefusal {
    /// The existing semantic projection refused the selected term.
    #[error("package term selection refused: {0:?}")]
    Selection(BareSelectionFailure),
    /// The original consuming-use source or native owner refused the join.
    #[error(transparent)]
    Use(#[from] crate::occurrence_source::UseSourceRefusal),
}

#[derive(Clone)]
enum ProtocolFairnessOwner {
    Root {
        protocol: String,
    },
    Attempt {
        protocol: String,
        id: filament_checked::model::protocol::ProtocolNodeId,
    },
    Branch {
        protocol: String,
        id: filament_checked::model::protocol::ProtocolNodeId,
        labels: BTreeSet<String>,
    },
    Compensation {
        protocol: String,
        index: usize,
    },
}

impl ProtocolFairnessOwner {
    fn protocol(&self) -> &str {
        match self {
            Self::Root { protocol }
            | Self::Attempt { protocol, .. }
            | Self::Branch { protocol, .. }
            | Self::Compensation { protocol, .. } => protocol,
        }
    }
}

impl From<BareSelectionFailure> for BareUseProjectionRefusal {
    fn from(refusal: BareSelectionFailure) -> Self {
        Self::Selection(refusal)
    }
}

impl From<NativeRowError> for BareUseProjectionRefusal {
    fn from(refusal: NativeRowError) -> Self {
        Self::Use(refusal.into())
    }
}

impl BareClauseTerm {
    /// The term's evaluator nodes.
    pub fn projection(&self) -> &ReaderProtocolProjection {
        &self.projection
    }

    /// Each local slot the term reads with the clause binder bound there.
    pub fn binders(&self) -> &[(usize, ClauseBinder)] {
        &self.binders
    }

    /// Each local slot the term reads with the declared name of the clause
    /// binder bound there, in the order of [`Self::binders`].
    pub fn named_binders(&self) -> impl Iterator<Item = (usize, &str)> {
        self.binders
            .iter()
            .zip(&self.names)
            .map(|((slot, _), name)| (*slot, name.as_str()))
    }
}

pub(crate) fn fault(invariant: &'static str) -> BareSelectionFailure {
    SlotSelectionFailure::Fault(InternalFault::new("FR-940", invariant)).into()
}

/// A source-model fault is the fault `invariant`; the caller's stop stays a stop.
pub(crate) fn source_model_fault(
    invariant: &'static str,
) -> impl FnOnce(crate::source_model_read::SourceModelFault) -> BareSelectionFailure {
    move |failure| match failure {
        crate::source_model_read::SourceModelFault::Stopped(stop) => {
            BareSelectionFailure::stopped(invariant)(stop)
        }
        _ => fault(invariant),
    }
}

pub(crate) fn walk_failure(failure: WalkFailure) -> BareSelectionFailure {
    match failure {
        WalkFailure::Unsupported(view) => BareSelectionFailure::Unsupported(Box::new(view)),
        WalkFailure::FunctionParameterType { view, .. }
        | WalkFailure::FunctionResultType { view, .. } => BareSelectionFailure::Unsupported(view),
        WalkFailure::Equality(refusal) => BareSelectionFailure::Equality(refusal),
        WalkFailure::Fault(failure) => SlotSelectionFailure::Fault(failure).into(),
        WalkFailure::Stopped(stop) => BareSelectionFailure::stopped("bare-walk")(stop),
    }
}

/// Which term of the clause to project.
enum ClauseTerm {
    Holds(usize),
    Aggregate(filament_contract_model::CheckedUseLocationSlot),
    Guard,
    Capture(usize),
}

/// A fairness projection preserves both the original clause refusal and a
/// denial on the invocation's cumulative native work/storage ledger.
#[derive(Debug, thiserror::Error)]
pub enum BareFairnessRefusal {
    /// The clause or fairness target has no admitted package form.
    #[error("fairness clause refused: {0:?}")]
    Clause(BareClauseRefusal),
    /// The existing native allowance was exhausted before the read or copy.
    #[error(transparent)]
    Native(#[from] NativeRowError),
    /// The admitted structural identity could not be materialized.
    #[error(transparent)]
    Structural(#[from] crate::wire_id::WireIdError),
    /// A prepaid structural-key reservation failed.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
}

impl From<BareClauseRefusal> for BareFairnessRefusal {
    fn from(refusal: BareClauseRefusal) -> Self {
        Self::Clause(refusal)
    }
}

/// Complete clause fairness and the exact joined identity used at construction.
/// Borrowed identities price later copies without substituting receiver types.
pub struct BareClauseConstraints<'a> {
    constraints: Vec<fsl_semantics::check::ClauseConstraint>,
    declaring: Vec<&'a EffectiveId>,
}
impl BareClauseConstraints<'_> {
    /// Actual constraints in admitted fairness-member order.
    pub fn constraints(&self) -> &[fsl_semantics::check::ClauseConstraint] {
        &self.constraints
    }
    /// Exact identity that constructed the constraint at this position.
    pub fn declaring_at(&self, position: usize) -> Option<&EffectiveId> {
        self.declaring.get(position).copied()
    }
}

/// A batch clause-form read keeps admitted-view, existing form and native
/// refusals distinct; no denial is converted into a semantic pending fact.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum BareClauseFormRefusal {
    /// An existing package clause-form refusal.
    #[error("package clause form refused: {0:?}")]
    Form(BareClauseRefusal),
    /// The requested naming row or clause shape is not owned by this package.
    #[error(transparent)]
    View(#[from] crate::checked_views::ViewRefusal),
    /// The invocation's original native allowance was exhausted.
    #[error(transparent)]
    Native(#[from] NativeRowError),
    /// A paid body reservation failed.
    #[error("package clause body allocation failed: {0}")]
    Allocation(#[from] std::collections::TryReserveError),
    /// An exact formula use has no source association, or its owner refused.
    #[error(transparent)]
    Use(#[from] crate::occurrence_source::UseSourceRefusal),
    /// Original native continuation allocation, in its owner's byte units.
    #[error("native clause continuation allocation of {requested} bytes failed: {source}")]
    NativeAllocation {
        /// Original whole native reservation request.
        requested: usize,
        /// Original physical allocator refusal.
        source: std::collections::TryReserveError,
    },
}

impl BareClauseFormRefusal {
    /// Classify the original clause-form refusal without replacing its owner.
    #[implements("FR-753-AC-11")]
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        use fsl_foundation::Code;
        let (code, cause) = match self {
            Self::Use(error) => return error.catalog_code(),
            Self::Native(error) => {
                return crate::occurrence_source::UseSourceRefusal::Native(error.clone())
                    .catalog_code();
            }
            Self::Allocation(_) | Self::NativeAllocation { .. } => {
                (Code::ResourceExhausted, "allocation-failed")
            }
            Self::Form(_) | Self::View(_) => (Code::InvalidPackage, "invalid-value"),
        };
        filament_semantic_value::catalog::CatalogCode::new(code.as_str(), cause)
    }
}

impl From<BareClauseRefusal> for BareClauseFormRefusal {
    fn from(refusal: BareClauseRefusal) -> Self {
        Self::Form(refusal)
    }
}
impl From<crate::checked_views::ClauseBodyRefusal> for BareClauseFormRefusal {
    fn from(refusal: crate::checked_views::ClauseBodyRefusal) -> Self {
        match refusal {
            crate::checked_views::ClauseBodyRefusal::View(refusal) => Self::View(refusal),
            crate::checked_views::ClauseBodyRefusal::Native(refusal) => Self::Native(refusal),
            crate::checked_views::ClauseBodyRefusal::Allocation(refusal) => {
                Self::Allocation(refusal)
            }
            crate::checked_views::ClauseBodyRefusal::NativeAllocation { requested, source } => {
                Self::NativeAllocation { requested, source }
            }
        }
    }
}

struct FormParts<'a, 'p> {
    over: &'p CheckedNodeId,
    activation: &'a ActivationArgument,
    captures: &'a [CheckedNodeId],
    capture_names: &'a [String],
    capture_parameters: &'a [Option<&'p CheckedNodeId>],
    formula: &'a [crate::checked_views::FormulaNodeUse<'p>],
    profile: &'p filament_contract_model::CheckedSelection,
}

type FormAtomSpan<'a, W, E> = dyn for<'p, 'entry> FnMut(
        usize,
        &'entry crate::checked_views::FormulaNodeUse<'p>,
        &mut W,
    ) -> Result<fsl_foundation::Span, E>
    + 'a;

struct FormResolution<'n, 'a, W: FormWork> {
    lookup: &'a dyn Fn(&CheckedNodeId) -> Option<&'n CheckedSemanticNodeV2>,
    malformed: &'a dyn Fn() -> BareClauseRefusal,
    atom_span: &'a mut FormAtomSpan<'a, W, W::Error>,
    work: &'a mut W,
}

pub(crate) trait FairnessWork {
    fn inspect(&mut self, _: &CheckedNodeId) -> Result<(), Self::Error> {
        Ok(())
    }
    type Error: From<BareClauseRefusal>;
    fn visit(&mut self) -> Result<(), Self::Error>;
    fn items(&mut self, count: usize) -> Result<(), Self::Error>;
    fn text(&mut self, value: &str) -> Result<(), Self::Error>;
    fn node(&mut self, value: &CheckedNodeId) -> Result<(), Self::Error>;
    fn effective(&mut self, value: &EffectiveId) -> Result<(), Self::Error> {
        self.items(value.owner_chain().len())?;
        for original in value.owner_chain() {
            self.text(original.package())?;
            self.text(original.node())?;
        }
        Ok(())
    }
}

/// The plain clause-form route: no ledger, the caller's bounds and storage
/// owner for each kernel construction.
struct UnmeteredFairness<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl FairnessWork for UnmeteredFairness<'_> {
    type Error = BareClauseRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn items(&mut self, _: usize) -> Result<(), Self::Error> {
        Ok(())
    }
    fn text(&mut self, _: &str) -> Result<(), Self::Error> {
        Ok(())
    }
    fn node(&mut self, _: &CheckedNodeId) -> Result<(), Self::Error> {
        Ok(())
    }
}

struct BoundedFairness<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    lease: Option<StorageLease>,
}

impl BoundedFairness<'_> {
    fn retain(&mut self, bytes: usize) -> Result<(), BareFairnessRefusal> {
        let bytes = u64::try_from(bytes).unwrap_or(u64::MAX);
        let total = self
            .lease
            .as_ref()
            .map_or(0, StorageLease::bytes)
            .saturating_add(bytes);
        let next = self
            .storage
            .reserve(total)
            .map_err(|stop| NativeRowError::stopped(stop, NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "temporal_clause_constraints",
            }))?;
        self.lease = Some(next);
        Ok(())
    }
}

impl FairnessWork for BoundedFairness<'_> {
    type Error = BareFairnessRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.bounds.poll().map_err(|stop| NativeRowError::stopped(stop, NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "temporal_clause_constraints",
        }).into())
    }
    fn items(&mut self, count: usize) -> Result<(), Self::Error> {
        self.visit()?;
        self.retain(count.saturating_mul(std::mem::size_of::<usize>()))
    }
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        self.visit()?;
        self.retain(value.len())
    }
    fn node(&mut self, value: &CheckedNodeId) -> Result<(), Self::Error> {
        let _ = value;
        self.visit()
    }
}

struct MeteredFairness<'a, 'l> {
    budget: &'a mut NativeLedger<'l>,
    locus: NativeJoinLocus,
}

impl FairnessWork for MeteredFairness<'_, '_> {
    type Error = BareFairnessRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(native_row::work(self.budget, self.locus, 1)?)
    }
    fn items(&mut self, count: usize) -> Result<(), Self::Error> {
        Ok(native_row::items(self.budget, self.locus, count)?)
    }
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        Ok(native_row::text(self.budget, self.locus, value)?)
    }
    fn node(&mut self, value: &CheckedNodeId) -> Result<(), Self::Error> {
        Ok(native_row::node(self.budget, self.locus, value)?)
    }
}

trait FormWork: FairnessWork {
    /// The caller's bounds and storage owner for each kernel read or construction.
    fn exact(&self) -> (&Bounds, &StorageBudget);
    fn value_type(&mut self, value: &filament_exact::ValueType) -> Result<(), Self::Error>;
    /// Convert an operator interval, `None` for one that is no interval.
    fn interval(
        &mut self,
        value: &crate::CheckedOperationInterval,
    ) -> Result<Option<filament_checked::model::temporal::CheckedInterval>, Self::Error>;
}
impl FormWork for UnmeteredFairness<'_> {
    fn exact(&self) -> (&Bounds, &StorageBudget) {
        (self.bounds, self.storage)
    }
    fn value_type(&mut self, _: &filament_exact::ValueType) -> Result<(), Self::Error> {
        Ok(())
    }
    fn interval(
        &mut self,
        value: &crate::CheckedOperationInterval,
    ) -> Result<Option<filament_checked::model::temporal::CheckedInterval>, Self::Error> {
        Ok(checked_interval(value, self.bounds, self.storage)?)
    }
}
struct MeteredForm<'a, 'l> {
    budget: &'a mut NativeLedger<'l>,
    locus: NativeJoinLocus,
}
impl FairnessWork for MeteredForm<'_, '_> {
    type Error = BareClauseFormRefusal;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(native_row::work(self.budget, self.locus, 1)?)
    }
    fn items(&mut self, count: usize) -> Result<(), Self::Error> {
        Ok(native_row::items(self.budget, self.locus, count)?)
    }
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        Ok(native_row::text(self.budget, self.locus, text)?)
    }
    fn node(&mut self, node: &CheckedNodeId) -> Result<(), Self::Error> {
        Ok(native_row::node(self.budget, self.locus, node)?)
    }
}
impl FormWork for MeteredForm<'_, '_> {
    fn exact(&self) -> (&Bounds, &StorageBudget) {
        (self.budget.bounds(), self.budget.owner())
    }
    fn value_type(&mut self, value: &filament_exact::ValueType) -> Result<(), Self::Error> {
        Ok(native_row::value_type(self.budget, self.locus, value)?)
    }
    fn interval(
        &mut self,
        value: &crate::CheckedOperationInterval,
    ) -> Result<Option<filament_checked::model::temporal::CheckedInterval>, Self::Error> {
        self.visit()?;
        if let crate::CheckedOperationInterval::Timed { lower, upper, .. } = value {
            for bound in std::iter::once(lower).chain(upper) {
                native_row::integer(self.budget, self.locus, &bound.numerator)?;
                native_row::integer(self.budget, self.locus, &bound.denominator)?;
            }
        }
        checked_interval(value, self.budget.bounds(), self.budget.owner())
            .map_err(|stop| BareClauseRefusal::Stopped(stop).into())
    }
}

impl<'p> BarePackage<'p> {
    /// Read a document-held temporal clause's model-operation fairness from
    /// admitted operation members and this owner's joined identity rows.
    /// Every visited member/identity row and retained copy is charged to the
    /// invocation's existing native allowance before it is read or copied.
    pub fn temporal_clause_fairness_with_budget(
        &self,
        declaration: &CheckedNodeId,
        owner: &mut NativeJoinBudget,
    ) -> Result<Vec<FairnessConstraint>, BareFairnessRefusal> {
        let mut ledger =
            NativeLedger::of(&*owner).map_err(crate::row_ledger::stopped("temporal_fairness"))?;
        let budget = &mut ledger;
        let locus = native_row::start(budget, "temporal_fairness")?;
        let mut work = MeteredFairness { budget, locus };
        work.visit()?;
        if self.package().node_kind(declaration)
            != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
        {
            return Err(BareClauseRefusal::from(fault("fairness-clause-is-admitted")).into());
        }
        let term = self
            .package()
            .term(declaration)
            .ok_or_else(|| BareClauseRefusal::from(fault("fairness-clause-is-admitted")))?;
        self.read_clause_fairness(declaration, term, &mut work)
    }

    /// Read complete operation fairness facts from the actual owning clause.
    /// Context identities and operation names come from admitted fairness
    /// targets, alongside the exact joined object identity. Every conversion
    /// and retained copy consumes the caller's existing native allowance.
    pub fn temporal_clause_constraints_with_budget<'a>(
        &'a self,
        declaration: &CheckedNodeId,
        owner: &mut NativeJoinBudget,
    ) -> Result<BareClauseConstraints<'a>, BareFairnessRefusal> {
        use crate::wire_id::{StructuralKeyMaterializationError, StructuralKeys};
        let owner: &NativeJoinBudget = owner;
        let mut ledger = NativeLedger::of(owner)
            .map_err(crate::row_ledger::stopped("temporal_clause_constraints"))?;
        let budget = &mut ledger;
        let locus = native_row::start(budget, "temporal_clause_constraints")?;
        let mut work = MeteredFairness { budget, locus };
        work.visit()?;
        if self.package().node_kind(declaration)
            != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
        {
            return Err(BareClauseRefusal::from(fault("fairness-clause-is-admitted")).into());
        }
        let term = self
            .package()
            .term(declaration)
            .ok_or_else(|| BareClauseRefusal::from(fault("fairness-clause-is-admitted")))?;
        let mut keys = StructuralKeys::default();
        let CheckedTerm::Application { arguments, .. } = term else {
            return Err(BareClauseRefusal::from(fault("fairness-clause-is-admitted")).into());
        };
        let [_, _, _, _, CheckedTerm::Aggregate { members, .. }, _] = arguments.as_slice() else {
            return Err(BareClauseRefusal::from(fault("fairness-clause-is-admitted")).into());
        };
        work.visit()?;
        work.items(members.len())?;
        let mut declaring = Vec::new();
        declaring.try_reserve_exact(members.len())?;
        let constraints = self.read_clause_fairness_with(
            declaration,
            term,
            &mut work,
            false,
            |context, name, identity, constraint, work| {
                let node = match keys.try_key(context, owner.bounds(), owner.storage(), work.locus) {
                    Ok(node) => node,
                    Err(StructuralKeyMaterializationError::Wire(error)) => return Err(error.into()),
                    Err(StructuralKeyMaterializationError::Allocation(error)) => {
                        return Err(error.into());
                    }
                    Err(StructuralKeyMaterializationError::Stopped { stop, locus }) => {
                        return Err(NativeRowError::stopped(stop, locus).into());
                    }
                };
                // Identifier owns a separate copy from FairnessOperation.
                work.text(name)?;
                let operation =
                    crate::exact::identifier(name, work.budget.bounds(), work.budget.owner())
                        .map_err(|stop| NativeRowError::stopped(stop, work.locus))?
                        .ok_or_else(|| {
                            BareClauseRefusal::from(fault("fairness-operation-name-is-admitted"))
                        })?;
                work.visit()?;
                declaring.push(identity);
                Ok(fsl_semantics::check::ClauseConstraint {
                    constraint,
                    context: node,
                    operation,
                })
            },
        )?;
        Ok(BareClauseConstraints {
            constraints,
            declaring,
        })
    }

    /// Read complete operation fairness facts under the caller's bounded
    /// execution and storage owners. Kernel Stops remain typed in the
    /// existing refusal's `Stopped` variant.
    #[implements("FR-940-AC-74", "FR-1051-AC-43")]
    pub fn temporal_clause_constraints_bounded<'a>(
        &'a self,
        declaration: &CheckedNodeId,
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Result<BareClauseConstraints<'a>, BareFairnessRefusal> {
        let mut work = BoundedFairness {
            bounds,
            storage,
            lease: None,
        };
        work.visit()?;
        if self.package().node_kind(declaration)
            != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
        {
            return Err(BareClauseRefusal::from(fault("fairness-clause-is-admitted")).into());
        }
        let term = self
            .package()
            .term(declaration)
            .ok_or_else(|| BareClauseRefusal::from(fault("fairness-clause-is-admitted")))?;
        let mut keys = crate::wire_id::StructuralKeys::default();
        let CheckedTerm::Application { arguments, .. } = term else {
            return Err(BareClauseRefusal::from(fault("fairness-clause-is-admitted")).into());
        };
        let [_, _, _, _, CheckedTerm::Aggregate { members, .. }, _] = arguments.as_slice() else {
            return Err(BareClauseRefusal::from(fault("fairness-clause-is-admitted")).into());
        };
        work.items(members.len())?;
        let mut declaring = Vec::new();
        declaring.try_reserve_exact(members.len())?;
        let constraints = self.read_clause_fairness_with(
            declaration,
            term,
            &mut work,
            false,
            |context, name, identity, constraint, work| {
                let node = keys
                    .key(context, bounds, storage)
                    .map_err(clause_wire)?;
                work.text(name)?;
                let operation = crate::exact::identifier(name, bounds, storage)
                    .map_err(|stop| NativeRowError::stopped(stop, NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::Package,
                        form: "temporal_clause_constraints",
                    }))?
                    .ok_or_else(|| BareClauseRefusal::from(fault("fairness-operation-name-is-admitted")))?;
                work.visit()?;
                declaring.push(identity);
                Ok(fsl_semantics::check::ClauseConstraint {
                    constraint,
                    context: node,
                    operation,
                })
            },
        )?;
        Ok(BareClauseConstraints {
            constraints,
            declaring,
        })
    }

    fn read_clause_fairness<W: FairnessWork>(
        &self,
        declaration: &CheckedNodeId,
        term: &CheckedTerm,
        work: &mut W,
    ) -> Result<Vec<FairnessConstraint>, W::Error> {
        self.read_clause_fairness_with(declaration, term, work, true, |_, _, _, constraint, _| {
            Ok(constraint)
        })
    }

    #[implements("FR-212-AC-3", "FR-940-AC-74")]
    fn read_clause_fairness_with<'a, W: FairnessWork, T>(
        &'a self,
        declaration: &CheckedNodeId,
        term: &CheckedTerm,
        work: &mut W,
        allow_protocol: bool,
        mut retain: impl FnMut(
            &CheckedNodeId,
            &str,
            &'a EffectiveId,
            FairnessConstraint,
            &mut W,
        ) -> Result<T, W::Error>,
    ) -> Result<Vec<T>, W::Error> {
        let malformed = || BareClauseRefusal::from(fault("fairness-member-is-admitted"));
        let CheckedTerm::Application { arguments, .. } = term else {
            return Err(malformed().into());
        };
        let [_, _, _, _, CheckedTerm::Aggregate { members, .. }, _] = arguments.as_slice() else {
            return Err(malformed().into());
        };
        self.read_fairness_members(
            declaration,
            members,
            work,
            allow_protocol,
            |node, _, name, owner, constraint, work| retain(node, name, owner, constraint, work),
        )
    }

    /// Resolve both clause members and quantifier tails through the admitted
    /// structural declaration and its joined exact object identity.
    #[implements("FR-212-AC-3", "FR-940-AC-74", "FR-940-AC-82")]
    pub(crate) fn read_fairness_members<'a, W: FairnessWork, T, E>(
        &'a self,
        declaration: &CheckedNodeId,
        members: &[CheckedTerm],
        work: &mut W,
        allow_protocol: bool,
        mut retain: impl FnMut(
            &CheckedNodeId,
            &str,
            &str,
            &'a EffectiveId,
            FairnessConstraint,
            &mut W,
        ) -> Result<T, E>,
    ) -> Result<Vec<T>, E>
    where
        E: From<BareClauseRefusal> + From<W::Error>,
    {
        let malformed = || BareClauseRefusal::from(fault("fairness-member-is-admitted"));
        let (_, identities) = self.witness().map_err(BareClauseRefusal::from)?;
        work.items(members.len())?;
        let mut fairness = Vec::with_capacity(members.len());
        for member in members {
            work.visit()?;
            let CheckedTerm::Reference { target } = member else {
                return Err(malformed().into());
            };
            work.inspect(target)?;
            let Some(CheckedTerm::Application { operation, .. }) = self.package().term(target)
            else {
                return Err(malformed().into());
            };
            let read = operation.read().map_err(|_| malformed())?;
            let Some(CheckedOperationMember::Fairness {
                fairness_kind,
                granularity,
                target,
            }) = read.member
            else {
                return Err(malformed().into());
            };
            let CheckedFairnessTarget::Operation {
                declaration: context,
                name,
            } = target
            else {
                if allow_protocol {
                    continue;
                }
                work.node(declaration)?;
                return Err(BareClauseRefusal::Pending {
                    fact: "fairness-target",
                    node: declaration.clone(),
                }
                .into());
            };
            work.inspect(context)?;
            let structural = self
                .package()
                .structural_key(context)
                .ok_or_else(malformed)?;
            let mut declaring = None;
            for row in identities.declaration_rows() {
                work.visit()?;
                work.inspect(structural)?;
                if row.structural_node == *structural {
                    let SelectedExactIdentity::Object(owner) = &row.exact_identity else {
                        return Err(malformed().into());
                    };
                    declaring = Some((owner, row.selected_document.as_ref()));
                    break;
                }
            }
            let (declaring, document) = declaring.ok_or_else(malformed)?;
            work.effective(declaring)?;
            work.text(name)?;
            let constraint = FairnessConstraint::new(
                match fairness_kind {
                    CheckedFairnessKind::Weak => FairnessKind::Weak,
                    CheckedFairnessKind::Strong => FairnessKind::Strong,
                },
                FairnessOperation::new(declaring.clone(), name.to_string()),
                match granularity {
                    CheckedFairnessGranularity::Whole => FairnessGranularity::Whole,
                    CheckedFairnessGranularity::Each => FairnessGranularity::Each,
                },
            );
            fairness.push(retain(
                structural, document, name, declaring, constraint, work,
            )?);
        }
        Ok(fairness)
    }

    #[implements("FR-212-AC-3", "FR-940-AC-74")]
    fn read_clause_protocol_fairness<W: FairnessWork>(
        &self,
        declaration: &CheckedNodeId,
        term: &CheckedTerm,
        span: fsl_foundation::Span,
        work: &mut W,
    ) -> Result<ClauseProtocolFairness, W::Error> {
        use filament_checked::model::protocol::CheckedProtocolTarget;
        use fsl_semantics::check::PackageFairnessMember;

        let malformed = || BareClauseRefusal::from(fault("fairness-member-is-admitted"));
        let CheckedTerm::Application { arguments, .. } = term else {
            return Err(malformed().into());
        };
        let [_, _, _, _, CheckedTerm::Aggregate { members, .. }, _] = arguments.as_slice() else {
            return Err(malformed().into());
        };
        work.items(members.len())?;
        let mut protocols = Vec::new();
        let mut order = Vec::new();
        let mut pending_protocols = Vec::new();
        let mut protocol_targets = BTreeSet::new();
        let mut operations = 0;
        for (source, member) in members.iter().enumerate() {
            work.visit()?;
            let CheckedTerm::Reference { target } = member else {
                return Err(malformed().into());
            };
            let Some(CheckedTerm::Application { operation, .. }) = self.package().term(target)
            else {
                return Err(malformed().into());
            };
            let read = operation.read().map_err(|_| malformed())?;
            let Some(CheckedOperationMember::Fairness {
                fairness_kind,
                granularity,
                target,
            }) = read.member
            else {
                return Err(malformed().into());
            };
            match target {
                CheckedFairnessTarget::Operation { .. } => {
                    order.push(PackageFairnessMember::Operation(operations));
                    operations += 1;
                }
                CheckedFairnessTarget::ParallelBranch { parallel, branch } => {
                    work.node(parallel)?;
                    work.text(branch)?;
                    protocol_targets.insert(parallel.clone());
                    let index = pending_protocols.len();
                    pending_protocols.push((target, fairness_kind, granularity));
                    order.push(PackageFairnessMember::Protocol {
                        member: index,
                        source,
                    });
                }
                target @ (CheckedFairnessTarget::ProtocolRoot { .. }
                | CheckedFairnessTarget::AttemptNode { .. }
                | CheckedFairnessTarget::CompensationTemplate { .. }) => {
                    let node = match &target {
                        CheckedFairnessTarget::ProtocolRoot { node }
                        | CheckedFairnessTarget::AttemptNode { node }
                        | CheckedFairnessTarget::CompensationTemplate { node } => node,
                        _ => return Err(malformed().into()),
                    };
                    work.node(node)?;
                    protocol_targets.insert(node.clone());
                    let index = pending_protocols.len();
                    pending_protocols.push((target, fairness_kind, granularity));
                    order.push(PackageFairnessMember::Protocol {
                        member: index,
                        source,
                    });
                }
                _ => {
                    work.node(declaration)?;
                    return Err(BareClauseRefusal::Pending {
                        fact: "fairness-target",
                        node: declaration.clone(),
                    }
                    .into());
                }
            }
        }
        if !pending_protocols.is_empty() {
            let owners = self.protocol_fairness_owners(&protocol_targets, work)?;
            for (target, fairness_kind, granularity) in pending_protocols {
                let target_node = match &target {
                    CheckedFairnessTarget::ProtocolRoot { node }
                    | CheckedFairnessTarget::AttemptNode { node }
                    | CheckedFairnessTarget::CompensationTemplate { node } => node,
                    CheckedFairnessTarget::ParallelBranch { parallel, .. } => parallel,
                    _ => return Err(malformed().into()),
                };
                let resolved = owners.get(target_node).ok_or_else(malformed)?;
                let checked_target = match (resolved, &target) {
                    (
                        ProtocolFairnessOwner::Root { .. },
                        CheckedFairnessTarget::ProtocolRoot { .. },
                    ) => CheckedProtocolTarget::Root,
                    (
                        ProtocolFairnessOwner::Attempt { id, .. },
                        CheckedFairnessTarget::AttemptNode { .. },
                    ) => CheckedProtocolTarget::AttemptNode { node: *id },
                    (
                        ProtocolFairnessOwner::Branch { id, labels, .. },
                        CheckedFairnessTarget::ParallelBranch { branch, .. },
                    ) if labels.contains(branch.as_ref()) => CheckedProtocolTarget::Branch {
                        parallel: *id,
                        branch: branch.to_string(),
                    },
                    (
                        ProtocolFairnessOwner::Compensation { index, .. },
                        CheckedFairnessTarget::CompensationTemplate { .. },
                    ) => CheckedProtocolTarget::CompensationTemplate { index: *index },
                    _ => return Err(malformed().into()),
                };
                protocols.push((
                    fsl_semantics::check::package_protocol_fairness(
                        resolved.protocol().to_owned(),
                        checked_target,
                        match fairness_kind {
                            CheckedFairnessKind::Weak => FairnessKind::Weak,
                            CheckedFairnessKind::Strong => FairnessKind::Strong,
                        },
                        match granularity {
                            CheckedFairnessGranularity::Whole => FairnessGranularity::Whole,
                            CheckedFairnessGranularity::Each => FairnessGranularity::Each,
                        },
                    ),
                    span,
                ));
            }
        }
        Ok((protocols, order))
    }

    #[implements("FR-212-AC-3", "FR-940-AC-74")]
    fn protocol_fairness_owners<W: FairnessWork>(
        &self,
        targets: &BTreeSet<CheckedNodeId>,
        work: &mut W,
    ) -> Result<BTreeMap<CheckedNodeId, ProtocolFairnessOwner>, W::Error> {
        use crate::protocol_view::{protocol_execution_view, ControlBody};

        let package = self.package();
        let nodes = &package.resolved_graph().nodes;
        let complexity = nodes.len().max(package.source_map().len());
        let view_work = complexity.saturating_mul(complexity);
        work.items(targets.len())?;
        let mut found = BTreeMap::new();
        for node in nodes {
            work.visit()?;
            work.node(&node.node_id)?;
            if package.node_kind(&node.node_id)
                != Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolClause))
            {
                continue;
            }
            // The package view indexes the package and derives declaration
            // ordinals by matching controls to source-map rows. Charge the
            // quadratic upper bound before that traversal so rejected work
            // never starts without its existing native allowance.
            for _ in 0..view_work {
                work.visit()?;
            }
            let view = protocol_execution_view(package, &node.node_id)
                .map_err(|_| BareClauseRefusal::from(fault("fairness-member-is-admitted")))?;
            if targets.contains(&node.node_id) {
                work.node(&node.node_id)?;
                work.text(&view.name)?;
                if found
                    .insert(
                        node.node_id.clone(),
                        ProtocolFairnessOwner::Root {
                            protocol: view.name.clone(),
                        },
                    )
                    .is_some()
                {
                    return Err(
                        BareClauseRefusal::from(fault("fairness-member-is-admitted")).into(),
                    );
                }
            }
            for control in &view.controls {
                work.visit()?;
                if targets.contains(&control.node.node_id) {
                    work.text(&view.name)?;
                    work.node(&control.node.node_id)?;
                    let owner = match control.operation {
                        crate::protocol_view::ControlOperation::Attempt => {
                            ProtocolFairnessOwner::Attempt {
                                protocol: view.name.clone(),
                                id: control.id,
                            }
                        }
                        crate::protocol_view::ControlOperation::Parallel => {
                            let ControlBody::Parallel { branches, .. } = &control.body else {
                                return Err(BareClauseRefusal::from(fault(
                                    "fairness-member-is-admitted",
                                ))
                                .into());
                            };
                            let mut labels = BTreeSet::new();
                            work.items(branches.len())?;
                            for (label, _) in branches {
                                work.visit()?;
                                work.text(label)?;
                                if !labels.insert((*label).to_owned()) {
                                    return Err(BareClauseRefusal::from(fault(
                                        "fairness-member-is-admitted",
                                    ))
                                    .into());
                                }
                            }
                            ProtocolFairnessOwner::Branch {
                                protocol: view.name.clone(),
                                id: control.id,
                                labels,
                            }
                        }
                        _ => {
                            return Err(BareClauseRefusal::from(fault(
                                "fairness-member-is-admitted",
                            ))
                            .into())
                        }
                    };
                    if found.insert(control.node.node_id.clone(), owner).is_some() {
                        return Err(
                            BareClauseRefusal::from(fault("fairness-member-is-admitted")).into(),
                        );
                    }
                }
            }
            work.items(view.protocol.compensations().len())?;
            for _ in view.protocol.compensations() {
                for _ in package.source_map() {
                    work.visit()?;
                }
            }
            let declarations = crate::protocol_view::compensation_declarations(package, &view)
                .map_err(|_| BareClauseRefusal::from(fault("fairness-member-is-admitted")))?;
            for (index, node) in declarations.into_iter().enumerate() {
                let compensation = &node.node_id;
                if targets.contains(compensation) {
                    work.node(compensation)?;
                    work.text(&view.name)?;
                    if found
                        .insert(
                            compensation.clone(),
                            ProtocolFairnessOwner::Compensation {
                                protocol: view.name.clone(),
                                index,
                            },
                        )
                        .is_some()
                    {
                        return Err(
                            BareClauseRefusal::from(fault("fairness-member-is-admitted")).into(),
                        );
                    }
                }
            }
        }
        if targets.iter().any(|target| !found.contains_key(target)) {
            return Err(BareClauseRefusal::from(fault("fairness-member-is-admitted")).into());
        }
        Ok(found)
    }

    /// The `holds` condition at use `position` of the `formula_graph()` of
    /// the temporal clause whose node key is `clause`, projected over the
    /// clause binders it reads. Charges nothing.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`]: a witness refusal, `MissingNode` for a key
    /// the package holds no node for, `MalformedNode` for a node that is no
    /// readable temporal clause or a position that is no `holds` use, or the
    /// first unsupported projection.
    pub fn project_holds(
        &self,
        clause: &NodeKey,
        position: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareClauseTerm, BareSelectionFailure> {
        self.project_clause_term(clause, ClauseTerm::Holds(position), false, bounds, storage)?
            .ok_or_else(|| SlotSelectionFailure::MalformedNode(clause.clone()).into())
    }

    /// [`Self::project_holds`] read to print the condition (FR-931 "The
    /// lowering input"): printing is not evaluation, so the walk reads names
    /// and term structure from the package alone and a node whose exact type
    /// the identity rows do not select is typed by its own declaration node.
    /// The package world is neither built nor consulted.
    ///
    /// # Errors
    ///
    /// As [`Self::project_holds`], less every refusal that is a missing
    /// identity row.
    pub fn project_holds_for_print(
        &self,
        clause: &NodeKey,
        position: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareClauseTerm, BareSelectionFailure> {
        self.project_clause_term(clause, ClauseTerm::Holds(position), true, bounds, storage)?
            .ok_or_else(|| SlotSelectionFailure::MalformedNode(clause.clone()).into())
    }

    /// The `when` guard of the `on each` activation of the temporal clause
    /// whose node key is `clause`, projected over `over` and the trigger
    /// binder; `None` for a clause whose activation writes no guard.
    ///
    /// # Errors
    ///
    /// As [`Self::project_holds`].
    pub fn project_guard(
        &self,
        clause: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<BareClauseTerm>, BareSelectionFailure> {
        self.project_clause_term(clause, ClauseTerm::Guard, false, bounds, storage)
    }

    /// The initializer of capture `index` in the temporal clause `clause`,
    /// projected over its `over`, trigger and earlier capture binders.
    pub fn project_capture(
        &self,
        clause: &NodeKey,
        index: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareClauseTerm, BareSelectionFailure> {
        self.project_clause_term(clause, ClauseTerm::Capture(index), false, bounds, storage)?
            .ok_or_else(|| SlotSelectionFailure::MalformedNode(clause.clone()).into())
    }

    /// Project this actual claim's condition at its raw formula use position.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn project_holds_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position: usize,
        budget: &mut NativeJoinBudget,
    ) -> Result<BareClauseTerm, BareUseProjectionRefusal> {
        self.project_clause_term_for_use(claim, ClauseTerm::Holds(position), budget)?
            .ok_or_else(|| {
                BareUseProjectionRefusal::Selection(
                    SlotSelectionFailure::MalformedNode(claim.node().clone()).into(),
                )
            })
    }

    /// Project the guard of one actual claim, preserving absent guards.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn project_guard_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        budget: &mut NativeJoinBudget,
    ) -> Result<Option<BareClauseTerm>, BareUseProjectionRefusal> {
        self.project_clause_term_for_use(claim, ClauseTerm::Guard, budget)
    }

    /// Project the source-order capture of one actual claim.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn project_capture_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        index: usize,
        budget: &mut NativeJoinBudget,
    ) -> Result<BareClauseTerm, BareUseProjectionRefusal> {
        self.project_clause_term_for_use(claim, ClauseTerm::Capture(index), budget)?
            .ok_or_else(|| {
                BareUseProjectionRefusal::Selection(
                    SlotSelectionFailure::MalformedNode(claim.node().clone()).into(),
                )
            })
    }

    #[implements("FR-531-AC-65", "FR-531-AC-69")]
    fn temporal_use_root(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        slot: filament_contract_model::CheckedUseLocationSlot,
        owner: &NativeJoinBudget,
    ) -> Result<
        filament_contract_model::CheckedUseLocationRoot,
        crate::occurrence_source::UseSourceRefusal,
    > {
        use crate::occurrence_source::OccurrenceSourceRefusal;
        if claim.origin().role().as_str() != "claim" {
            return Err(OccurrenceSourceRefusal::UnknownOccurrence.into());
        }
        let mut ledger =
            NativeLedger::of(owner).map_err(crate::row_ledger::stopped("temporal_use_root"))?;
        let budget = &mut ledger;
        let locus = native_row::start(budget, "temporal_use_root")?;
        let declaration =
            match self.temporal_clause_node(claim.node(), owner.bounds(), owner.storage()) {
                Ok(declaration) => declaration,
                Err(BareClauseRefusal::Stopped(stop)) => {
                    return Err(crate::row_ledger::stopped("temporal_use_root")(stop).into());
                }
                Err(_) => return Err(OccurrenceSourceRefusal::UnknownNode.into()),
            };
        let mut authentic = false;
        for row in self.package().temporal_clause_names().into_iter().flatten() {
            native_row::work(budget, locus, 1)?;
            if row.declaration == *declaration && row.occurrence == claim.origin().ordinal() {
                authentic = true;
                break;
            }
        }
        if !authentic {
            return Err(OccurrenceSourceRefusal::UnknownOccurrence.into());
        }
        native_row::node(budget, locus, declaration)?;
        Ok(filament_contract_model::CheckedUseLocationRoot {
            declaration: declaration.clone(),
            occurrence: claim.origin().ordinal(),
            slot,
        })
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[implements("FR-531-AC-76")]
    fn project_clause_term_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        term: ClauseTerm,
        budget: &mut NativeJoinBudget,
    ) -> Result<Option<BareClauseTerm>, BareUseProjectionRefusal> {
        use filament_contract_model::CheckedUseLocationSlot as Slot;
        let slot = match term {
            ClauseTerm::Holds(position) => Slot::Holds {
                formula_ordinal: u64::try_from(position).map_err(|_| {
                    crate::occurrence_source::UseSourceRefusal::Source(
                        crate::occurrence_source::OccurrenceSourceRefusal::UnknownOccurrence,
                    )
                })?,
            },
            ClauseTerm::Guard => Slot::ActivationGuard,
            ClauseTerm::Capture(index) => Slot::Capture {
                index: u64::try_from(index).map_err(|_| {
                    crate::occurrence_source::UseSourceRefusal::Source(
                        crate::occurrence_source::OccurrenceSourceRefusal::UnknownOccurrence,
                    )
                })?,
            },
            ClauseTerm::Aggregate(slot) => slot,
        };
        let root = self.temporal_use_root(claim, slot, budget)?;
        let bounds = budget.bounds().clone();
        let storage = budget.storage().clone();
        let Some(mut projected) =
            self.project_clause_term_inner(claim.node(), term, false, false, &bounds, &storage)?
        else {
            return Ok(None);
        };
        projected
            .projection
            .pair_use(self.package(), &root, &bounds, &storage)?;
        Ok(Some(projected))
    }

    #[ix_trace_rs::string_edge]
    fn project_clause_term(
        &self,
        clause: &NodeKey,
        term: ClauseTerm,
        print: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<BareClauseTerm>, BareSelectionFailure> {
        self.project_clause_term_inner(clause, term, print, true, bounds, storage)
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-531-AC-65")]
    #[implements("FR-531-AC-76")]
    fn project_clause_term_inner(
        &self,
        clause: &NodeKey,
        term: ClauseTerm,
        print: bool,
        locate: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<BareClauseTerm>, BareSelectionFailure> {
        let package = self.package();
        let (_supply, identities) = self.witness()?;
        let graph = wire_graph(package, bounds, storage).map_err(BareSelectionFailure::wire(
            "bare-package-has-structural-keys",
        ))?;
        let nodes: BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let mut clause_id = None;
        for id in nodes.keys() {
            let key = graph
                .key(id, bounds, storage)
                .map_err(BareSelectionFailure::wire(
                    "bare-package-has-structural-keys",
                ))?;
            if key == *clause {
                clause_id = Some(*id);
                break;
            }
        }
        let clause_id =
            clause_id.ok_or_else(|| SlotSelectionFailure::MissingNode(clause.clone()))?;
        let malformed =
            || BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(clause.clone()));
        let subject = temporal_subject(package, clause_id, bounds, storage)
            .map_err(BareSelectionFailure::stopped("bare-clause-subject"))?
            .map_err(|_| malformed())?;
        let (trigger, guard) = match subject.activation() {
            ActivationArgument::Origin => (None, None),
            ActivationArgument::Each { trigger, guard } => (Some(trigger), guard.as_ref()),
        };
        let clause_index = if locate {
            Some(
                declaration_index(
                    package,
                    clause_id,
                    filament_contract_model::TemporalForm::TemporalClause.as_wire(),
                )
                .map_err(|_| fault("original-clause-declaration-index-fits"))?
                .ok_or_else(malformed)?,
            )
        } else {
            None
        };
        let guard_term = matches!(term, ClauseTerm::Guard);
        let capture_index = match term {
            ClauseTerm::Capture(index) => Some(index),
            _ => None,
        };
        let (root, site) = match term {
            ClauseTerm::Holds(position) => {
                let graph_uses = subject.formula_graph();
                let entry = graph_uses.get(position).ok_or_else(malformed)?;
                if entry.kind() != Some(FormulaOperation::Holds) {
                    return Err(malformed());
                }
                // The source arena numbers each distinct formula node by its
                // first use in pre-order (FR-515 "One evaluator formula").
                let mut distinct: Vec<&CheckedNodeId> = Vec::new();
                for used in graph_uses.iter().take(position + 1) {
                    if !distinct.contains(&used.node) {
                        distinct.push(used.node);
                    }
                }
                let node = distinct
                    .iter()
                    .position(|held| *held == entry.node)
                    .ok_or_else(|| fault("bare-holds-use-is-a-formula-node"))?;
                let earlier = graph_uses
                    .iter()
                    .take(position)
                    .filter(|used| used.kind() == Some(FormulaOperation::Holds))
                    .count();
                let leaf = subject
                    .predicate_leaves()
                    .get(earlier)
                    .ok_or_else(|| fault("bare-holds-use-has-a-predicate-leaf"))?;
                (
                    leaf,
                    clause_index.map(|index| format!("temporal {index} holds {node}")),
                )
            }
            ClauseTerm::Guard => match guard {
                Some(guard) => (
                    guard,
                    clause_index.map(|index| format!("temporal {index} guard")),
                ),
                None => return Ok(None),
            },
            ClauseTerm::Capture(index) => {
                let initializer = subject.captures().get(index).ok_or_else(malformed)?;
                (
                    initializer,
                    clause_index.map(|clause| format!("temporal {clause} capture {index}")),
                )
            }
            ClauseTerm::Aggregate(ref slot) => {
                let (position, component) = aggregate::component(slot).ok_or_else(malformed)?;
                let used = subject
                    .formula_graph()
                    .get(position)
                    .ok_or_else(malformed)?;
                let argument = used.aggregate.ok_or_else(malformed)?;
                let value = match group_member(argument, component) {
                    Some(value) => value,
                    None if component == "filter" => return Ok(None),
                    None => return Err(malformed()),
                };
                if matches!(value, CheckedTerm::Literal { .. }) {
                    let walker = BareWalker::new(
                        package,
                        identities,
                        self.equality_decisions(),
                        self.exact_type_projections(),
                        self.dependency_views(),
                        bounds,
                        storage,
                    )
                    .map_err(BareSelectionFailure::walker(
                        "bare-walker-indexes-the-package",
                    ))?
                    .with_populations(self);
                    return Ok(Some(BareClauseTerm {
                        projection: walker
                            .project_inline_literal(used.node, value)
                            .map_err(walk_failure)?,
                        binders: Vec::new(),
                        names: Vec::new(),
                    }));
                }
                let CheckedTerm::Reference { target } = value else {
                    return Err(malformed());
                };
                (target, None)
            }
        };
        // The term's free binders: the `value`/`parameter` nodes its
        // dependency closure reaches, less those it introduces itself
        // (FR-390 rule 3).
        let mut found: BTreeSet<&CheckedNodeId> = BTreeSet::new();
        let lookup = |id: &CheckedNodeId| nodes.get(id).copied();
        crate::introduced_binders::reach_term(
            &lookup,
            &CheckedTerm::Reference {
                target: root.clone(),
            },
            None,
            &mut |parameter| {
                found.insert(&parameter.node_id);
            },
            bounds,
            storage,
        )
        .map_err(BareSelectionFailure::stopped("bare-term-free-binders"))?;
        let mut keys = Vec::with_capacity(found.len());
        let mut classes = Vec::with_capacity(found.len());
        let mut names = Vec::with_capacity(found.len());
        for id in found {
            let binder = nodes
                .get(id)
                .copied()
                .ok_or_else(|| fault("bare-binder-is-held"))?;
            let name = group_member(&binder.body, "name")
                .and_then(text)
                .ok_or_else(|| fault("bare-binder-has-a-name"))?;
            names.push(name.to_owned());
            let class = if id == subject.over() {
                ClauseBinder::Over
            } else if Some(id) == trigger {
                ClauseBinder::Trigger
            } else {
                let index = subject
                    .capture_names()
                    .iter()
                    .position(|capture| capture == name)
                    .ok_or_else(|| fault("bare-clause-term-reads-only-clause-binders"))?;
                ClauseBinder::Capture(index)
            };
            keys.push(
                graph
                    .key(id, bounds, storage)
                    .map_err(BareSelectionFailure::wire(
                        "bare-package-has-structural-keys",
                    ))?,
            );
            classes.push(class);
        }
        let walker = BareWalker::new(
            package,
            identities,
            self.equality_decisions(),
            self.exact_type_projections(),
            self.dependency_views(),
            bounds,
            storage,
        )
        .map_err(BareSelectionFailure::walker(
            "bare-walker-indexes-the-package",
        ))?
        .with_populations(self);
        let walker = if print { walker.printing() } else { walker };
        let root_key = graph
            .key(root, bounds, storage)
            .map_err(BareSelectionFailure::wire(
                "bare-package-has-structural-keys",
            ))?;
        // The checker numbers a binder an expression introduces after every
        // binder the term is typed over, read or not: `over` and the trigger
        // for the guard, and also each capture for a `holds` condition. The
        // slots given are those the term reads.
        let clause_binders = if guard_term {
            1 + usize::from(trigger.is_some())
        } else if let Some(index) = capture_index {
            1 + usize::from(trigger.is_some()) + index
        } else {
            1 + usize::from(trigger.is_some()) + subject.capture_names().len()
        };
        let projection = match site {
            Some(site) => walker.project_term_at(
                &root_key,
                &keys,
                clause_binders.saturating_sub(keys.len()),
                filament_semantic_value::location::ExpressionOwner::TypeDeclaration { name: site },
            ),
            None => walker.project_term_at_unlocated(
                &root_key,
                &keys,
                clause_binders.saturating_sub(keys.len()),
            ),
        }
        .map_err(walk_failure)?;
        if !print {
            let world = self.world(bounds, storage)?;
            if projection
                .has_unrepresented_types(world.types(), bounds, storage)
                .map_err(BareSelectionFailure::stopped("bare-type-representation"))?
            {
                return Err(BareSelectionFailure::Unsupported(Box::new(
                    UnsupportedView::missing_type(package.name(), root_key),
                )));
            }
        }
        let binders = keys
            .iter()
            .zip(classes)
            .map(|(key, class)| {
                projection
                    .local_slot(key)
                    .map(|slot| (slot, class))
                    .ok_or_else(|| fault("bare-clause-binder-has-a-local-slot"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Some(BareClauseTerm {
            projection,
            binders,
            names,
        }))
    }
}

/// The operation an operation frame node is the frame of: the effective
/// identity of the declaring object type and the operation's name, read from
/// the `state`/`operation_anchor` node that binds the frame (FR-342), its
/// `context` resolved through the identity rows (FR-531).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BareFrameOperation {
    /// The declaring object type's effective identity.
    pub declaring: filament_exact::EffectiveId,
    /// The operation's declared name.
    pub operation: String,
}

impl<'p> BarePackage<'p> {
    /// The declaring type and operation selected by a protocol attempt's
    /// admitted `operation_anchor` node (FR-531/FR-940).
    #[ix_trace_rs::string_edge]
    #[implements("FR-940-AC-77")]
    pub fn protocol_operation(
        &self,
        anchor_id: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareFrameOperation, BareSelectionFailure> {
        let package = self.package();
        self.witness()?;
        let nodes = &package.resolved_graph().nodes;
        let malformed = || fault("protocol-operation-anchor-is-admitted");
        let form = "protocol-operation-anchor-is-admitted";
        let graph =
            wire_graph(package, bounds, storage).map_err(BareSelectionFailure::wire(form))?;
        let anchor_key = graph
            .key(anchor_id, bounds, storage)
            .map_err(BareSelectionFailure::wire(form))?;
        let mut anchor = None;
        for node in nodes {
            if package.node_kind(&node.node_id)
                != Some(CheckedNodeKind::State(StateForm::OperationAnchor))
            {
                continue;
            }
            match graph.key(&node.node_id, bounds, storage) {
                Ok(key) if key == anchor_key => {
                    anchor = Some(node);
                    break;
                }
                Ok(_) => {}
                Err(fsl_package_base::wire_id::WireIdError::Stopped(stop)) => {
                    return Err(BareSelectionFailure::stopped(form)(stop));
                }
                Err(_) => {}
            }
        }
        let anchor = anchor.ok_or_else(malformed)?;
        let context = anchor_member(&anchor.body, "context")
            .and_then(crate::protocol_view::reference)
            .ok_or_else(malformed)?;
        let operation = anchor_member(&anchor.body, "operation")
            .and_then(text)
            .ok_or_else(malformed)?;
        let declaring = self.protocol_role_model(context, bounds, storage)?;
        Ok(BareFrameOperation {
            declaring,
            operation: operation.to_owned(),
        })
    }

    /// The exact object type selected by one protocol role's model node
    /// (FR-531 static-role selection).
    #[implements("FR-940-AC-77")]
    pub fn protocol_role_model(
        &self,
        model: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<EffectiveId, BareSelectionFailure> {
        let (_supply, identities) = self.witness()?;
        if let Some(identity) = identities
            .declaration_rows()
            .find(|row| row.structural_node == *model)
            .and_then(|row| match &row.exact_identity {
                filament_contract_model::SelectedExactIdentity::Object(identity) => {
                    Some(identity.clone())
                }
                _ => None,
            })
        {
            return Ok(identity);
        }
        self.source_object_effective_ids(bounds, storage)
            .map_err(source_model_fault(
                "source-object-rows-have-declaring-unit-identities",
            ))?
            .get(model)
            .cloned()
            .ok_or_else(|| fault("protocol-role-model-is-selected"))
    }

    /// The operation whose frame node key is `frame` (FR-940 "Package forms
    /// of the source-checked evaluators": the frame body read from the
    /// admitted checked nodes). Charges nothing.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`]: a witness refusal, `MissingNode` for a key
    /// no `state`/`frame` node of the package has, `MalformedNode` for a
    /// frame no anchor binds or an anchor whose context has no object
    /// identity row.
    #[ix_trace_rs::string_edge]
    #[implements("FR-940-AC-77")]
    pub fn frame_operation(
        &self,
        frame: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareFrameOperation, BareSelectionFailure> {
        let package = self.package();
        self.witness()?;
        let graph = wire_graph(package, bounds, storage).map_err(BareSelectionFailure::wire(
            "bare-package-has-structural-keys",
        ))?;
        let nodes = &package.resolved_graph().nodes;
        let mut frame_id = None;
        for node in nodes {
            if package.node_kind(&node.node_id) != Some(CheckedNodeKind::State(StateForm::Frame)) {
                continue;
            }
            let key =
                graph
                    .key(&node.node_id, bounds, storage)
                    .map_err(BareSelectionFailure::wire(
                        "bare-package-has-structural-keys",
                    ))?;
            if key == *frame {
                frame_id = Some(&node.node_id);
                break;
            }
        }
        let frame_id = frame_id.ok_or_else(|| SlotSelectionFailure::MissingNode(frame.clone()))?;
        let malformed =
            || BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(frame.clone()));
        let anchor = nodes
            .iter()
            .filter(|node| {
                package.node_kind(&node.node_id)
                    == Some(CheckedNodeKind::State(StateForm::OperationAnchor))
            })
            .find(|node| {
                anchor_member(&node.body, "frame").and_then(crate::protocol_view::reference)
                    == Some(frame_id)
            })
            .ok_or_else(malformed)?;
        let context = anchor_member(&anchor.body, "context")
            .and_then(crate::protocol_view::reference)
            .ok_or_else(malformed)?;
        let operation = anchor_member(&anchor.body, "operation")
            .and_then(text)
            .ok_or_else(malformed)?;
        let declaring = self.protocol_role_model(context, bounds, storage)?;
        Ok(BareFrameOperation {
            declaring,
            operation: operation.to_owned(),
        })
    }
}

/// One `state`/`state_clause` declaration as a model check reads it (FR-107,
/// FR-940): its name from its `claim_names` row (FSpec FR-322), its node, the
/// object type its `self` parameter is over, the operation its anchor names
/// and the observation its kind reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BareStateClauseDeclaration {
    /// The declared name, from the declaration's `claim_names` row.
    pub name: String,
    /// The clause node's key.
    pub identity: NodeKey,
    /// The declaration's `claim` occurrence of the node, from its row.
    pub claim: filament_exact::Origin,
    /// The object type the clause constrains: its `self` parameter's type.
    pub context: filament_exact::EffectiveId,
    /// The operation a precondition or postcondition is anchored on; `None`
    /// for an invariant or constraint.
    pub operation: Option<BareFrameOperation>,
    /// The observation the clause's kind reads (FR-104).
    pub observation: filament_checked::model::observation::Observation,
    /// Whether the clause is an `invariant` (and no `constraint`).
    pub invariant: bool,
}

impl BarePackage<'_> {
    /// FR-940: every state clause declaration the package names, one per
    /// `claim_names` row of a `state`/`state_clause` node, in source order
    /// (the order of the rows' `declaration_region`s). Charges nothing.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`]: a witness refusal, or `MalformedNode` for a
    /// clause node whose body, `self` parameter or anchor does not read.
    #[ix_trace_rs::string_edge]
    #[implements("FR-940-AC-77")]
    pub fn state_clause_declarations(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<BareStateClauseDeclaration>, BareSelectionFailure> {
        self.read_state_clause_declarations(None, bounds, storage)
    }

    fn read_state_clause_declarations(
        &self,
        prepared: Option<(
            process::PreparedStateClauseTypes<'_>,
            Vec<clause_inventory::ClauseRow<'_>>,
        )>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<BareStateClauseDeclaration>, BareSelectionFailure> {
        use filament_checked::model::observation::Observation;
        use filament_contract_model::{CheckedOperationMember, StateClauseKind};
        let package = self.package();
        let (_supply, identities) = self.witness()?;
        let (prepared, prepared_rows) = match prepared {
            Some((types, rows)) => (Some(types), Some(rows)),
            None => (None, None),
        };
        let source_objects = match &prepared {
            Some(prepared) => std::borrow::Cow::Borrowed(prepared.source_objects),
            None => std::borrow::Cow::Owned(
                self.source_object_effective_ids(bounds, storage)
                    .map_err(source_model_fault(
                        "source-object-rows-have-declaring-unit-identities",
                    ))?,
            ),
        };
        let graph = match &prepared {
            Some(prepared) => std::borrow::Cow::Borrowed(prepared.graph),
            None => std::borrow::Cow::Owned(wire_graph(package, bounds, storage).map_err(
                BareSelectionFailure::wire("bare-package-has-structural-keys"),
            )?),
        };
        let native = prepared.as_ref().map(|prepared| prepared.native);
        let nodes = native.is_none().then(|| {
            package
                .resolved_graph()
                .nodes
                .iter()
                .map(|node| (&node.node_id, node))
                .collect::<BTreeMap<_, _>>()
        });
        let types = prepared
            .map(|prepared| self.prepared_clause_types(prepared, identities, &source_objects));
        let read_node = |id: &CheckedNodeId| match (native, &types) {
            (Some(native), Some(types)) => native
                .node(package, id)
                .map_err(|error| self.clause_type_failure(types, id, error)),
            _ => Ok(nodes.as_ref().and_then(|nodes| nodes.get(id).copied())),
        };
        let object = |node: &CheckedNodeId| {
            identities
                .declaration_rows()
                .find(|row| row.structural_node == *node)
                .and_then(|row| match &row.exact_identity {
                    filament_contract_model::SelectedExactIdentity::Object(identity) => {
                        Some(identity.clone())
                    }
                    _ => None,
                })
                .or_else(|| source_objects.get(node).cloned())
        };
        let rows = if let Some(rows) = prepared_rows {
            rows
        } else {
            let all = package.claim_names().unwrap_or_default();
            let mut rows = Vec::new();
            for (at, row) in all.iter().enumerate() {
                let Some(node) = read_node(&row.declaration)? else {
                    continue;
                };
                if package.node_kind(&node.node_id)
                    != Some(CheckedNodeKind::State(StateForm::StateClause))
                {
                    continue;
                }
                let path = row
                    .qualified_name
                    .iter()
                    .map(AsRef::as_ref)
                    .collect::<Vec<&str>>()
                    .join("::");
                if crate::analysis_view::own_claim_row(all, &path).is_some_and(|own| {
                    own.declaration == row.declaration && own.occurrence == row.occurrence
                }) {
                    rows.push((at, row));
                }
            }
            rows.sort_by(|(_, left), (_, right)| {
                let left = &left.declaration_region;
                let right = &right.declaration_region;
                (&left.source.authority, &left.source.identity, left.start).cmp(&(
                    &right.source.authority,
                    &right.source.identity,
                    right.start,
                ))
            });
            rows
        };
        let mut declarations = if native.is_some() {
            Vec::new()
        } else {
            Vec::with_capacity(rows.len())
        };
        for (_, row) in rows {
            let copy_text = |value: &str| match (native, &types) {
                (Some(native), Some(types)) => native
                    .text(value)
                    .map_err(|error| self.clause_type_failure(types, &row.declaration, error)),
                _ => Ok(value.to_owned()),
            };
            if let (Some(native), Some(types)) = (native, &types) {
                let additional = native
                    .growth(
                        declarations.len(),
                        declarations.capacity(),
                        std::mem::size_of::<BareStateClauseDeclaration>(),
                    )
                    .map_err(|error| self.clause_type_failure(types, &row.declaration, error))?;
                if additional != 0 {
                    native
                        .allocation(declarations.try_reserve_exact(additional))
                        .map_err(|error| {
                            self.clause_type_failure(types, &row.declaration, error)
                        })?;
                }
            }
            let name = copy_text(&row.name)?;
            let node =
                read_node(&row.declaration)?.ok_or_else(|| fault("bare-claim-row-names-a-node"))?;
            let key =
                if let (Some(native), Some(types)) = (native, &types) {
                    native
                        .key(&graph, &node.node_id)
                        .map_err(|error| self.clause_type_failure(types, &node.node_id, error))?
                } else {
                    graph.key(&node.node_id, bounds, storage).map_err(
                        BareSelectionFailure::wire("bare-package-has-structural-keys"),
                    )?
                };
            let malformed =
                || BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(key.clone()));
            let CheckedTerm::Application {
                operation,
                arguments,
                ..
            } = &node.body
            else {
                return Err(malformed());
            };
            let read = operation.read().map_err(|_| malformed())?;
            let Some(CheckedOperationMember::StateClause { clause: kind, .. }) = read.member else {
                return Err(malformed());
            };
            let observation = match kind {
                StateClauseKind::Invariant | StateClauseKind::Constraint => Observation::Current,
                StateClauseKind::Precondition => Observation::Pre,
                StateClauseKind::Postcondition => Observation::Post,
            };
            let [CheckedTerm::Aggregate { members, .. }, CheckedTerm::Reference { target: anchor }, _] =
                arguments.as_slice()
            else {
                return Err(malformed());
            };
            let Some(CheckedTerm::Reference { target: receiver }) = members.first() else {
                return Err(malformed());
            };
            // `self` is typed `Reference<T>`; its type projection names `T`.
            let context_type = match &types {
                Some(types) => self.prepared_clause_receiver(types, receiver)?,
                None => {
                    self.protocol_parameter_type_in(receiver, &source_objects, bounds, storage)?
                }
            };
            let filament_exact::ValueType::Reference(context) = &context_type else {
                return Err(malformed());
            };
            let context = match (native, &types) {
                (Some(native), Some(types)) => native
                    .copy_effective(context)
                    .map_err(|error| self.clause_type_failure(types, &row.declaration, error))?,
                _ => context.clone(),
            };
            let anchor = read_node(anchor)?.ok_or_else(malformed)?;
            let operation = if package.node_kind(&anchor.node_id)
                == Some(CheckedNodeKind::State(StateForm::OperationAnchor))
            {
                let target = anchor_member(&anchor.body, "context")
                    .and_then(crate::protocol_view::reference)
                    .ok_or_else(malformed)?;
                let declaring = match &types {
                    Some(types) => self.prepared_clause_process(types, target)?,
                    None => object(target),
                }
                .ok_or_else(malformed)?;
                let operation = anchor_member(&anchor.body, "operation")
                    .and_then(text)
                    .ok_or_else(malformed)?;
                Some(BareFrameOperation {
                    declaring,
                    operation: copy_text(operation)?,
                })
            } else {
                None
            };
            declarations.push(BareStateClauseDeclaration {
                name,
                identity: key,
                claim: crate::exact::origin("claim", row.occurrence.ordinal, bounds, storage)
                    .map_err(BareSelectionFailure::stopped("bare-state-clause-claim"))?,
                context,
                operation,
                observation,
                invariant: matches!(kind, StateClauseKind::Invariant),
            });
        }
        Ok(declarations)
    }
}

/// The binding `name` of a `state`/`operation_anchor` node's body (FR-342):
/// its `context`, `operation` and `frame` members, in wire order.
fn anchor_member<'t>(term: &'t CheckedTerm, name: &str) -> Option<&'t CheckedTerm> {
    let CheckedTerm::OperationAnchorBody(body) = term else {
        return None;
    };
    body.members.iter().find_map(|member| match member {
        CheckedTerm::Binding {
            name: bound, value, ..
        } if &**bound == name => Some(&**value),
        _ => None,
    })
}

/// A `state`/`state_clause` node read for evaluation (FR-940 "Package forms
/// of the source-checked evaluators": the invariant, precondition and
/// postcondition bodies from the admitted checked nodes).
pub struct BareStateClause {
    observation: filament_checked::model::observation::Observation,
    parameters: Vec<(String, usize)>,
    owner_index: usize,
    binders: Vec<NodeKey>,
    projection: ReaderProtocolProjection,
    population_bounds: Option<Vec<(filament_checked::key::DeclarationKey, u64)>>,
}

impl BareStateClause {
    /// The observation the clause's reads take (FR-104): `current` for an
    /// invariant or constraint, `pre` for a precondition, `post` for a
    /// postcondition.
    pub fn observation(&self) -> filament_checked::model::observation::Observation {
        self.observation
    }

    /// The clause's parameters in declaration order, `self` first, each
    /// with the local slot the body reads it through.
    pub fn parameters(&self) -> &[(String, usize)] {
        &self.parameters
    }

    /// The clause body's evaluator nodes.
    pub fn projection(&self) -> &ReaderProtocolProjection {
        &self.projection
    }

    /// The exact claim occurrence's bounds in producer order, present for ordinary clauses.
    pub fn population_bounds(&self) -> Option<&[(filament_checked::key::DeclarationKey, u64)]> {
        self.population_bounds.as_deref()
    }

    /// The state clause's binders in declaration order, with `self` first.
    pub fn binders(&self) -> &[NodeKey] {
        &self.binders
    }

    /// The source-order index used by the reader's state-clause projection.
    pub fn owner_index(&self) -> usize {
        self.owner_index
    }
}

/// One state-clause node selected for projection: the node, its structural
/// key and the clause's declared name.
#[derive(Clone, Copy)]
pub(crate) struct StateClauseSite<'a> {
    pub(crate) node: &'a CheckedSemanticNodeV2,
    pub(crate) key: &'a NodeKey,
    pub(crate) name: &'a str,
}

impl<'p> BarePackage<'p> {
    /// Project a state clause using this package's original world and the
    /// caller's diagnostic admission for every native preparation step.
    #[implements("FR-226-AC-13")]
    pub fn project_state_clause_with(
        &self,
        clause: &NodeKey,
        name: &str,
        world: &crate::BareWorld,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<BareStateClause, BareProtocolPreparationError> {
        if !world.belongs_to(self) {
            return Err(BareProtocolPreparationError::ForeignWorld);
        }
        let (_, identities) = self.witness()?;
        let graph = wire_graph_with(
            self.package(),
            &mut filament_contract_model::CheckedNativeTraversalBudget::new(bounds, storage),
        )?;
        let caller = PreparationCaller::borrowing(bounds, storage);
        let admission = SlotAdmission::Provision(&caller);
        let result = self
            .project_state_clause_using(
                clause,
                name,
                &graph,
                &admission,
                || {
                    BareWalker::new(
                        self.package(),
                        identities,
                        self.equality_decisions(),
                        self.exact_type_projections(),
                        self.dependency_views(),
                        bounds,
                        storage,
                    )
                    .map_err(BareProtocolPreparationError::from)
                },
                |projection, root, _node| {
                    if projection.has_unrepresented_types_with(world.types(), &caller)? {
                        return Err(admission
                            .missing_type(self.package().name(), admission.key_copy(root)?)?);
                    }
                    Ok(())
                },
            )
            .map_err(|original| admission.error(original));
        preparation_finish(&caller, result)
    }

    #[implements("FR-226-AC-13", "FR-940-AC-78")]
    pub(crate) fn project_state_clause_using<'view>(
        &'view self,
        clause: &NodeKey,
        name: &str,
        graph: &crate::wire_id::WireGraph,
        admission: &SlotAdmission<'_>,
        make_walker: impl FnOnce() -> Result<BareWalker<'view>, BareProtocolPreparationError>,
        validate: impl FnMut(
            &mut ReaderProtocolProjection,
            &NodeKey,
            &CheckedNodeId,
        ) -> Result<(), SlotFailure>,
    ) -> Result<BareStateClause, SlotFailure> {
        let (bounds, storage) = admission.exact();
        let package = self.package();
        let mut found = None;
        for node in &package.resolved_graph().nodes {
            admission.work(1)?;
            let key = match admission.provision() {
                Some(caller) => caller.key(graph, &node.node_id)?,
                None => graph.key(&node.node_id, bounds, storage).map_err(
                    BareSelectionFailure::wire("bare-package-has-structural-keys"),
                )?,
            };
            let equal = match admission.provision() {
                Some(caller) => caller.compare_keys(&key, clause)?.is_eq(),
                None => key == *clause,
            };
            if equal {
                found = Some(node);
                break;
            }
        }
        let node = match found {
            Some(node) => node,
            None => {
                return Err(SlotSelectionFailure::MissingNode(admission.key_copy(clause)?).into());
            }
        };
        self.project_state_clause_node_using(
            StateClauseSite {
                node,
                key: clause,
                name,
            },
            graph,
            admission,
            None,
            || {
                let walker = admission
                    .map_projection_result(make_walker())?
                    .with_populations(self);
                Ok(
                    move |root: &NodeKey, keys: &[NodeKey], owner| match admission.provision() {
                        Some(caller) => admission.map_projection_result(
                            walker.project_term_with(root, keys, 0, owner, caller),
                        ),
                        None => walker
                            .project_term(root, keys, owner)
                            .map_err(|original| SlotFailure::Selection(walk_failure(original))),
                    },
                )
            },
            validate,
        )
    }

    fn project_state_clause_node_using<P>(
        &self,
        site: StateClauseSite<'_>,
        graph: &crate::wire_id::WireGraph,
        admission: &SlotAdmission<'_>,
        selected_claim: Option<(&filament_contract_model::CheckedOccurrence, usize)>,
        prepare_project: impl FnOnce() -> Result<P, SlotFailure>,
        mut validate: impl FnMut(
            &mut ReaderProtocolProjection,
            &NodeKey,
            &CheckedNodeId,
        ) -> Result<(), SlotFailure>,
    ) -> Result<BareStateClause, SlotFailure>
    where
        P: FnOnce(
            &NodeKey,
            &[NodeKey],
            filament_semantic_value::location::ExpressionOwner,
        ) -> Result<ReaderProtocolProjection, SlotFailure>,
    {
        use filament_checked::model::observation::Observation;
        use filament_contract_model::StateClauseKind;
        let StateClauseSite {
            node,
            key: clause,
            name,
        } = site;
        let (bounds, storage) = admission.exact();
        let package = self.package();
        let malformed = || -> SlotFailure {
            match admission.key_copy(clause) {
                Ok(key) => SlotSelectionFailure::MalformedNode(key).into(),
                Err(original) => original,
            }
        };
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = &node.body
        else {
            return Err(malformed());
        };
        let read = operation.read().map_err(|_| malformed())?;
        let Some(CheckedOperationMember::StateClause { clause: kind, .. }) = read.member else {
            return Err(malformed());
        };
        let observation = match kind {
            StateClauseKind::Invariant | StateClauseKind::Constraint => Observation::Current,
            StateClauseKind::Precondition => Observation::Pre,
            StateClauseKind::Postcondition => Observation::Post,
        };
        let [CheckedTerm::Aggregate { members, .. }, _anchor, CheckedTerm::Reference { target: body }] =
            arguments.as_slice()
        else {
            return Err(malformed());
        };
        let mut keys = Vec::new();
        let mut names = Vec::new();
        for member in members {
            let CheckedTerm::Reference { target } = member else {
                return Err(malformed());
            };
            let parameter = admission.lookup(package, target)?.ok_or_else(malformed)?;
            let Some(parameter_name) = admission.group(&parameter.body, "name")?.and_then(text)
            else {
                return Err(fault("bare-binder-has-a-name").into());
            };
            let copied = admission.text(parameter_name)?;
            admission.push(&mut names, copied)?;
            let key = match admission.provision() {
                Some(caller) => caller.key(graph, target)?,
                None => graph
                    .key(target, bounds, storage)
                    .map_err(BareSelectionFailure::wire(
                        "bare-package-has-structural-keys",
                    ))?,
            };
            admission.push(&mut keys, key)?;
        }
        let index = match (selected_claim, admission.provision()) {
            (Some((_, index)), _) => Some(index),
            (None, Some(caller)) => caller.declaration_index(
                package,
                &node.node_id,
                filament_contract_model::StateForm::StateClause.as_wire(),
            )?,
            (None, None) => declaration_index(
                package,
                &node.node_id,
                filament_contract_model::StateForm::StateClause.as_wire(),
            )
            .map_err(|_| fault("original-state-clause-declaration-index-fits"))?,
        }
        .ok_or_else(malformed)?;
        let project = prepare_project()?;
        let root = match admission.provision() {
            Some(caller) => caller.key(graph, body)?,
            None => graph
                .key(body, bounds, storage)
                .map_err(BareSelectionFailure::wire(
                    "bare-package-has-structural-keys",
                ))?,
        };
        let owner = filament_semantic_value::location::ExpressionOwner::StateClause {
            clause: admission.text(name)?,
            index,
        };
        let mut projection = project(&root, &keys, owner)?;
        validate(&mut projection, &root, &node.node_id)?;
        projection.bind_state_dispatch(package, &node.node_id, clause, name, admission)?;
        let mut population_bounds = Vec::new();
        let imported = operation
            .imported_operation_clause()
            .map_err(|_| malformed())?
            .is_some();
        if !imported {
            let mut occurrence = selected_claim.map(|(occurrence, _)| occurrence);
            let claims = if selected_claim.is_none() {
                package.claim_names().unwrap_or_default()
            } else {
                &[]
            };
            for claim in claims {
                admission.work(1)?;
                let same = match admission.provision() {
                    Some(caller) => caller
                        .compare_ids(&claim.declaration, &node.node_id)?
                        .is_eq(),
                    None => claim.declaration == node.node_id,
                };
                if !same
                    || claim.occurrence.role
                        != filament_contract_model::CheckedOccurrenceRole::Claim
                {
                    continue;
                }
                admission.work(name.len())?;
                admission.work(claim.qualified_name.len())?;
                let mut path = claim.qualified_name.iter().map(AsRef::<str>::as_ref);
                let matches = if name.contains("::") {
                    path.eq(name.split("::"))
                } else {
                    path.next_back() == Some(name)
                };
                if matches && occurrence.replace(&claim.occurrence).is_some() {
                    return Err(malformed());
                }
            }
            let occurrence = occurrence.ok_or_else(malformed)?;
            if let Some(data) = package.checked_term_data() {
                admission.work(data.clause_population_bounds.len())?;
            }
            let bounds = package
                .clause_population_bounds(&node.node_id, occurrence)
                .ok_or_else(malformed)?;
            for bound in bounds {
                admission.work(1)?;
                let declaration = filament_checked::key::DeclarationKey {
                    package: admission.text(bound.model)?,
                    node: admission.text(bound.population)?,
                };
                admission.push(&mut population_bounds, (declaration, bound.maximum))?;
            }
        }
        if let Some(caller) = admission.provision() {
            caller.work(1)?;
            caller.storage(8)?;
            projection.bind_prepared_owner(self.owner());
        }
        let mut parameters = Vec::new();
        for (name, key) in names.into_iter().zip(&keys) {
            let slot = match admission.provision() {
                Some(caller) => projection.local_slot_with(key, caller)?,
                None => projection.local_slot(key),
            }
            .ok_or_else(|| fault("bare-clause-binder-has-a-local-slot"))?;
            admission.push(&mut parameters, (name, slot))?;
        }
        Ok(BareStateClause {
            observation,
            parameters,
            owner_index: index,
            binders: keys,
            projection,
            population_bounds: (!imported).then_some(population_bounds),
        })
    }

    /// The state clause whose node key is `clause`, its body projected over
    /// its parameters and located under the state clause site `name`
    /// declares (`ExpressionOwner::StateClause`), its index the clause's
    /// rank among the unit's state clause declarations in source order.
    /// Charges nothing.
    ///
    /// The package names no state clause until FSpec FR-322 `claim_names`
    /// is admitted (QSL-2410), so `name` is the caller's.
    ///
    /// # Errors
    ///
    /// [`BareSelectionFailure`]: a witness refusal, `MissingNode` for a key
    /// the package holds no node for, `MalformedNode` for a node that is no
    /// state clause, or the first unsupported projection.
    #[implements("FR-940-AC-39", "FR-391-AC-7")]
    #[ix_trace_rs::string_edge]
    pub fn project_state_clause(
        &self,
        clause: &NodeKey,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareStateClause, BareSelectionFailure> {
        let world = self.world(bounds, storage)?;
        self.project_state_clause_with_types(clause, name, world.types(), bounds, storage)
    }

    /// Project over the original model system's admitted data declarations.
    /// Structural identities and clause locations remain this package's.
    ///
    /// # Errors
    /// Retains the original witness, clause and unsupported-type refusals.
    #[implements("FR-940-AC-78", "FR-391-AC-7")]
    pub fn project_state_clause_with_types(
        &self,
        clause: &NodeKey,
        name: &str,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BareStateClause, BareSelectionFailure> {
        let package = self.package();
        let (_, identities) = self.witness()?;
        let graph = wire_graph(package, bounds, storage).map_err(BareSelectionFailure::wire(
            "bare-package-has-structural-keys",
        ))?;
        let admission = SlotAdmission::Plain(bounds, storage);
        let result = self.project_state_clause_using(
            clause,
            name,
            &graph,
            &admission,
            || {
                BareWalker::new(
                    package,
                    identities,
                    self.equality_decisions(),
                    self.exact_type_projections(),
                    self.dependency_views(),
                    bounds,
                    storage,
                )
                .map_err(BareProtocolPreparationError::from)
            },
            |projection, root, node| {
                if let Some(row) = package
                    .claim_names()
                    .unwrap_or_default()
                    .iter()
                    .find(|row| {
                        row.declaration == *node
                            && crate::analysis_view::qualified_name_matches(
                                &row.qualified_name
                                    .iter()
                                    .map(AsRef::as_ref)
                                    .collect::<Vec<_>>(),
                                name,
                            )
                    })
                {
                    projection
                        .select_occurrences_within(
                            package.source_map(),
                            &row.declaration_region,
                            bounds,
                            storage,
                        )
                        .map_err(BareSelectionFailure::stopped("bare-state-clause-occurrences"))?;
                }
                if projection
                    .has_unrepresented_types(types, bounds, storage)
                    .map_err(BareSelectionFailure::stopped("bare-type-representation"))?
                {
                    return Err(BareSelectionFailure::Unsupported(Box::new(
                        UnsupportedView::missing_type(package.name(), root.clone()),
                    ))
                    .into());
                }
                Ok(())
            },
        );
        match result {
            Ok(clause) => Ok(clause),
            Err(SlotFailure::Selection(original)) => Err(original),
            Err(SlotFailure::Admission(_)) => {
                unreachable!("ordinary clause preparation has no diagnostic admission owner")
            }
        }
    }
}

/// Why the package form of a temporal clause was not projected (FR-940).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BareClauseRefusal {
    /// The clause is not selected: a witness refusal, a key no temporal
    /// clause has, a node that is no readable clause.
    Selection(BareSelectionFailure),
    /// The clause carries a fact its package form does not read yet; no
    /// form is built without it.
    Pending {
        /// The fact.
        fact: &'static str,
        /// The node that carries it.
        node: CheckedNodeId,
    },
    /// The caller's bounds, cancellation or storage owner stopped the read;
    /// the stop is no finding about the clause.
    Stopped(filament_exact::Stop),
}

/// A structural-key failure of a clause read: a stop stays a stop.
fn clause_wire(error: crate::wire_id::WireIdError) -> BareClauseRefusal {
    match error {
        crate::wire_id::WireIdError::Stopped(stop) => BareClauseRefusal::Stopped(stop),
        _ => fault("bare-package-has-structural-keys").into(),
    }
}

impl From<filament_exact::Stop> for BareClauseRefusal {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<BareSelectionFailure> for BareClauseRefusal {
    fn from(failure: BareSelectionFailure) -> Self {
        Self::Selection(failure)
    }
}

impl<'p> BarePackage<'p> {
    /// FR-940: the node of the temporal clause whose node key is `clause`,
    /// which a refusal of its package form names.
    ///
    /// # Errors
    ///
    /// [`BareClauseRefusal::Selection`] when the package holds no temporal
    /// clause at the key.
    pub fn temporal_clause_node(
        &self,
        clause: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&'p CheckedNodeId, BareClauseRefusal> {
        self.temporal_clause_semantic_node(clause, bounds, storage)
            .map(|node| &node.node_id)
    }

    /// Inspect only the admitted temporal profile law, without rebuilding a
    /// formula or reading its interval provenance. Legacy callers use this
    /// metadata gate to require the original ledger for a timed model class.
    ///
    /// # Errors
    /// Preserves clause selection or malformed admitted-profile refusals.
    #[implements("FSpec-FR-322-AC-666")]
    pub fn temporal_clause_profile(
        &self,
        clause: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<filament_checked::model::temporal::TemporalProfile, BareClauseRefusal> {
        let node = self.temporal_clause_semantic_node(clause, bounds, storage)?;
        let CheckedTerm::Application { operation, .. } = &node.body else {
            return Err(fault("clause-profile-is-admitted").into());
        };
        let operation = operation
            .read()
            .map_err(|_| fault("clause-profile-is-admitted"))?;
        let profile = operation
            .laws
            .iter()
            .find(|law| law.role == filament_contract_model::LawRole::TemporalProfile)
            .and_then(|law| {
                fsl_semantics::check::temporal_profile_from_identity(&law.definition.identity)
            })
            .ok_or_else(|| fault("clause-profile-is-admitted"))?;
        Ok(profile)
    }

    #[ix_trace_rs::string_edge]
    fn temporal_clause_semantic_node(
        &self,
        clause: &NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&'p CheckedSemanticNodeV2, BareClauseRefusal> {
        let package = self.package();
        let graph = wire_graph(package, bounds, storage).map_err(clause_wire)?;
        for node in &package.resolved_graph().nodes {
            if package.node_kind(&node.node_id)
                != Some(CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
            {
                continue;
            }
            let key = graph
                .key(&node.node_id, bounds, storage)
                .map_err(clause_wire)?;
            if key == *clause {
                return Ok(node);
            }
        }
        Err(BareSelectionFailure::from(SlotSelectionFailure::MissingNode(clause.clone())).into())
    }

    /// FR-940: the package form of the temporal clause declared at the
    /// `claim` occurrence `claim` (its node key and occurrence), read from
    /// the package's admitted nodes, source map, name rows and type
    /// projections: its name, span, profile, `over`, trigger
    /// and capture binders, clock role, activation and formula arena. Its
    /// population domains are the caller's: they are read from the
    /// supplied domain packages, which a package does not hold. Charges
    /// nothing.
    ///
    /// # Errors
    ///
    /// [`BareClauseRefusal::Selection`] for a clause the package does not
    /// select; [`BareClauseRefusal::Pending`] for a fact the form does not
    /// read yet: an unsupported fairness target, an unconvertible interval
    /// or a duration-window aggregate.
    #[implements("FR-531-AC-72")]
    pub fn temporal_clause_form(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::check::PackageClauseForm, BareClauseRefusal> {
        self.read_temporal_clause_form(claim, bounds, storage)
    }

    /// Project several authentic naming rows of this owner through one paid
    /// graph index and the same converter used by the legacy clause reader.
    /// Step/timed interval payloads are read as the package run form does;
    /// populations remain the caller's supplied domain facts.
    ///
    /// # Errors
    /// Rejects foreign/copied naming rows, preserves unsupported clause facts,
    /// and retains the original first unpaid native charge without a new meter.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    pub fn temporal_clause_forms_with_budget(
        &self,
        rows: &[&filament_contract_model::TemporalClauseName],
        budget: &mut NativeJoinBudget,
    ) -> Result<Vec<fsl_semantics::check::PackageClauseForm>, BareClauseFormRefusal> {
        self.temporal_clause_forms_for_use(rows, budget)
    }

    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[implements("FSpec-FR-322-AC-663", "FSpec-FR-322-AC-666")]
    fn temporal_clause_forms_for_use(
        &self,
        rows: &[&filament_contract_model::TemporalClauseName],
        owner: &mut NativeJoinBudget,
    ) -> Result<Vec<fsl_semantics::check::PackageClauseForm>, BareClauseFormRefusal> {
        // The ledger stays open while the owner is lent to the interval cursor.
        let (bounds, storage) = (owner.bounds().clone(), owner.storage().clone());
        let mut ledger = NativeLedger::new(&bounds, &storage)
            .map_err(crate::row_ledger::stopped("temporal_clause_forms"))?;
        let budget = &mut ledger;
        let locus = native_row::start(budget, "temporal_clause_forms")?;
        native_row::work(budget, locus, 1)?;
        self.witness().map_err(BareClauseRefusal::from)?;
        let bodies = crate::checked_views::ClauseBodies::new(self.package(), budget)?;
        let mut work = MeteredForm { budget, locus };
        work.items(rows.len())?;
        let mut forms = Vec::with_capacity(rows.len());
        for row in rows {
            let mut authentic = false;
            for candidate in self.package().temporal_clause_names().into_iter().flatten() {
                work.visit()?;
                if std::ptr::eq(candidate, *row) {
                    authentic = true;
                    break;
                }
            }
            if !authentic {
                return Err(crate::checked_views::ViewRefusal::UnresolvedClause.into());
            }
            let body = bodies.body(&row.declaration, work.budget)?;
            let node = bodies
                .node(&row.declaration)
                .ok_or(crate::checked_views::ViewRefusal::UnresolvedClause)?;
            native_row::node(work.budget, work.locus, &row.declaration)?;
            let root = filament_contract_model::CheckedUseLocationRoot {
                declaration: row.declaration.clone(),
                occurrence: row.occurrence,
                slot: filament_contract_model::CheckedUseLocationSlot::Formula,
            };
            let formula_rows =
                crate::occurrence_source::admitted_use_rows(self.package(), &root, work.budget)?;
            let mut form = self.finish_temporal_clause_form(
                row,
                node,
                FormParts {
                    over: body.over,
                    activation: &body.activation,
                    captures: &body.captures,
                    capture_names: &body.capture_names,
                    capture_parameters: &body.capture_parameters,
                    formula: &body.formula,
                    profile: body.profile,
                },
                FormResolution {
                    lookup: &|id: &CheckedNodeId| bodies.node(id),
                    malformed: &|| BareClauseRefusal::from(fault("clause-form-shape-is-admitted")),
                    atom_span:
                        &mut |position: usize,
                              atom: &crate::checked_views::FormulaNodeUse<'_>,
                              work: &mut MeteredForm<'_, '_>| {
                            work.visit()?;
                            let visit = u64::try_from(position).map_err(|_| crate::occurrence_source::UseSourceRefusal::SizeOverflow)?;
                            let selected = formula_rows.rows().get(position)
                                .filter(|selected| selected.visit == visit && selected.application == *atom.node)
                                .ok_or(crate::occurrence_source::UseSourceRefusal::Source(
                                    crate::occurrence_source::OccurrenceSourceRefusal::Use(filament_contract_model::CheckedUseLocationReadError::MissingRow)))?;
                            Ok(fsl_foundation::Span {
                                start: usize::try_from(selected.region.start).map_err(|_| crate::occurrence_source::UseSourceRefusal::SizeOverflow)?,
                                end: usize::try_from(selected.region.end).map_err(|_| crate::occurrence_source::UseSourceRefusal::SizeOverflow)?,
                            })
                        },
                    work: &mut work,
                },
            )?;
            work.items(body.formula.len())?;
            form.temporal_intervals = Vec::with_capacity(body.formula.len());
            for (position, entry) in body.formula.iter().enumerate() {
                work.visit()?;
                let formula_ordinal = u64::try_from(position)
                    .map_err(|_| crate::occurrence_source::UseSourceRefusal::SizeOverflow)?;
                let interval_root = filament_contract_model::CheckedUseLocationRoot {
                    declaration: row.declaration.clone(),
                    occurrence: row.occurrence,
                    slot: filament_contract_model::CheckedUseLocationSlot::TemporalInterval {
                        formula_ordinal,
                    },
                };
                let copied = {
                    let cursor = self
                        .package()
                        .use_locations_with_budget(&interval_root, owner);
                    match cursor {
                        Err(filament_contract_model::CheckedUseLocationReadError::MissingRoot)
                            if entry.interval.is_none() =>
                        {
                            None
                        }
                        Err(filament_contract_model::CheckedUseLocationReadError::Stopped(
                            stop,
                        )) => {
                            return Err(NativeRowError::stopped(stop, work.locus).into());
                        }
                        Err(error) => {
                            return Err(crate::occurrence_source::UseSourceRefusal::Source(
                                crate::occurrence_source::OccurrenceSourceRefusal::Use(error),
                            )
                            .into());
                        }
                        Ok(mut cursor) => {
                            let selected = cursor.next_location().map_err(|error| match error {
                                filament_contract_model::CheckedUseLocationReadError::Stopped(stop) => {
                                    BareClauseFormRefusal::from(NativeRowError::stopped(stop, locus))
                                }
                                error => BareClauseFormRefusal::from(
                                    crate::occurrence_source::UseSourceRefusal::Source(
                                        crate::occurrence_source::OccurrenceSourceRefusal::Use(error),
                                    ),
                                ),
                            })?
                                .ok_or(crate::occurrence_source::UseSourceRefusal::Source(
                                    crate::occurrence_source::OccurrenceSourceRefusal::Use(
                                        filament_contract_model::CheckedUseLocationReadError::MissingRow)))?;
                            let pair = selected.temporal_interval.ok_or(
                                crate::occurrence_source::UseSourceRefusal::Source(
                                    crate::occurrence_source::OccurrenceSourceRefusal::Use(
                                        filament_contract_model::CheckedUseLocationReadError::MissingRow)))?;
                            Some((
                                pair.operator_region.start,
                                pair.operator_region.end,
                                pair.region.start,
                                pair.region.end,
                                pair.source_ordinal,
                            ))
                        }
                    }
                };
                let pair = if let Some((operator_start, operator_end, start, end, source_ordinal)) =
                    copied
                {
                    // The native cursor independently admitted the shared pair.
                    // Its source equals this same Formula visit's source; copy
                    // only after releasing the cursor's borrow of our ledger.
                    let selected = formula_rows
                        .rows()
                        .get(position)
                        .ok_or(crate::occurrence_source::UseSourceRefusal::SizeOverflow)?;
                    work.items(1)?;
                    for _ in 0..2 {
                        work.text(&selected.region.source.authority)?;
                        work.text(&selected.region.source.identity)?;
                    }
                    Some(fsl_semantics::model::carried::CarriedIntervalSource::new(
                        filament_contract_model::CheckedTemporalIntervalSource {
                            operator_region: filament_contract_model::CheckedSourceRegion {
                                source: selected.region.source.clone(),
                                start: operator_start,
                                end: operator_end,
                            },
                            region: filament_contract_model::CheckedSourceRegion {
                                source: selected.region.source.clone(),
                                start,
                                end,
                            },
                            source_ordinal,
                        },
                    ))
                } else {
                    None
                };
                form.temporal_intervals.push(pair);
            }
            forms.push(form);
        }
        Ok(forms)
    }

    /// Read a clause form using the original caller allowance and exact claim.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[implements("FR-531-AC-72")]
    pub fn temporal_clause_form_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        budget: &mut NativeJoinBudget,
    ) -> Result<fsl_semantics::check::PackageClauseForm, BareClauseFormRefusal> {
        self.temporal_form_for_use(claim, budget)
    }

    /// Read intervals and exact atom spans of one actual claim.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-69")]
    #[implements("FR-531-AC-72")]
    pub fn temporal_clause_run_form_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        budget: &mut NativeJoinBudget,
    ) -> Result<fsl_semantics::check::PackageClauseForm, BareClauseFormRefusal> {
        self.temporal_form_for_use(claim, budget)
    }

    #[implements("FR-531-AC-65", "FR-531-AC-69")]
    fn temporal_form_for_use(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        budget: &mut NativeJoinBudget,
    ) -> Result<fsl_semantics::check::PackageClauseForm, BareClauseFormRefusal> {
        let root = self.temporal_use_root(
            claim,
            filament_contract_model::CheckedUseLocationSlot::Formula,
            budget,
        )?;
        let row = self
            .package()
            .temporal_clause_names()
            .into_iter()
            .flatten()
            .find(|row| row.declaration == root.declaration && row.occurrence == root.occurrence)
            .ok_or(crate::checked_views::ViewRefusal::UnresolvedClause)?;
        self.temporal_clause_forms_for_use(&[row], budget)?
            .pop()
            .ok_or_else(|| crate::checked_views::ViewRefusal::UnresolvedClause.into())
    }

    /// The temporal clause form for a run over a supplied trace. Intervals
    /// use the same admitted conversion as [`Self::temporal_clause_form`].
    ///
    /// # Errors
    ///
    /// As [`Self::temporal_clause_form`].
    #[implements("FR-531-AC-72")]
    pub fn temporal_clause_run_form(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::check::PackageClauseForm, BareClauseRefusal> {
        self.read_temporal_clause_form(claim, bounds, storage)
    }

    /// Select the same admitted whole-Formula use for a legacy caller whose
    /// public contract has no native-join ledger. This is an unmetered metadata
    /// read, not a new finite allowance or a second association validator.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-70")]
    pub fn temporal_atom_sources(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        Vec<crate::occurrence_source::OccurrenceSource>,
        crate::occurrence_source::OccurrenceSourceRefusal,
    > {
        use crate::occurrence_source::{OccurrenceSource, OccurrenceSourceRefusal};
        use filament_contract_model::{CheckedOccurrenceRole, CheckedUseLocationSlot};
        if claim.origin().role().as_str() != "claim" {
            return Err(OccurrenceSourceRefusal::UnknownOccurrence);
        }
        let package = self.package();
        let node = self
            .temporal_clause_semantic_node(claim.node(), bounds, storage)
            .map_err(|refusal| match refusal {
                BareClauseRefusal::Stopped(stop) => OccurrenceSourceRefusal::Stopped(stop),
                _ => OccurrenceSourceRefusal::UnknownNode,
            })?;
        let view = temporal_subject(package, &node.node_id, bounds, storage)
            .map_err(OccurrenceSourceRefusal::Stopped)?
            .map_err(|_| OccurrenceSourceRefusal::UnknownNode)?;
        view.name_row_of(&crate::checked_views::ClauseOccurrence {
            node: node.node_id.clone(),
            role: CheckedOccurrenceRole::Claim,
            ordinal: claim.origin().ordinal(),
        })
        .ok_or(OccurrenceSourceRefusal::UnknownOccurrence)?;
        let visit =
            u64::try_from(position).map_err(|_| OccurrenceSourceRefusal::UnknownOccurrence)?;
        let rows = package
            .checked_term_data()
            .and_then(|data| data.use_locations.as_ref())
            .ok_or(OccurrenceSourceRefusal::Use(
                filament_contract_model::CheckedUseLocationReadError::Unavailable,
            ))?;
        let row = rows
            .iter()
            .find(|row| {
                row.root.declaration == node.node_id
                    && row.root.occurrence == claim.origin().ordinal()
                    && row.root.slot == CheckedUseLocationSlot::Formula
                    && row.visit == visit
            })
            .ok_or(OccurrenceSourceRefusal::Use(
                filament_contract_model::CheckedUseLocationReadError::MissingRow,
            ))?;
        let application = self
            .node_key(&row.application, bounds, storage)
            .map_err(OccurrenceSourceRefusal::Stopped)?
            .ok_or(OccurrenceSourceRefusal::UnknownNode)?;
        let region = crate::read::source_region(&row.region)
            .map_err(|_| OccurrenceSourceRefusal::MissingRegion)?;
        let origin = crate::exact::origin(
            row.occurrence.role.as_wire(),
            row.occurrence.ordinal,
            bounds,
            storage,
        )
        .map_err(OccurrenceSourceRefusal::Stopped)?;
        let occurrence =
            filament_semantic_value::provenance::OccurrenceKey::new(application, origin);
        Ok(vec![OccurrenceSource { occurrence, region }])
    }

    /// Visit the whole atom's original Formula row at its raw formula position.
    #[implements("FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67")]
    pub fn visit_temporal_atom_sources_with_budget(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        position: usize,
        budget: &mut NativeJoinBudget,
        mut visit: impl FnMut(crate::occurrence_source::OccurrenceSource) -> bool,
    ) -> Result<usize, crate::occurrence_source::UseSourceRefusal> {
        use crate::occurrence_source::OccurrenceSourceRefusal;
        let root = self.temporal_use_root(
            claim,
            filament_contract_model::CheckedUseLocationSlot::Formula,
            budget,
        )?;
        let source = self.use_source(
            crate::UseSourceCoordinate {
                root: &root,
                visit: u64::try_from(position)
                    .map_err(|_| OccurrenceSourceRefusal::UnknownOccurrence)?,
            },
            budget.bounds(),
            budget.storage(),
        )?;
        visit(source);
        Ok(1)
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-337-AC-12", "FR-338-AC-27")]
    fn read_temporal_clause_form(
        &self,
        claim: &filament_semantic_value::provenance::OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<fsl_semantics::check::PackageClauseForm, BareClauseRefusal> {
        let package = self.package();
        self.witness()?;
        let nodes: BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2> = package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| (&node.node_id, node))
            .collect();
        let clause = claim.node();
        let malformed =
            || BareSelectionFailure::from(SlotSelectionFailure::MalformedNode(clause.clone()));
        let node = self.temporal_clause_semantic_node(clause, bounds, storage)?;
        let view = temporal_subject(package, &node.node_id, bounds, storage)?
            .map_err(|_| malformed())?;
        // W58: structurally equal clauses share one node; each declaration is
        // its own `claim` occurrence with its own name row.
        let row = view
            .name_row_of(&crate::checked_views::ClauseOccurrence {
                node: node.node_id.clone(),
                role: filament_contract_model::CheckedOccurrenceRole::Claim,
                ordinal: claim.origin().ordinal(),
            })
            .ok_or_else(malformed)?;
        self.finish_temporal_clause_form(
            row,
            node,
            FormParts {
                over: view.over(),
                activation: view.activation(),
                captures: view.captures(),
                capture_names: view.capture_names(),
                capture_parameters: view.capture_parameters(),
                formula: view.formula_graph(),
                profile: view.profile(),
            },
            FormResolution {
                lookup: &|id: &CheckedNodeId| nodes.get(id).copied(),
                malformed: &|| BareClauseRefusal::from(malformed()),
                atom_span:
                    &mut |position: usize,
                          _entry: &crate::checked_views::FormulaNodeUse<'_>,
                          _work: &mut UnmeteredFairness<'_>| {
                        let sources = self
                            .temporal_atom_sources(claim, position, bounds, storage)
                            .map_err(|refusal| match refusal {
                                crate::occurrence_source::OccurrenceSourceRefusal::Stopped(
                                    stop,
                                ) => BareClauseRefusal::Stopped(stop),
                                _ => BareClauseRefusal::from(malformed()),
                            })?;
                        match sources.as_slice() {
                            [only] => Ok(fsl_foundation::Span {
                                start: usize::try_from(only.region.start())
                                    .map_err(|_| malformed())?,
                                end: usize::try_from(only.region.end()).map_err(|_| malformed())?,
                            }),
                            _ => Ok(region_span(&row.declaration_region)),
                        }
                    },
                work: &mut UnmeteredFairness { bounds, storage },
            },
        )
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-531-AC-76", "FR-212-AC-3")]
    #[implements("FR-337-AC-12", "FR-338-AC-27")]
    fn finish_temporal_clause_form<'n, W: FormWork>(
        &self,
        row: &filament_contract_model::TemporalClauseName,
        node: &'n CheckedSemanticNodeV2,
        parts: FormParts<'_, '_>,
        resolution: FormResolution<'n, '_, W>,
    ) -> Result<fsl_semantics::check::PackageClauseForm, W::Error> {
        let FormResolution {
            lookup,
            malformed,
            atom_span,
            work,
            ..
        } = resolution;
        use filament_checked::model::temporal::BinaryTemporal;
        use filament_checked::model::temporal::UnaryTemporal;
        use fsl_semantics::check::PackageFormulaNode;
        let package = self.package();
        work.text(row.name.as_ref())?;
        let name = row.name.as_ref().to_owned();
        let CheckedTerm::Application { arguments, .. } = &node.body else {
            return Err(malformed().into());
        };
        // FR-337 "Clause emission": `over`, clock, activation, captures,
        // fairness, formula.
        let [_, clock, _, _, CheckedTerm::Aggregate { .. }, _] = arguments.as_slice() else {
            return Err(malformed().into());
        };
        let fairness = self.read_clause_fairness(&node.node_id, &node.body, work)?;
        let clock = text(clock).ok_or_else(malformed)?;
        work.text(clock)?;
        let clock = clock.to_owned();
        // FSpec FR-322 "Clause declaration regions": the whole declaration.
        let span = region_span(&row.declaration_region);
        let (protocol_fairness, fairness_order) =
            self.read_clause_protocol_fairness(&node.node_id, &node.body, span, work)?;
        let mut binder =
            |id: &CheckedNodeId| -> Result<(String, filament_exact::ValueType), W::Error> {
                work.visit()?;
                let parameter = lookup(id).ok_or_else(malformed)?;
                let CheckedTerm::Aggregate { members, .. } = &parameter.body else {
                    return Err(malformed().into());
                };
                let mut name = None;
                for field in members {
                    work.visit()?;
                    if let CheckedTerm::Binding {
                        name: bound, value, ..
                    } = field
                    {
                        if &**bound == "name" {
                            name = text(value);
                            break;
                        }
                    }
                }
                let name = name.ok_or_else(malformed)?;
                work.visit()?;
                let value_type = self
                    .exact_type_projections()
                    .get(id)
                    .and_then(|projected| projected.as_ref().ok())
                    .map(|projected| projected.value_type())
                    .ok_or_else(malformed)?;
                work.value_type(value_type)?;
                work.text(name)?;
                let (bounds, storage) = work.exact();
                let value_type = value_type
                    .checked_copy(bounds, storage)
                    .map_err(BareClauseRefusal::Stopped)?;
                Ok((name.to_owned(), value_type))
            };
        let over = binder(parts.over)?;
        let (activation, trigger) = match parts.activation {
            ActivationArgument::Origin => {
                (filament_checked::model::temporal::Activation::Origin, None)
            }
            ActivationArgument::Each { trigger, guard } => (
                filament_checked::model::temporal::Activation::Each {
                    guarded: guard.is_some(),
                },
                Some(binder(trigger)?),
            ),
        };
        work.items(parts.captures.len())?;
        let mut captures = Vec::with_capacity(parts.captures.len());
        for (index, (initializer, capture)) in
            parts.captures.iter().zip(parts.capture_names).enumerate()
        {
            work.visit()?;
            let value_type = self
                .exact_type_projections()
                .get(
                    parts
                        .capture_parameters
                        .get(index)
                        .copied()
                        .flatten()
                        .unwrap_or(initializer),
                )
                .and_then(|projected| projected.as_ref().ok())
                .map(|projected| projected.value_type())
                .ok_or_else(malformed)?;
            work.value_type(value_type)?;
            work.text(capture)?;
            let (bounds, storage) = work.exact();
            let value_type = value_type
                .checked_copy(bounds, storage)
                .map_err(BareClauseRefusal::Stopped)?;
            captures.push((capture.clone(), value_type));
        }
        let uses = parts.formula;
        work.items(uses.len())?;
        let mut formula = Vec::with_capacity(uses.len());
        for (position, entry) in uses.iter().enumerate() {
            work.visit()?;
            let interval = match &entry.interval {
                None => None,
                Some(interval) => match work.interval(interval)? {
                    Some(interval) => Some(interval),
                    None => {
                        work.node(entry.node)?;
                        return Err(malformed().into());
                    }
                },
            };
            let operand =
                |position: usize| entry.operands.get(position).copied().ok_or_else(malformed);
            let kind = entry.kind().ok_or_else(malformed)?;
            formula.push(match kind {
                FormulaOperation::True => PackageFormulaNode::Constant(true),
                FormulaOperation::False => PackageFormulaNode::Constant(false),
                FormulaOperation::Holds => {
                    let atom_span = atom_span(position, entry, work)?;
                    PackageFormulaNode::Holds { span: atom_span }
                }
                FormulaOperation::Aggregate => {
                    let atom_span = atom_span(position, entry, work)?;
                    let aggregate = aggregate::read(self, entry, work)?;
                    work.items(1)?;
                    PackageFormulaNode::Aggregate {
                        span: atom_span,
                        aggregate: Box::new(aggregate),
                    }
                }
                FormulaOperation::Not => PackageFormulaNode::Not(operand(0)?),
                FormulaOperation::And => PackageFormulaNode::And(operand(0)?, operand(1)?),
                FormulaOperation::Or => PackageFormulaNode::Or(operand(0)?, operand(1)?),
                FormulaOperation::Implies => PackageFormulaNode::Implies(operand(0)?, operand(1)?),
                FormulaOperation::Eventually
                | FormulaOperation::Always
                | FormulaOperation::Once
                | FormulaOperation::Historically => PackageFormulaNode::Unary {
                    interval,
                    operator: match kind {
                        FormulaOperation::Eventually => UnaryTemporal::Eventually,
                        FormulaOperation::Always => UnaryTemporal::Always,
                        FormulaOperation::Once => UnaryTemporal::Once,
                        _ => UnaryTemporal::Historically,
                    },
                    operand: operand(0)?,
                },
                FormulaOperation::Until
                | FormulaOperation::Release
                | FormulaOperation::Since
                | FormulaOperation::Triggered => PackageFormulaNode::Binary {
                    interval,
                    operator: match kind {
                        FormulaOperation::Until => BinaryTemporal::Until,
                        FormulaOperation::Release => BinaryTemporal::Release,
                        FormulaOperation::Since => BinaryTemporal::Since,
                        _ => BinaryTemporal::Triggered,
                    },
                    left: operand(0)?,
                    right: operand(1)?,
                },
            });
        }
        let profile = fsl_semantics::check::temporal_profile_from_identity(
            &parts.profile.definition.identity,
        )
        .ok_or_else(malformed)?;
        work.text(package.name())?;
        Ok(fsl_semantics::check::PackageClauseForm {
            name,
            span,
            profile,
            package_name: package.name().to_owned(),
            over,
            clock,
            activation,
            trigger,
            captures,
            formula,
            temporal_intervals: Vec::new(),
            fairness,
            protocol_fairness,
            fairness_order,
            populations: Vec::new(),
        })
    }
}

fn region_span(region: &filament_contract_model::CheckedSourceRegion) -> fsl_foundation::Span {
    fsl_foundation::Span {
        start: usize::try_from(region.start).unwrap_or(usize::MAX),
        end: usize::try_from(region.end).unwrap_or(usize::MAX),
    }
}

/// The names of a record, tuple or union declaration of a package, in
/// declaration order, read from its declaration node alone.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclaredShape {
    /// A record's field names.
    Record(Vec<String>),
    /// A union's member names.
    Union(Vec<String>),
    /// A tuple, which names no member.
    Tuple,
}

/// A record, tuple or union declaration node of a package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredComposite {
    /// The declaration node's structural key.
    pub key: NodeKey,
    /// Its member names.
    pub shape: DeclaredShape,
}

impl BarePackage<'_> {
    /// Every record, tuple and union declaration node of the package with
    /// the member names its body lists, in node order. The printer of an
    /// atom reads these names when no identity row selects the declaration
    /// (FR-931 "The lowering input").
    ///
    /// # Errors
    ///
    /// The kernel stop when the caller's `bounds` or `storage` stop the read.
    pub fn declared_composites(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<DeclaredComposite>, filament_exact::Stop> {
        use crate::wire_id::WireIdError;
        use filament_contract_model::CheckedBindingNameKind;

        let graph = match wire_graph(self.package(), bounds, storage) {
            Ok(graph) => graph,
            Err(WireIdError::Stopped(stop)) => return Err(stop),
            Err(_) => return Ok(Vec::new()),
        };

        let names = |node: &CheckedSemanticNodeV2| -> Vec<String> {
            let CheckedTerm::Aggregate { members, .. } = &node.body else {
                return Vec::new();
            };
            members
                .iter()
                .filter_map(|member| match member {
                    CheckedTerm::Binding { name, .. } => match name.kind() {
                        CheckedBindingNameKind::Other(name) => Some(name.to_owned()),
                        _ => None,
                    },
                    _ => None,
                })
                .collect()
        };
        let mut declared = Vec::new();
        for node in &self.package().resolved_graph().nodes {
            let shape = if self.package().node_kind(&node.node_id)
                == Some(filament_contract_model::CheckedNodeKind::CompositeType(
                    filament_contract_model::CompositeTypeForm::Record,
                )) {
                DeclaredShape::Record(names(node))
            } else if self.package().node_kind(&node.node_id)
                == Some(filament_contract_model::CheckedNodeKind::CompositeType(
                    filament_contract_model::CompositeTypeForm::Union,
                ))
            {
                DeclaredShape::Union(names(node))
            } else if self.package().node_kind(&node.node_id)
                == Some(filament_contract_model::CheckedNodeKind::CompositeType(
                    filament_contract_model::CompositeTypeForm::Tuple,
                ))
            {
                DeclaredShape::Tuple
            } else {
                continue;
            };
            let key = match graph.key(&node.node_id, bounds, storage) {
                Ok(key) => key,
                Err(WireIdError::Stopped(stop)) => return Err(stop),
                Err(_) => continue,
            };
            declared.push(DeclaredComposite { key, shape });
        }
        Ok(declared)
    }
}
