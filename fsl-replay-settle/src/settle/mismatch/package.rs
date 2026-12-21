// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticated package facts for the existing declaration mismatch kernel.

use filament_contract_model::{
    CheckedComponentClause, CheckedEnvironmentSupplies, CheckedFairnessGranularity,
    CheckedFairnessKind, NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Identifier, NodeKey, Stop, StorageLease};
use filament_exact::{Bounds, StorageBudget};
use fsl_package::{AnalysisView, BarePackage, CompositionMemberValue, CompositionView};
use fsl_package_base::wire_id::{StructuralKeyMaterializationError, StructuralKeys};
use fsl_semantics::check::{
    BoundedCompositionGraphRefusal, ClauseRef, CompositionRule, PackagePropertyRefusal,
};
use ix_trace_rs::implements;

use super::{
    interface_mismatch_over, InterfaceMismatch, MismatchClauseFairness, MismatchFacts,
    MismatchNeed, MismatchRefusal, MismatchSupply,
};

/// A package-native mismatch read preserves its original admission refusal.
#[derive(Debug, thiserror::Error)]
pub enum PackageMismatchRefusal {
    /// The selected occurrence, owner or authored member does not belong here.
    #[error("composition mismatch selection does not belong to this admission")]
    Selection,
    /// The original native member or source-attribution read refused.
    #[error(transparent)]
    View(#[from] fsl_package::CompositionViewRefusal),
    /// The original owning clause's complete fairness read refused.
    #[error(transparent)]
    Fairness(fsl_package::BareFairnessRefusal),
    /// The selected clause's existing admitted form read refused.
    #[error(transparent)]
    Form(#[from] fsl_package::BareClauseFormRefusal),
    /// The selected clause's existing property classification refused.
    #[error(transparent)]
    Property(PackagePropertyRefusal),
    /// The original context's native owner/identity read refused.
    #[error(transparent)]
    Context(#[from] fsl_package::CompositionModelContextRefusal),
    /// The existing structural key policy refused.
    #[error(transparent)]
    Structural(#[from] fsl_package_base::wire_id::WireIdError),
    /// The existing native SCC traversal refused.
    #[error(transparent)]
    Graph(#[from] fsl_semantics::check::CompositionGraphRefusal),
    /// The one existing reason-major mismatch kernel refused.
    #[error(transparent)]
    Mismatch(#[from] MismatchRefusal),
    /// A prepaid native projection buffer could not reserve its storage.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
    /// The caller's bounds, cancellation or storage stopped the read. The
    /// stop is carried as it arose; it is no verdict.
    #[error("composition mismatch read stopped: {0:?}")]
    Stopped(Stop),
}

impl PackageMismatchRefusal {
    fn propagate_stop(self) -> Self {
        use fsl_package::occurrence_source::OccurrenceSourceRefusal;
        use fsl_package::{
            BareClauseFormRefusal as Form, BareClauseRefusal as Clause,
            CompositionModelContextRefusal as Context, CompositionViewRefusal as View,
        };
        use fsl_package_base::wire_id::WireIdError;

        let stop = match &self {
            Self::View(View::Native(failure))
            | Self::Context(Context::Native(failure))
            | Self::Form(Form::Native(failure)) => failure.stop(),
            Self::Context(Context::Selection(failure))
            | Self::Fairness(fsl_package::BareFairnessRefusal::Clause(Clause::Selection(failure)))
            | Self::Form(Form::Form(Clause::Selection(failure))) => failure.stop(),
            Self::Form(Form::Use(failure)) => failure.stop(),
            Self::Form(Form::Form(Clause::Stopped(stop)))
            | Self::View(View::Source(OccurrenceSourceRefusal::Stopped(stop)))
            | Self::View(View::Source(OccurrenceSourceRefusal::Use(
                filament_contract_model::CheckedUseLocationReadError::Stopped(stop),
            )))
            | Self::View(View::StructuralKey(WireIdError::Stopped(stop)))
            | Self::Context(Context::Structural(WireIdError::Stopped(stop)))
            | Self::Structural(WireIdError::Stopped(stop))
            | Self::Mismatch(MismatchRefusal::Stopped(stop)) => Some(stop),
            _ => None,
        };
        match stop {
            Some(stop) => Self::Stopped(stop.clone()),
            None => self,
        }
    }
}

impl From<fsl_package::BareFairnessRefusal> for PackageMismatchRefusal {
    fn from(failure: fsl_package::BareFairnessRefusal) -> Self {
        match failure.stop() {
            Some(stop) => Self::Stopped(stop.clone()),
            None => Self::Fairness(failure),
        }
    }
}

impl From<BoundedCompositionGraphRefusal> for PackageMismatchRefusal {
    fn from(failure: BoundedCompositionGraphRefusal) -> Self {
        match failure {
            BoundedCompositionGraphRefusal::Stopped(stop) => Self::Stopped(stop),
            BoundedCompositionGraphRefusal::Graph(failure) => Self::Graph(failure),
        }
    }
}

impl From<PackagePropertyRefusal> for PackageMismatchRefusal {
    fn from(failure: PackagePropertyRefusal) -> Self {
        match failure {
            PackagePropertyRefusal::Stopped { stop, .. }
            | PackagePropertyRefusal::Storage { stop, .. } => Self::Stopped(stop),
            other => Self::Property(other),
        }
    }
}

struct Work<'a> {
    budget: &'a mut NativeJoinBudget,
    locus: NativeJoinLocus,
    /// The working storage the read holds, admitted against the caller's
    /// storage before each buffer grows.
    lease: StorageLease,
}

impl Work<'_> {
    /// One step of the read: the caller's cancellation and deadline.
    fn visit(&mut self) -> Result<(), PackageMismatchRefusal> {
        self.budget
            .bounds()
            .poll()
            .map_err(PackageMismatchRefusal::Stopped)
    }
    /// Admit `bytes` more working storage before a buffer grows.
    #[implements("FR-1051-AC-43")]
    fn retain(&mut self, bytes: usize) -> Result<(), PackageMismatchRefusal> {
        let bytes = u64::try_from(bytes).unwrap_or(u64::MAX);
        self.lease
            .resize(self.lease.bytes().saturating_add(bytes))
            .map_err(PackageMismatchRefusal::Stopped)
    }
    /// Reserve `extra` more rows of `rows`, admitted first.
    fn reserve<T>(
        &mut self,
        rows: &mut Vec<T>,
        extra: usize,
    ) -> Result<(), PackageMismatchRefusal> {
        self.retain(extra.saturating_mul(std::mem::size_of::<T>()))?;
        rows.try_reserve_exact(extra)?;
        Ok(())
    }
    #[implements("FR-1051-AC-43")]
    fn equal_text(&mut self, left: &str, right: &str) -> Result<bool, PackageMismatchRefusal> {
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.visit()?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
    #[implements("FR-1051-AC-43")]
    fn room<T>(&mut self, rows: &mut Vec<T>) -> Result<(), PackageMismatchRefusal> {
        if rows.len() == rows.capacity() {
            let extra = rows.len().max(1);
            self.reserve(rows, extra)?;
        }
        Ok(())
    }
    #[implements("FR-1051-AC-43")]
    fn text(&mut self, text: &str) -> Result<String, PackageMismatchRefusal> {
        self.visit()?;
        self.retain(text.len())?;
        let mut result = String::new();
        result.try_reserve_exact(text.len())?;
        result.push_str(text);
        Ok(result)
    }
    #[implements("FR-1051-AC-43")]
    fn key(
        &mut self,
        owner: &filament_contract_model::CheckedPackageV2,
        node: &filament_contract_model::CheckedNodeId,
        keys: &mut StructuralKeys,
    ) -> Result<NodeKey, PackageMismatchRefusal> {
        self.visit()?;
        let key = owner
            .structural_key(node)
            .ok_or(PackageMismatchRefusal::Selection)?;
        keys.try_key(key, self.budget.bounds(), self.budget.storage(), self.locus)
            .map_err(|error| match error {
                StructuralKeyMaterializationError::Wire(error) => error.into(),
                StructuralKeyMaterializationError::Allocation(error) => error.into(),
                StructuralKeyMaterializationError::Stopped { stop, .. } => {
                    PackageMismatchRefusal::Stopped(stop)
                }
            })
    }
}

struct Clause<'a, 'p> {
    reference: ClauseRef,
    fairness: fsl_package::BareClauseConstraints<'a>,
    owner: &'a BarePackage<'p>,
    name: &'p filament_contract_model::TemporalClauseName,
}

#[implements("FR-289-AC-3", "FR-1051-AC-43")]
fn clause<'a, 'p>(
    root: &'a BarePackage<'p>,
    view: &CompositionView<'p>,
    target: &'p CheckedComponentClause,
    rows: &mut Vec<Clause<'a, 'p>>,
    keys: &mut StructuralKeys,
    work: &mut Work<'_>,
) -> Result<usize, PackageMismatchRefusal> {
    let reference = view.clause(target, work.budget.bounds(), work.budget.storage())?;
    let mut owner = None;
    for candidate in root.dependency_views() {
        work.visit()?;
        if candidate.package().admission_binding() == reference.owner().admission_binding() {
            if owner.is_some() {
                return Err(PackageMismatchRefusal::Selection);
            }
            owner = Some(candidate);
        }
    }
    let owner = owner.ok_or(PackageMismatchRefusal::Selection)?;
    let name = reference
        .clause_name()
        .ok_or(PackageMismatchRefusal::Selection)?;
    let node = work.key(owner.package(), reference.node(), keys)?;
    for (position, known) in rows.iter().enumerate() {
        work.visit()?;
        if known.reference.component == target.component.as_ref() && known.reference.node == node {
            return Ok(position);
        }
    }
    let component = work.text(target.component.as_ref())?;
    let name_text = work.text(name.name.as_ref())?;
    let fairness = owner.temporal_clause_constraints_bounded(
        &name.declaration,
        work.budget.bounds(),
        work.budget.storage(),
    )?;
    work.room(rows)?;
    let position = rows.len();
    rows.push(Clause {
        reference: ClauseRef {
            component,
            name: name_text,
            node,
        },
        fairness,
        owner,
        name,
    });
    Ok(position)
}

struct BoundedWork<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    lease: StorageLease,
    keys: StructuralKeys,
}

impl BoundedWork<'_> {
    fn visit(&mut self) -> Result<(), PackageMismatchRefusal> {
        self.bounds
            .poll()
            .map_err(PackageMismatchRefusal::Stopped)
    }

    fn retain(&mut self, bytes: usize) -> Result<(), PackageMismatchRefusal> {
        self.lease
            .resize(
                self.lease
                    .bytes()
                    .saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX)),
            )
            .map_err(PackageMismatchRefusal::Stopped)
    }

    fn reserve<T>(&mut self, rows: &mut Vec<T>, extra: usize) -> Result<(), PackageMismatchRefusal> {
        self.retain(extra.saturating_mul(std::mem::size_of::<T>()))?;
        rows.try_reserve_exact(extra)?;
        Ok(())
    }

    fn room<T>(&mut self, rows: &mut Vec<T>) -> Result<(), PackageMismatchRefusal> {
        if rows.len() == rows.capacity() {
            self.reserve(rows, rows.len().max(1))?;
        }
        Ok(())
    }

    fn text(&mut self, text: &str) -> Result<String, PackageMismatchRefusal> {
        self.visit()?;
        self.retain(text.len())?;
        let mut result = String::new();
        result.try_reserve_exact(text.len())?;
        result.push_str(text);
        Ok(result)
    }

    fn key(
        &mut self,
        owner: &filament_contract_model::CheckedPackageV2,
        node: &filament_contract_model::CheckedNodeId,
    ) -> Result<NodeKey, PackageMismatchRefusal> {
        self.visit()?;
        let structural = owner
            .structural_key(node)
            .ok_or(PackageMismatchRefusal::Selection)?;
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "composition_mismatch_facts",
        };
        self.keys
            .try_key(structural, self.bounds, self.storage, locus)
            .map_err(|failure| match failure {
                StructuralKeyMaterializationError::Stopped { stop, .. }
                | StructuralKeyMaterializationError::Wire(
                    fsl_package_base::wire_id::WireIdError::Stopped(stop),
                ) => PackageMismatchRefusal::Stopped(stop),
                StructuralKeyMaterializationError::Wire(failure) => failure.into(),
                StructuralKeyMaterializationError::Allocation(failure) => failure.into(),
            })
    }
}

fn clause_bounded<'a, 'p>(
    root: &'a BarePackage<'p>,
    view: &CompositionView<'p>,
    target: &'p CheckedComponentClause,
    rows: &mut Vec<Clause<'a, 'p>>,
    work: &mut BoundedWork<'_>,
) -> Result<usize, PackageMismatchRefusal> {
    let reference = view.clause(target, work.bounds, work.storage)?;
    let mut owner = None;
    for candidate in root.dependency_views() {
        work.visit()?;
        if candidate.package().admission_binding() == reference.owner().admission_binding() {
            if owner.is_some() {
                return Err(PackageMismatchRefusal::Selection);
            }
            owner = Some(candidate);
        }
    }
    let owner = owner.ok_or(PackageMismatchRefusal::Selection)?;
    let name = reference
        .clause_name()
        .ok_or(PackageMismatchRefusal::Selection)?;
    let node = work.key(reference.owner(), reference.node())?;
    for (position, known) in rows.iter().enumerate() {
        work.visit()?;
        if known.reference.component == target.component.as_ref() && known.reference.node == node {
            return Ok(position);
        }
    }
    let component = work.text(target.component.as_ref())?;
    let name_text = work.text(name.name.as_ref())?;
    let fairness = owner.temporal_clause_constraints_bounded(&name.declaration, work.bounds, work.storage)?;
    work.room(rows)?;
    let position = rows.len();
    rows.push(Clause {
        reference: ClauseRef {
            component,
            name: name_text,
            node,
        },
        fairness,
        owner,
        name,
    });
    Ok(position)
}

struct Need {
    guarantee: usize,
    on: usize,
}

struct Supply {
    context: NodeKey,
    operation: Identifier,
    kind: filament_semantic_value::fairness::FairnessKind,
    granularity: filament_semantic_value::fairness::FairnessGranularity,
}

/// Read the original admitted declaration and call the same reason-major
/// kernel used by source settlement. No prepared caller facts are accepted.
#[implements("FR-289-AC-3", "FR-1051-AC-43", "FR-940-AC-64", "FSpec-FR-492-AC-13")]
pub(super) fn check(
    root: &BarePackage<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    budget: &mut NativeJoinBudget,
) -> Result<Option<InterfaceMismatch>, PackageMismatchRefusal> {
    read(root, claim, budget, None).map(|read| read.mismatch)
}

/// Read the original admitted declaration through bounded package readers.
/// The branch is declaration-only: callers needing a selected component form
/// must use a bounded form reader before settling that separate operation.
pub(super) fn check_bounded(
    root: &BarePackage<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<InterfaceMismatch>, PackageMismatchRefusal> {
    read_bounded(root, claim, bounds, storage).map_err(PackageMismatchRefusal::propagate_stop)
}

fn read_bounded(
    root: &BarePackage<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<InterfaceMismatch>, PackageMismatchRefusal> {
    let mut work = BoundedWork {
        bounds,
        storage,
        lease: storage.reserve(0).map_err(PackageMismatchRefusal::Stopped)?,
        keys: StructuralKeys::default(),
    };
    work.visit()?;
    if !crate::settle::is_origin(claim.origin(), "claim", 0) {
        return Err(PackageMismatchRefusal::Selection);
    }
    let mut selected = None;
    for row in root.claim_names() {
        if work.key(root.package(), &row.declaration)? == *claim.node() {
            if selected.is_some_and(|prior| prior != &row.declaration) {
                return Err(PackageMismatchRefusal::Selection);
            }
            selected = Some(&row.declaration);
        }
    }
    let view = root.composition(
        selected.ok_or(PackageMismatchRefusal::Selection)?,
        bounds,
        storage,
    )?;
    if root.package().admission_binding() != view.package().admission_binding()
        || view.source().occurrence.node() != claim.node()
        || CompositionRule::from_spelling(view.rule()).is_none()
    {
        return Err(PackageMismatchRefusal::Selection);
    }
    let count = view.member_count()?;
    let mut authored = Vec::new();
    work.reserve(&mut authored, count)?;
    for member in view.members(bounds, storage) {
        work.visit()?;
        authored.push(member?.into_parts());
    }
    for end in 1..authored.len() {
        let mut next = end;
        while next > 0 {
            work.visit()?;
            let left = &authored[next - 1].1.region;
            let right = &authored[next].1.region;
            if left.source() != right.source() {
                return Err(PackageMismatchRefusal::Selection);
            }
            if (left.start(), left.end()) <= (right.start(), right.end()) {
                break;
            }
            work.visit()?;
            authored.swap(next - 1, next);
            next -= 1;
        }
    }

    let mut clauses = Vec::new();
    let mut declared = Vec::new();
    for (member, _) in &authored {
        work.visit()?;
        if let CompositionMemberValue::Guarantee(target) = member {
            let at = clause_bounded(root, &view, target, &mut clauses, &mut work)?;
            work.room(&mut declared)?;
            declared.push(at);
        }
    }
    let mut needs = Vec::new();
    for liveness in [false, true] {
        for (member, _) in &authored {
            work.visit()?;
            let target = match (liveness, member) {
                (false, CompositionMemberValue::Rely(target))
                | (true, CompositionMemberValue::LivenessDependency(target)) => target,
                _ => continue,
            };
            let guarantee = clause_bounded(
                root,
                &view,
                &target.guarantee,
                &mut clauses,
                &mut work,
            )?;
            let on = clause_bounded(root, &view, &target.on, &mut clauses, &mut work)?;
            work.room(&mut needs)?;
            needs.push(Need { guarantee, on });
        }
    }
    let mut successors = Vec::new();
    for _ in &declared {
        work.visit()?;
        work.room(&mut successors)?;
        successors.push(Vec::new());
    }
    for need in &needs {
        for (from, &guarantee) in declared.iter().enumerate() {
            work.visit()?;
            if guarantee != need.guarantee {
                continue;
            }
            for (to, &peer) in declared.iter().enumerate() {
                work.visit()?;
                if peer == need.on {
                    work.room(&mut successors[from])?;
                    successors[from].push(to);
                }
            }
        }
    }
    let components = fsl_semantics::check::strongly_connected_components_bounded(
        &successors,
        bounds,
        storage,
    )
    .map_err(|failure| match failure {
        fsl_semantics::check::BoundedCompositionGraphRefusal::Stopped(stop) => {
            PackageMismatchRefusal::Stopped(stop)
        }
        fsl_semantics::check::BoundedCompositionGraphRefusal::Graph(error) => {
            PackageMismatchRefusal::Graph(error)
        }
    })?;
    for component in components {
        work.visit()?;
        if component.len() > 1 {
            return Err(PackageMismatchRefusal::Selection);
        }
        if let [at] = component.as_slice() {
            for &to in &successors[*at] {
                work.visit()?;
                if to == *at {
                    return Err(PackageMismatchRefusal::Selection);
                }
            }
        }
    }

    let mut supplies = Vec::new();
    for (member, _) in &authored {
        work.visit()?;
        let supply = match member {
            CompositionMemberValue::Supply(supply) => supply,
            CompositionMemberValue::Environment(environment) => match &environment.supplies {
                CheckedEnvironmentSupplies::Fairness(supply) => supply,
                CheckedEnvironmentSupplies::Assumption(_) => continue,
            },
            _ => continue,
        };
        let contexts = view.supply_contexts(supply, bounds, storage)?;
        let context = root.model_context_bounded(&contexts, bounds, storage)?;
        let text = work.text(&supply.operation)?;
        let operation = Identifier::construct(text, bounds, storage).map_err(|stop| match stop {
            Stop::Semantic(_) => PackageMismatchRefusal::Selection,
            other => PackageMismatchRefusal::Stopped(other),
        })?;
        work.room(&mut supplies)?;
        work.retain(std::mem::size_of::<NodeKey>())?;
        supplies.push(Supply {
            context: context.node().clone(),
            operation,
            kind: match supply.kind {
                CheckedFairnessKind::Weak => filament_semantic_value::fairness::FairnessKind::Weak,
                CheckedFairnessKind::Strong => {
                    filament_semantic_value::fairness::FairnessKind::Strong
                }
            },
            granularity: match supply.granularity {
                CheckedFairnessGranularity::Whole => {
                    filament_semantic_value::fairness::FairnessGranularity::Whole
                }
                CheckedFairnessGranularity::Each => {
                    filament_semantic_value::fairness::FairnessGranularity::Each
                }
            },
        });
    }
    let mut declared_refs = Vec::new();
    for &at in &declared {
        work.room(&mut declared_refs)?;
        declared_refs.push(&clauses[at].reference);
    }
    let mut need_refs = Vec::new();
    for (at, need) in needs.iter().enumerate() {
        work.room(&mut need_refs)?;
        need_refs.push(MismatchNeed {
            premise: declared.len() + at,
            peer: &clauses[need.on].reference,
        });
    }
    let mut clause_refs = Vec::new();
    for clause in &clauses {
        work.room(&mut clause_refs)?;
        clause_refs.push(MismatchClauseFairness {
            peer: &clause.reference,
            needed: clause.fairness.constraints(),
        });
    }
    let mut supply_refs = Vec::new();
    for supply in &supplies {
        work.room(&mut supply_refs)?;
        supply_refs.push(MismatchSupply {
            context: &supply.context,
            operation: &supply.operation,
            kind: supply.kind,
            granularity: supply.granularity,
        });
    }
    super::interface_mismatch_bounded(
        MismatchFacts {
            needs: &need_refs,
            declared: &declared_refs,
            clauses: &clause_refs,
            supplies: &supply_refs,
        },
        bounds,
        storage,
    )
    .map_err(PackageMismatchRefusal::Mismatch)
}

pub(in crate::settle) struct ComponentFacts<'a> {
    pub(in crate::settle) owner: &'a filament_contract_model::CheckedPackageV2,
    pub(in crate::settle) node: NodeKey,
}

struct Read<'a> {
    mismatch: Option<InterfaceMismatch>,
    component: Option<ComponentFacts<'a>>,
}

#[implements("FR-289-AC-3", "FR-1030-AC-13", "FR-1051-AC-43")]
pub(in crate::settle) fn component<'a, 'p>(
    root: &'a BarePackage<'p>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    slot: usize,
    budget: &mut NativeJoinBudget,
) -> Result<Result<ComponentFacts<'a>, InterfaceMismatch>, PackageMismatchRefusal> {
    let read = read(root, claim, budget, Some(slot)).map_err(PackageMismatchRefusal::propagate_stop)?;
    match read.mismatch {
        Some(mismatch) => Ok(Err(mismatch)),
        None => read
            .component
            .map(Ok)
            .ok_or(PackageMismatchRefusal::Selection),
    }
}

#[implements(
    "FR-226-AC-13",
    "FR-289-AC-3",
    "FR-1051-AC-43",
    "FR-940-AC-64",
    "FSpec-FR-492-AC-13"
)]
fn read<'a, 'p>(
    root: &'a BarePackage<'p>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    budget: &mut NativeJoinBudget,
    selected_slot: Option<usize>,
) -> Result<Read<'a>, PackageMismatchRefusal> {
    let lease = budget
        .storage()
        .reserve(0)
        .map_err(PackageMismatchRefusal::Stopped)?;
    let mut work = Work {
        budget,
        locus: NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "composition_mismatch_facts",
        },
        lease,
    };
    work.visit()?;
    if !crate::settle::is_origin(claim.origin(), "claim", 0) {
        return Err(PackageMismatchRefusal::Selection);
    }
    let mut keys = StructuralKeys::default();
    let mut selected = None;
    for row in root.claim_names() {
        if work.key(root.package(), &row.declaration, &mut keys)? == *claim.node() {
            if selected.is_some_and(|prior| prior != &row.declaration) {
                return Err(PackageMismatchRefusal::Selection);
            }
            selected = Some(&row.declaration);
        }
    }
    let view = root.composition(
        selected.ok_or(PackageMismatchRefusal::Selection)?,
        work.budget.bounds(),
        work.budget.storage(),
    )?;
    if root.package().admission_binding() != view.package().admission_binding()
        || view.source().occurrence.node() != claim.node()
        || CompositionRule::from_spelling(view.rule()).is_none()
    {
        return Err(PackageMismatchRefusal::Selection);
    }
    let count = view.member_count()?;
    let mut authored = Vec::new();
    work.reserve(&mut authored, count)?;
    // Member attribution and its owned source region are paid by this native
    // reader; move them instead of copying or reconstructing attribution.
    for member in view.members(work.budget.bounds(), work.budget.storage()) {
        let member = member?;
        authored.push(member.into_parts());
    }
    for end in 1..authored.len() {
        let mut next = end;
        while next > 0 {
            work.visit()?;
            let left = &authored[next - 1].1.region;
            let right = &authored[next].1.region;
            if left.source() != right.source() {
                return Err(PackageMismatchRefusal::Selection);
            }
            if (left.start(), left.end()) <= (right.start(), right.end()) {
                break;
            }
            work.visit()?;
            authored.swap(next - 1, next);
            next -= 1;
        }
    }
    let mut clauses = Vec::new();
    let mut declared = Vec::new();
    for (member, _) in &authored {
        work.visit()?;
        if let CompositionMemberValue::Guarantee(target) = member {
            let at = clause(root, &view, target, &mut clauses, &mut keys, &mut work)?;
            work.room(&mut declared)?;
            declared.push(at);
        }
    }
    let mut needs = Vec::new();
    for liveness in [false, true] {
        for (member, _) in &authored {
            work.visit()?;
            let target = match (liveness, member) {
                (false, CompositionMemberValue::Rely(target))
                | (true, CompositionMemberValue::LivenessDependency(target)) => target,
                _ => continue,
            };
            let guarantee = clause(
                root,
                &view,
                &target.guarantee,
                &mut clauses,
                &mut keys,
                &mut work,
            )?;
            let on = clause(root, &view, &target.on, &mut clauses, &mut keys, &mut work)?;
            work.room(&mut needs)?;
            needs.push(Need { guarantee, on });
        }
    }
    let mut successors = Vec::new();
    for _ in &declared {
        work.visit()?;
        work.room(&mut successors)?;
        successors.push(Vec::new());
    }
    for need in &needs {
        for (from, &guarantee) in declared.iter().enumerate() {
            work.visit()?;
            if guarantee != need.guarantee {
                continue;
            }
            for (to, &peer) in declared.iter().enumerate() {
                work.visit()?;
                if peer == need.on {
                    work.room(&mut successors[from])?;
                    successors[from].push(to);
                }
            }
        }
    }
    let components = fsl_semantics::check::strongly_connected_components_bounded(
        &successors,
        work.budget.bounds(),
        work.budget.storage(),
    )?;
    for component in components {
        work.visit()?;
        if component.len() > 1 {
            return Err(PackageMismatchRefusal::Selection);
        }
        if let [at] = component.as_slice() {
            for &to in &successors[*at] {
                work.visit()?;
                if to == *at {
                    return Err(PackageMismatchRefusal::Selection);
                }
            }
        }
    }
    let mut supplies = Vec::new();
    for (member, _) in &authored {
        work.visit()?;
        let supply = match member {
            CompositionMemberValue::Supply(supply) => supply,
            CompositionMemberValue::Environment(environment) => match &environment.supplies {
                CheckedEnvironmentSupplies::Fairness(supply) => supply,
                CheckedEnvironmentSupplies::Assumption(_) => continue,
            },
            _ => continue,
        };
        let contexts = view.supply_contexts(supply, work.budget.bounds(), work.budget.storage())?;
        let context = root.model_context_bounded(&contexts, work.budget.bounds(), work.budget.storage())?;
        let text = work.text(&supply.operation)?;
        let operation = Identifier::construct(text, work.budget.bounds(), work.budget.storage())
            .map_err(|stop| match stop {
                Stop::Semantic(_) => PackageMismatchRefusal::Selection,
                other => PackageMismatchRefusal::Stopped(other),
            })?;
        work.room(&mut supplies)?;
        supplies.push(Supply {
            context: context.node().clone(),
            operation,
            kind: match supply.kind {
                CheckedFairnessKind::Weak => filament_semantic_value::fairness::FairnessKind::Weak,
                CheckedFairnessKind::Strong => {
                    filament_semantic_value::fairness::FairnessKind::Strong
                }
            },
            granularity: match supply.granularity {
                CheckedFairnessGranularity::Whole => {
                    filament_semantic_value::fairness::FairnessGranularity::Whole
                }
                CheckedFairnessGranularity::Each => {
                    filament_semantic_value::fairness::FairnessGranularity::Each
                }
            },
        });
    }
    let mut declared_refs = Vec::new();
    for &at in &declared {
        work.room(&mut declared_refs)?;
        declared_refs.push(&clauses[at].reference);
    }
    let mut need_refs = Vec::new();
    for (at, need) in needs.iter().enumerate() {
        work.room(&mut need_refs)?;
        need_refs.push(MismatchNeed {
            premise: declared.len() + at,
            peer: &clauses[need.on].reference,
        });
    }
    let mut clause_refs = Vec::new();
    for clause in &clauses {
        work.room(&mut clause_refs)?;
        clause_refs.push(MismatchClauseFairness {
            peer: &clause.reference,
            needed: clause.fairness.constraints(),
        });
    }
    let mut supply_refs = Vec::new();
    for supply in &supplies {
        work.room(&mut supply_refs)?;
        supply_refs.push(MismatchSupply {
            context: &supply.context,
            operation: &supply.operation,
            kind: supply.kind,
            granularity: supply.granularity,
        });
    }
    let mismatch = interface_mismatch_over(
        MismatchFacts {
            needs: &need_refs,
            declared: &declared_refs,
            clauses: &clause_refs,
            supplies: &supply_refs,
        },
        work.budget,
    )?;
    let component = if mismatch.is_none() {
        if let Some(slot) = selected_slot {
            if CompositionRule::from_spelling(view.rule()) != Some(CompositionRule::AssumeGuarantee)
            {
                return Err(PackageMismatchRefusal::Selection);
            }
            work.visit()?;
            let at = *declared
                .get(slot)
                .ok_or(PackageMismatchRefusal::Selection)?;
            let selected = clauses.swap_remove(at);
            let target =
                view.component_subject(&selected.reference.component, work.budget.bounds(), work.budget.storage())?;
            if target.owner().admission_binding() != selected.owner.package().admission_binding() {
                return Err(PackageMismatchRefusal::Selection);
            }
            let model =
                root.model_context_bounded(std::slice::from_ref(&target), work.budget.bounds(), work.budget.storage())?;
            let mut forms = selected
                .owner
                .temporal_clause_forms_with_budget(&[selected.name], work.budget)?;
            if forms.len() != 1 {
                return Err(PackageMismatchRefusal::Selection);
            }
            let form = forms.pop().ok_or(PackageMismatchRefusal::Selection)?;
            work.visit()?;
            let same_model = match &form.over.1 {
                filament_exact::ValueType::Reference(actual) => {
                    let expected = model.identity();
                    if actual.owner_chain().len() != expected.owner_chain().len() {
                        false
                    } else {
                        let mut same = true;
                        for (actual, expected) in
                            actual.owner_chain().iter().zip(expected.owner_chain())
                        {
                            if !work.equal_text(actual.package(), expected.package())?
                                || !work.equal_text(actual.node(), expected.node())?
                            {
                                same = false;
                                break;
                            }
                        }
                        same
                    }
                }
                filament_exact::ValueType::Composite(actual) => actual == model.node(),
                _ => false,
            };
            if !same_model {
                return Err(PackageMismatchRefusal::Selection);
            }
            if form
                .property_form_bounded(work.budget.bounds(), work.budget.storage())?
                .is_none()
            {
                return Err(PackageMismatchRefusal::Selection);
            }
            Some(ComponentFacts {
                owner: selected.owner.package(),
                node: selected.reference.node,
            })
        } else {
            None
        }
    } else {
        None
    };
    Ok(Read {
        mismatch,
        component,
    })
}
