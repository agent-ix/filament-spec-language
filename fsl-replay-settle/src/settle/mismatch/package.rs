// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticated package facts for the existing declaration mismatch kernel.

use filament_contract_model::{
    CheckedComponentClause, CheckedEnvironmentSupplies, CheckedFairnessGranularity,
    CheckedFairnessKind, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{Identifier, NodeKey};
use fsl_package::{AnalysisView, BarePackage, CompositionMemberValue, CompositionView};
use fsl_package_base::wire_id::{StructuralKeyMaterializationError, StructuralKeys};
use fsl_semantics::check::{ClauseRef, CompositionRule};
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
    Fairness(#[from] fsl_package::BareFairnessRefusal),
    /// The selected clause's existing admitted form read refused.
    #[error(transparent)]
    Form(#[from] fsl_package::BareClauseFormRefusal),
    /// The selected clause's existing property classification refused.
    #[error(transparent)]
    Property(#[from] fsl_semantics::check::PackagePropertyRefusal),
    /// The existing exact comparison retained its native funding refusal.
    #[error("composition identity comparison refused: {0:?}")]
    Comparison(filament_exact::ValueFundingError<filament_contract_model::NativeJoinDeniedCharge>),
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
    /// The unchanged first unpaid work/storage charge and original locus.
    #[error("composition mismatch preparation exceeded {denied:?} at {locus:?}")]
    Native {
        /// Original denied charge, including attempted and consumed counters.
        denied: filament_contract_model::NativeJoinDeniedCharge,
        /// Original first-unpaid locus.
        locus: Option<NativeJoinLocus>,
        /// Original configured bound for that charge domain.
        configured_bound: u64,
    },
}

struct Work<'a> {
    budget: &'a mut NativeJoinBudget,
    locus: NativeJoinLocus,
}

impl Work<'_> {
    #[implements("FR-1051-AC-43")]
    fn charge(
        &mut self,
        kind: NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), PackageMismatchRefusal> {
        self.budget
            .accounted_charge(kind, amount, self.locus)
            .map_err(|denied| PackageMismatchRefusal::Native {
                denied,
                locus: self.budget.first_unpaid_locus(),
                configured_bound: match denied.kind {
                    NativeJoinChargeKind::Work => self.budget.work_limit(),
                    NativeJoinChargeKind::Storage => self.budget.storage_limit(),
                },
            })
    }
    fn visit(&mut self) -> Result<(), PackageMismatchRefusal> {
        self.charge(NativeJoinChargeKind::Work, 1)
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
            self.charge(
                NativeJoinChargeKind::Storage,
                1 + rows.len() as u128 + extra as u128,
            )?;
            rows.try_reserve_exact(extra)?;
        }
        Ok(())
    }
    #[implements("FR-1051-AC-43")]
    fn text(&mut self, text: &str) -> Result<String, PackageMismatchRefusal> {
        self.charge(NativeJoinChargeKind::Work, 1 + text.len() as u128)?;
        if !text.is_empty() {
            self.charge(NativeJoinChargeKind::Storage, 1 + text.len() as u128)?;
        }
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
        keys.try_key(key, self.budget, self.locus)
            .map_err(|error| match error {
                StructuralKeyMaterializationError::Wire(error) => error.into(),
                StructuralKeyMaterializationError::Allocation(error) => error.into(),
                StructuralKeyMaterializationError::Budget {
                    denied,
                    configured_bound,
                    locus,
                } => PackageMismatchRefusal::Native {
                    denied,
                    configured_bound,
                    locus,
                },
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
    let reference = view.clause_with_budget(target, work.budget)?;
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
    let fairness = owner.temporal_clause_constraints_with_budget(&name.declaration, work.budget)?;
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
    let read = read(root, claim, budget, Some(slot))?;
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
    let mut work = Work {
        budget,
        locus: NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "composition_mismatch_facts",
        },
    };
    if let Some(denied) = work.budget.first_unpaid() {
        return Err(PackageMismatchRefusal::Native {
            denied,
            locus: work.budget.first_unpaid_locus(),
            configured_bound: match denied.kind {
                NativeJoinChargeKind::Work => work.budget.work_limit(),
                NativeJoinChargeKind::Storage => work.budget.storage_limit(),
            },
        });
    }
    work.visit()?;
    if claim.origin() != &filament_exact::Origin::new(filament_exact::Role::new("claim"), 0) {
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
    let view = root.composition_with_budget(
        selected.ok_or(PackageMismatchRefusal::Selection)?,
        work.budget,
    )?;
    if root.package().admission_binding() != view.package().admission_binding()
        || view.source().occurrence.node() != claim.node()
        || CompositionRule::from_spelling(view.rule()).is_none()
    {
        return Err(PackageMismatchRefusal::Selection);
    }
    let count = view.member_count()?;
    if count != 0 {
        work.charge(NativeJoinChargeKind::Storage, 1 + count as u128)?;
    }
    let mut authored = Vec::new();
    authored.try_reserve_exact(count)?;
    // Member attribution and its owned source region are paid by this native
    // reader; move them instead of copying or reconstructing attribution.
    for member in view.members_with_budget(work.budget) {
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
    let components = fsl_semantics::check::strongly_connected_components(&successors, work.budget)?;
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
        let contexts = view.supply_contexts_with_budget(supply, work.budget)?;
        let context = root.model_context_with_budget(&contexts, work.budget)?;
        let operation = Identifier::new(work.text(&supply.operation)?)
            .map_err(|_| PackageMismatchRefusal::Selection)?;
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
                view.component_subject_with_budget(&selected.reference.component, work.budget)?;
            if target.owner().admission_binding() != selected.owner.package().admission_binding() {
                return Err(PackageMismatchRefusal::Selection);
            }
            let model =
                root.model_context_with_budget(std::slice::from_ref(&target), work.budget)?;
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
                filament_exact::ValueType::Composite(actual) => {
                    let locus = work.locus;
                    actual
                        .compare_with_funding(model.node(), &mut |request| {
                            let (kind, amount) = match request {
                                filament_exact::ValueFundingRequest::Work { units } => {
                                    (NativeJoinChargeKind::Work, u128::from(units))
                                }
                                filament_exact::ValueFundingRequest::InitializeInteger {
                                    previous_limbs32,
                                    initialized_limbs32,
                                } => (
                                    NativeJoinChargeKind::Storage,
                                    ((previous_limbs32 as u128 + initialized_limbs32 as u128)
                                        .div_ceil(2)
                                        - (previous_limbs32 as u128).div_ceil(2))
                                        * 8,
                                ),
                                filament_exact::ValueFundingRequest::InitializePayload {
                                    retention,
                                    initialized_bytes,
                                } => match retention {
                                    filament_exact::ValueRetention::Temporary => {
                                        (NativeJoinChargeKind::Work, initialized_bytes as u128)
                                    }
                                    filament_exact::ValueRetention::Kept => {
                                        (NativeJoinChargeKind::Storage, initialized_bytes as u128)
                                    }
                                },
                                filament_exact::ValueFundingRequest::Reserve { bytes } => {
                                    (NativeJoinChargeKind::Storage, bytes as u128)
                                }
                            };
                            work.budget.accounted_charge(kind, amount, locus)
                        })
                        .map_err(PackageMismatchRefusal::Comparison)?
                        .is_eq()
                }
                _ => false,
            };
            if !same_model {
                return Err(PackageMismatchRefusal::Selection);
            }
            if form.property_form_with_budget(work.budget)?.is_none() {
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
