// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-492 "Interface mismatch": the refutation of a composition by a
//! declared interface that is absent or weaker than a premise needs.
//!
//! The mismatch is decided from the checked declaration alone, never from a
//! result a request supplies, so the planner settles it and an analyze run
//! recomputes it to admit or refuse a provider's `interface-mismatch`
//! counterexample (FSpec FR-331). One order decides both, reason-major: the
//! first `absent` mismatch over the `rely` and `liveness-dependency` slots in
//! ascending slot order, and only when there is none the first `weaker` one
//! over the same slots.

use std::convert::Infallible;

use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinDeniedCharge, NativeJoinLocus,
    NativeJoinLocusSource,
};
use filament_exact::{Identifier, NodeKey};
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_semantics::check::{CheckedComposition, ClauseConstraint, ClauseRef, SlotRole};
use ix_trace_rs::implements;

pub(super) mod package;
pub use package::PackageMismatchRefusal;

/// The original declaration or output owner refused native mismatch issuance.
#[derive(Debug)]
pub enum MismatchSettlementRefusal {
    /// The occurrence is not this owner's original acyclic composition query.
    Selection,
    /// The supplied witness is not the declaration's first mismatch.
    Witness,
    /// Original typed package selection, native read or ledger refusal.
    Package(PackageMismatchRefusal),
    /// Retaining the newly issued terminal's original claim was refused.
    Retention {
        /// The independently computed declaration mismatch.
        original: InterfaceMismatch,
        /// The original invocation's first unpaid output charge.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
}

/// Recompute a source composition's declaration-only mismatch and issue its
/// terminal under that same checked owner and original claim. A supplied
/// mismatch is candidate data; it does not authorize a refutation.
#[implements("FR-289-AC-3", "FR-1051-AC-43", "FSpec-FR-492-AC-13")]
pub fn settle_source_interface_mismatch(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    package: &fsl_package::CheckedPackage,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    candidate: &InterfaceMismatch,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<crate::TerminalRecord, MismatchSettlementRefusal> {
    let composition = source_composition(package, claim)?;
    let original = interface_mismatch(composition).ok_or(MismatchSettlementRefusal::Witness)?;
    if &original != candidate {
        return Err(MismatchSettlementRefusal::Witness);
    }
    seal_mismatch(
        index,
        backend,
        Owner::Source(package),
        claim,
        original,
        output,
    )
    .map(|(record, _)| record)
}

#[implements("FR-289-AC-3", "FSpec-FR-492-AC-13")]
pub(super) fn source_composition<'a>(
    package: &'a fsl_package::CheckedPackage,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
) -> Result<&'a CheckedComposition, MismatchSettlementRefusal> {
    // Composition queries use the original claim occurrence, independently of
    // the declaration occurrence used by package emission.
    let expected = filament_exact::Origin::new(filament_exact::Role::new("claim"), 0);
    if claim.origin() != &expected {
        return Err(MismatchSettlementRefusal::Selection);
    }
    package
        .checker_record()
        .compositions()
        .iter()
        .find(|composition| composition.node() == claim.node())
        .filter(|composition| composition.cycles().is_empty())
        .ok_or(MismatchSettlementRefusal::Selection)
}

/// Issue the native planner's declaration-only mismatch from its checked
/// source selection, returning the actual computed witness for publication.
#[implements("FR-289-AC-3", "FR-1051-AC-43", "FSpec-FR-492-AC-13")]
pub fn settle_source_declared_mismatch(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    package: &fsl_package::CheckedPackage,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(crate::TerminalRecord, InterfaceMismatch), MismatchSettlementRefusal> {
    let original = interface_mismatch(source_composition(package, claim)?)
        .ok_or(MismatchSettlementRefusal::Witness)?;
    seal_mismatch(
        index,
        backend,
        Owner::Source(package),
        claim,
        original,
        output,
    )
}

/// Recompute a package composition's mismatch from its actual admitted owner
/// and original query, then compare the caller's candidate before issuance.
#[allow(
    clippy::too_many_arguments,
    reason = "original checked selection, candidate and distinct native/output owners"
)]
#[implements("FR-289-AC-3", "FR-1051-AC-43", "FR-940-AC-64", "FSpec-FR-492-AC-13")]
pub fn settle_package_interface_mismatch(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    package: &fsl_package::BarePackage<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    candidate: &InterfaceMismatch,
    budget: &mut NativeJoinBudget,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<crate::TerminalRecord, MismatchSettlementRefusal> {
    let original = package::check(package, claim, budget)
        .map_err(MismatchSettlementRefusal::Package)?
        .ok_or(MismatchSettlementRefusal::Witness)?;
    if &original != candidate {
        return Err(MismatchSettlementRefusal::Witness);
    }
    seal_mismatch(
        index,
        backend,
        Owner::Admitted(package.package()),
        claim,
        original,
        output,
    )
    .map(|(record, _)| record)
}

/// Issue the native planner's declaration-only mismatch from the actual byte
/// owner and cumulative native ledger, returning its computed witness.
#[implements("FR-289-AC-3", "FR-1051-AC-43", "FR-940-AC-64", "FSpec-FR-492-AC-13")]
pub fn settle_package_declared_mismatch(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    package: &fsl_package::BarePackage<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    budget: &mut NativeJoinBudget,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(crate::TerminalRecord, InterfaceMismatch), MismatchSettlementRefusal> {
    let original = package::check(package, claim, budget)
        .map_err(MismatchSettlementRefusal::Package)?
        .ok_or(MismatchSettlementRefusal::Witness)?;
    seal_mismatch(
        index,
        backend,
        Owner::Admitted(package.package()),
        claim,
        original,
        output,
    )
}

enum Owner<'a> {
    Source(&'a fsl_package::CheckedPackage),
    Admitted(&'a filament_contract_model::CheckedPackageV2),
}

#[implements("FR-289-AC-3", "FR-1051-AC-43")]
fn seal_mismatch(
    index: fsl_foundation::RequestIndex,
    backend: fsl_foundation::BackendId,
    owner: Owner<'_>,
    claim: &filament_semantic_value::provenance::OccurrenceKey,
    original: InterfaceMismatch,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(crate::TerminalRecord, InterfaceMismatch), MismatchSettlementRefusal> {
    use fsl_replay_base::proof_result::transfer_context::{TransferContextInput, TransferOwner};
    let package_bytes = match owner {
        Owner::Source(_) => 0,
        Owner::Admitted(package) => package.name().len(),
    };
    let retained = output.admit_work(1).and_then(|()| {
        output.admit_output_materialization(
            std::mem::size_of::<TransferContextInput>()
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(claim.origin().role().as_str().len())
                .saturating_add(package_bytes),
        )
    });
    if let Err(failure) = retained {
        return Err(MismatchSettlementRefusal::Retention { original, failure });
    }
    let context = std::sync::Arc::new(TransferContextInput {
        owner: match owner {
            Owner::Source(package) => TransferOwner::Source(package.shared_graph()),
            Owner::Admitted(package) => TransferOwner::Admitted {
                binding: package.admission_binding().clone(),
                package: package.name().to_owned(),
            },
        },
        claim: claim.clone(),
        kind: filament_checked::model::capability::Capability::Composition,
        contract: None,
        contract_query: None,
        initial: Vec::new(),
        universe_selectors: Vec::new(),
        universes: Vec::new(),
        documents: Vec::new(),
        abstract_initial: None,
        stutter_closure: false,
        label: fsl_replay_base::outcome::label::ItemLabel::Refuted,
        certification: None,
    });
    Ok((
        crate::settling::retain_transfer_context(
            crate::settling::refuted_record(index, backend, None),
            Some(context),
        ),
        original,
    ))
}

/// Why a declared interface does not meet a premise (FSpec FR-492 "Interface
/// mismatch").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MismatchReason {
    /// The declaration has no peer guarantee at the clause the premise names.
    Absent,
    /// The peer's declared guarantee is conditional on a fairness constraint
    /// the composition supplies nothing that implies.
    Weaker,
}

impl MismatchReason {
    /// The `reason` spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Absent => "absent",
            Self::Weaker => "weaker",
        }
    }
}

/// A declared interface mismatch: FSpec FR-331's `interface-mismatch`
/// counterexample, and the planner result's `mismatch` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InterfaceMismatch {
    /// The peer component `D`.
    pub component: String,
    /// The node of the peer guarantee's clause `H`.
    pub interface: NodeKey,
    /// The index, in the item's `premises`, of the slot that needs the peer.
    pub premise: usize,
    /// Why the interface does not meet it.
    pub reason: MismatchReason,
}

/// The first interface mismatch `composition` declares, in FSpec FR-492's
/// reason-major order; `None` when no premise names an absent or weaker
/// interface.
#[implements("FSpec-FR-492-AC-27", "FR-530-AC-23")]
pub fn interface_mismatch(composition: &CheckedComposition) -> Option<InterfaceMismatch> {
    let slots = composition.slots();
    let needs: Vec<_> = slots
        .iter()
        .filter(|slot| matches!(slot.role, SlotRole::Rely | SlotRole::LivenessDependency))
        .filter_map(|slot| {
            Some(MismatchNeed {
                premise: slot.index,
                peer: slot.on.as_ref()?,
            })
        })
        .collect();
    let declared: Vec<_> = composition
        .guarantees()
        .iter()
        .map(|row| &row.reference)
        .collect();
    let clauses: Vec<_> = composition
        .clauses()
        .iter()
        .map(|row| MismatchClauseFairness {
            peer: &row.reference,
            needed: &row.fairness,
        })
        .collect();
    // FSpec FR-176 "Fairness": the conclusion fairness is every `supplies`
    // constraint and every environment scheduling constraint.
    let environment =
        composition
            .environment()
            .iter()
            .filter_map(|member| match &member.supplies {
                fsl_semantics::check::Supplies::Fairness {
                    kind,
                    granularity,
                    context,
                    operation,
                } => Some(MismatchSupply {
                    context,
                    operation,
                    kind: *kind,
                    granularity: *granularity,
                }),
                fsl_semantics::check::Supplies::Assumption(_) => None,
            });
    let supplies: Vec<_> = composition
        .supplies()
        .iter()
        .map(|row| MismatchSupply {
            context: &row.context,
            operation: &row.operation,
            kind: row.kind,
            granularity: row.granularity,
        })
        .chain(environment)
        .collect();
    let facts = MismatchFacts {
        needs: &needs,
        declared: &declared,
        clauses: &clauses,
        supplies: &supplies,
    };
    let decision = match first_mismatch(facts, &mut Unmetered) {
        Ok(decision) => decision,
        Err(never) => match never {},
    };
    decision.map(|decision| InterfaceMismatch {
        component: decision.peer.component.clone(),
        interface: decision.peer.node.clone(),
        premise: decision.premise,
        reason: decision.reason,
    })
}

/// An authenticated peer interface needed by an original full premise slot.
#[derive(Clone, Copy)]
pub struct MismatchNeed<'a> {
    /// Index in the complete derived slot list, before filtering its roles.
    pub premise: usize,
    /// Complete component, clause name and structural clause identity.
    pub peer: &'a ClauseRef,
}

/// Actual fairness facts read for a peer clause.
#[derive(Clone, Copy)]
pub struct MismatchClauseFairness<'a> {
    /// Complete identity of the clause whose fairness was read.
    pub peer: &'a ClauseRef,
    /// The clause's own admitted constraints, in their retained order.
    pub needed: &'a [ClauseConstraint],
}

/// One actual composition `supplies` member, without source-only span data.
#[derive(Clone, Copy)]
pub struct MismatchSupply<'a> {
    /// Original structural identity of the operation's declaring context.
    pub context: &'a NodeKey,
    /// Original admitted operation identifier.
    pub operation: &'a Identifier,
    /// Supplied fairness kind.
    pub kind: FairnessKind,
    /// Supplied fairness granularity.
    pub granularity: FairnessGranularity,
}

/// Borrowed declaration facts, independent of requests or provider answers.
///
/// Adapters supply needs in original full-slot order, retain complete clause
/// identities, and include the conclusion fairness: every actual `supplies`
/// member and every environment scheduling constraint, never an environment
/// record or pool result. Package adapters must read complete authenticated
/// clause facts or return their typed projection refusal before calling this
/// API. An unread, unsupported or refused fact is never an empty fairness set.
/// The source checker's legacy absent-clause-facts case remains vacuously met.
#[derive(Clone, Copy)]
pub struct MismatchFacts<'a> {
    /// Peer needs in ascending original premise-slot order.
    pub needs: &'a [MismatchNeed<'a>],
    /// Actual declared guarantee interfaces.
    pub declared: &'a [&'a ClauseRef],
    /// Actual peer clause fairness rows.
    pub clauses: &'a [MismatchClauseFairness<'a>],
    /// The conclusion fairness (`supplies`, then environment scheduling
    /// constraints), with original context and operation identities.
    pub supplies: &'a [MismatchSupply<'a>],
}

/// A bounded interface decision stopped before an unpaid operation or copy.
#[derive(Debug, thiserror::Error)]
pub enum MismatchRefusal {
    /// The original cumulative native ledger denial, without a diagnostic allocation.
    #[error(
        "native mismatch charge denied: {denied:?} (bound {configured_bound}, locus {locus:?})"
    )]
    Native {
        /// Original first unpaid resource and attempted amount.
        denied: NativeJoinDeniedCharge,
        /// Original non-owning denial locus, including an earlier caller phase.
        locus: Option<NativeJoinLocus>,
        /// Original configured ceiling for the denied resource.
        configured_bound: u64,
    },
    /// The prepaid winning component string could not reserve storage.
    #[error(transparent)]
    Allocation(#[from] std::collections::TryReserveError),
}

/// Recompute the first declared mismatch from authenticated neutral facts.
///
/// Shares the source wrapper's reason-major decision: all absent interfaces
/// precede weaker fairness interfaces. Full clause identities and original
/// operation context/identifier pairs are compared before `strength_implies`.
/// This is independent of any canonical supplied-constraint fallback.
///
/// The caller pays its owned fact rows, names and structural-key conversions
/// before passing borrowed facts here. This function pays row visits and actual
/// identity/operation/strength comparisons, then only the winning output row
/// and component UTF-8 copy. The interface key is a shallow existing `NodeKey`
/// handle. No allowance is created or resumed.
///
/// # Errors
///
/// Returns the original native denial or paid string reservation failure.
/// Package read failures must remain typed adapter refusals, never missing facts
/// or `None`. Provider admission must compare the full independently recomputed
/// witness; this function accepts no claimed witness or authority Boolean.
#[implements("FSpec-FR-492-AC-27", "FSpec-FR-176-AC-12")]
pub fn interface_mismatch_over(
    facts: MismatchFacts<'_>,
    budget: &mut NativeJoinBudget,
) -> Result<Option<InterfaceMismatch>, MismatchRefusal> {
    let mut provision = Metered { budget };
    let Some(decision) = first_mismatch(facts, &mut provision)? else {
        return Ok(None);
    };
    provision.work(1, Some(decision.premise))?;
    provision.work(
        decision.peer.component.len() as u128,
        Some(decision.premise),
    )?;
    provision.charge(NativeJoinChargeKind::Storage, 1, Some(decision.premise))?;
    if !decision.peer.component.is_empty() {
        provision.charge(
            NativeJoinChargeKind::Storage,
            1 + decision.peer.component.len() as u128,
            Some(decision.premise),
        )?;
    }
    let mut component = String::new();
    component.try_reserve_exact(decision.peer.component.len())?;
    component.push_str(&decision.peer.component);
    Ok(Some(InterfaceMismatch {
        component,
        interface: decision.peer.node.clone(),
        premise: decision.premise,
        reason: decision.reason,
    }))
}

struct Decision<'a> {
    peer: &'a ClauseRef,
    premise: usize,
    reason: MismatchReason,
}

trait Provision {
    type Error;
    fn work(&mut self, amount: u128, premise: Option<usize>) -> Result<(), Self::Error>;
}

struct Unmetered;

impl Provision for Unmetered {
    type Error = Infallible;
    fn work(&mut self, _: u128, _: Option<usize>) -> Result<(), Self::Error> {
        Ok(())
    }
}

struct Metered<'a> {
    budget: &'a mut NativeJoinBudget,
}

impl Metered<'_> {
    fn charge(
        &mut self,
        kind: NativeJoinChargeKind,
        amount: u128,
        premise: Option<usize>,
    ) -> Result<(), MismatchRefusal> {
        let locus = NativeJoinLocus {
            source: premise.map_or(
                NativeJoinLocusSource::Package,
                NativeJoinLocusSource::AdapterRow,
            ),
            form: "composition_interface_mismatch",
        };
        self.budget
            .accounted_charge(kind, amount, locus)
            .map_err(|denied| MismatchRefusal::Native {
                denied,
                locus: self.budget.first_unpaid_locus(),
                configured_bound: match denied.kind {
                    NativeJoinChargeKind::Work => self.budget.work_limit(),
                    NativeJoinChargeKind::Storage => self.budget.storage_limit(),
                },
            })
    }
}

impl Provision for Metered<'_> {
    type Error = MismatchRefusal;
    fn work(&mut self, amount: u128, premise: Option<usize>) -> Result<(), Self::Error> {
        self.charge(NativeJoinChargeKind::Work, amount, premise)
    }
}

fn same_clause<P: Provision>(
    left: &ClauseRef,
    right: &ClauseRef,
    premise: usize,
    provision: &mut P,
) -> Result<bool, P::Error> {
    provision.work(1, Some(premise))?;
    if left.component != right.component {
        return Ok(false);
    }
    provision.work(1, Some(premise))?;
    if left.name != right.name {
        return Ok(false);
    }
    provision.work(1, Some(premise))?;
    Ok(left.node == right.node)
}

fn first_mismatch<'a, P: Provision>(
    facts: MismatchFacts<'a>,
    provision: &mut P,
) -> Result<Option<Decision<'a>>, P::Error> {
    // Even empty facts preserve an earlier caller denial before inspection.
    provision.work(1, None)?;
    for need in facts.needs {
        provision.work(1, Some(need.premise))?;
        let mut declared = false;
        for peer in facts.declared {
            provision.work(1, Some(need.premise))?;
            if same_clause(peer, need.peer, need.premise, provision)? {
                declared = true;
                break;
            }
        }
        if !declared {
            return Ok(Some(Decision {
                peer: need.peer,
                premise: need.premise,
                reason: MismatchReason::Absent,
            }));
        }
    }
    for need in facts.needs {
        provision.work(1, Some(need.premise))?;
        let mut clause = None;
        for row in facts.clauses {
            provision.work(1, Some(need.premise))?;
            if same_clause(row.peer, need.peer, need.premise, provision)? {
                clause = Some(row);
                break;
            }
        }
        // Preserve the source wrapper's legacy missing-clause-facts behavior.
        let Some(clause) = clause else {
            continue;
        };
        for needed in clause.needed {
            provision.work(1, Some(need.premise))?;
            let mut supplied = false;
            for candidate in facts.supplies {
                provision.work(1, Some(need.premise))?;
                provision.work(1, Some(need.premise))?;
                if *candidate.context != needed.context {
                    continue;
                }
                provision.work(1, Some(need.premise))?;
                if *candidate.operation != needed.operation {
                    continue;
                }
                provision.work(1, Some(need.premise))?;
                if strength_implies(
                    (candidate.kind, candidate.granularity),
                    (needed.constraint.kind(), needed.constraint.granularity()),
                ) {
                    supplied = true;
                    break;
                }
            }
            if !supplied {
                return Ok(Some(Decision {
                    peer: need.peer,
                    premise: need.premise,
                    reason: MismatchReason::Weaker,
                }));
            }
        }
    }
    Ok(None)
}

/// FSpec FR-380 "Fairness implication", the kind and granularity half: a
/// `strong` supplied constraint implies a `weak` or `strong` one and a `weak`
/// one only a `weak` one, and the granularity is equal or the needed
/// constraint is the `whole` form of a supplied `strong each` constraint. The
/// operation match is the caller's.
#[implements("FR-529-AC-3", "FR-1030-AC-13", "FSpec-FR-362-AC-9")]
pub fn strength_implies(
    (supplied_kind, supplied_granularity): (FairnessKind, FairnessGranularity),
    (needed_kind, needed_granularity): (FairnessKind, FairnessGranularity),
) -> bool {
    let kind_ok = supplied_kind == FairnessKind::Strong || needed_kind == FairnessKind::Weak;
    let granularity_ok = supplied_granularity == needed_granularity
        || (needed_granularity == FairnessGranularity::Whole
            && supplied_granularity == FairnessGranularity::Each
            && supplied_kind == FairnessKind::Strong);
    kind_ok && granularity_ok
}
