// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-151 dispatch linking (`filament.model.dispatch.single/v1`): candidate
//! family enumeration, per-subtype applicability, dominance and the linked
//! dispatch table.
//!
//! Scope decisions, recorded rather than left implicit:
//!
//! - This module performs **link-time linking only**. It does not implement
//!   `dispatch.select` (evaluating a receiver and choosing among a linked
//!   table at runtime) or precondition evaluation at call time (TC-196
//!   D01/D06): both need FR-146's expression evaluator, out of scope for
//!   `crate::model` — the same boundary [`crate::model::conformance`]'s
//!   module docs record.
//! - It does not build the FR-146 call graph or detect a `definition-cycle`
//!   through a dispatch edge (TC-196 D08): that needs the call graph itself,
//!   which nothing in this crate constructs. A caller with a real call graph
//!   can still use this module's linked table as one input to that check.
//! - `generalizationClosure` is not a [`crate::model::domain_package::DomainPackage`] or
//!   `DomainPackageRef` field: adding one would perturb every effective-view
//!   digest this rung already ships. [`link_dispatch`] takes it as an
//!   explicit parameter instead (TC-196 D05).
//! - Work-unit costs for `dispatch.candidate`/`dispatch.dominance` do not
//!   reproduce FR-151's exact per-type `f(T)` derivation-length formula, for
//!   the same reason [`crate::model::conformance`] does not for
//!   `conformance.axis`: computing it here would mean re-walking
//!   `normalize`'s derivation-fact accounting from this module. Every
//!   `dispatch.subtype`/`dispatch.candidate`/`dispatch.dominance` charge
//!   costs a flat one work unit; `dispatch.candidate` additionally sizes the
//!   real `dispatch_candidates` high-water counter, one per (subtype,
//!   candidate) charge in enumeration order, which is exact.
//! - Subtypes are enumerated in the order [`crate::model::normalize`]'s
//!   [`crate::model::normalize::EffectiveView`] already ships them:
//!   ascending by effective type identity. This module depends on that view
//!   for ordering and for the [`crate::model::index::ModelIndex`] it carries
//!   beside its package (redefinition/effect data and conformance come from
//!   that index, never from phase 4's exposure machinery, mirroring
//!   `conformance`'s independence from it).
#![allow(
    clippy::result_large_err,
    reason = "cold refusal path; ModelRefusalCause carries DeclarationKeys inline for typed model-admission failures"
)]

use std::collections::HashSet;

use crate::model::accounting::{
    StepVisit, NormalizationStage, ModelStepLimit, NormalizationLimitKind,
    NormalizationSteps, NormalizationVisitFailure,
};
use crate::model::index::ModelIndex;
use crate::model::normalize::{EffectiveView, ModelRefusal, ModelRefusalCause};
use filament_checked::key::DeclarationKey;
use fsl_foundation::diagnostic::Code;

/// Whether a [`filament_checked::model::domain_package::DomainPackageRef`]'s generalization graph
/// is closed. See the module docs: this is not a `DomainPackage` field.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneralizationClosure {
    /// Every generalization edge relevant to this operation is admitted.
    Closed,
    /// The graph is not known to be closed; linking cannot proceed.
    Open,
}

/// One strict dominance edge `dominant.owner` narrower than
/// `dominated.owner`, reported alongside an ambiguous subtype.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DominancePair {
    /// The dominating candidate's own original key.
    pub dominant: DeclarationKey,
    /// The dominated candidate's own original key.
    pub dominated: DeclarationKey,
}

/// One subtype that failed to link: `ambiguous_dispatch`/`no-applicable`
/// (zero applicable candidates) or `ambiguous_dispatch`/`multiple-undominated`
/// (several undominated applicable candidates).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SubtypeRefusal {
    /// The subtype this refusal is about.
    pub subtype: DeclarationKey,
    /// Always `Code::AmbiguousDispatch` (FR-151-AC-3 names it explicitly).
    pub code: Code,
    /// FR-151's cause tag: [`ModelRefusalCause::NoApplicable`] or
    /// [`ModelRefusalCause::MultipleUndominated`].
    pub cause: ModelRefusalCause,
    /// Every applicable candidate's own original key, in enumeration order.
    pub candidates: Vec<DeclarationKey>,
    /// Every strict dominance pair found among the applicable candidates
    /// (empty for `no-applicable`).
    pub dominance_pairs: Vec<DominancePair>,
}

/// A linked dispatch table: one entry per subtype, naming the unique
/// undominated candidate linked for it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DispatchTable {
    entries: Vec<(DeclarationKey, DeclarationKey)>,
}

impl DispatchTable {
    /// Every `(subtype, linked candidate)` entry, in subtype enumeration
    /// order.
    pub fn entries(&self) -> &[(DeclarationKey, DeclarationKey)] {
        &self.entries
    }

    /// The candidate linked for `subtype`, if this table has an entry for it.
    /// Matches on the full [`DeclarationKey`], never the display identity
    /// alone (finding #2): two subtypes sharing an identity but differing
    /// in revision must resolve independently, not "first identity match
    /// wins."
    pub fn linked_for(&self, subtype: &DeclarationKey) -> Option<&DeclarationKey> {
        self.entries
            .iter()
            .find(|(s, _)| s == subtype)
            .map(|(_, candidate)| candidate)
    }
}

/// `incomplete_population`/`unclosed-method-set`: an open generalization
/// closure has no dispatch table (TC-196 D05). Not a refusal — reported
/// before any dispatch charge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnclosedMethodSet {
    /// Always `Code::IncompletePopulation`.
    pub code: Code,
    /// Always [`ModelRefusalCause::UnclosedMethodSet`].
    pub cause: ModelRefusalCause,
    /// The operation this incomplete linking attempt was for.
    pub operation: DeclarationKey,
}

/// The substantive result of one successful linking pass.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DispatchLinkOutcome {
    /// Every subtype linked to a unique undominated candidate.
    Linked(DispatchTable),
    /// At least one subtype failed to link; every failing subtype, in
    /// enumeration order, and no dispatch table (linking is exhaustive: it
    /// still charges and reports every other subtype's outcome internally,
    /// but produces a table only when every subtype links).
    Ambiguous(Vec<SubtypeRefusal>),
}

/// The outcome of one [`link_dispatch`] attempt.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LinkCheckOutcome {
    /// Every dispatch charge was admitted; see the substantive
    /// [`DispatchLinkOutcome`].
    Completed(DispatchLinkOutcome),
    /// A real defect (a dangling operation reference, or a dominance walk
    /// reaching the caller's own configured `ancestor_steps` ceiling,
    /// ADR-011 §7.3) refused the check outright.
    Refused(ModelRefusal),
    /// A `ModelNormalizationLimitsV1` ceiling denied a charge mid-link: a
    /// meter counter, or `family_steps` in the family walk.
    Incomplete(fsl_foundation::stop_record::StopRecord),
    /// The caller's cancellation stopped linking.
    Stopped(filament_exact::Stop),
    /// The generalization closure was not [`GeneralizationClosure::Closed`].
    OpenClosure(UnclosedMethodSet),
}

impl From<NormalizationVisitFailure> for LinkCheckOutcome {
    fn from(failure: NormalizationVisitFailure) -> Self {
        match failure {
            NormalizationVisitFailure::Limit(limit) => Self::Incomplete(limit),
            NormalizationVisitFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// The `family_steps` count of one dispatch-family link: every `redefines`
/// edge the link's walks follow, the family enumeration and each
/// effective-precondition walk up a linked candidate's chain, together.
///
/// The ceiling is the caller's `family_steps`
/// ([`crate::model::accounting::ModelNormalizationLimits::family_steps`]),
/// used as given. Each distinct edge, keyed by the redefining member whose
/// `redefines` it is, is charged once, before the walk follows it, however
/// many walks follow it. The count is of edges, never of chain depth.
/// Following one edge more than the ceiling yields the caller-budget cause
/// used by the effective-precondition walk. Direct link outcomes project the
/// same denied charge as a typed incomplete normalization record.
pub struct FamilySteps<'a> {
    original: &'a DeclarationKey,
    limit: u64,
    followed: HashSet<DeclarationKey>,
}

impl<'a> FamilySteps<'a> {
    /// A fresh count for the link of `original` under `limit`.
    pub fn new(original: &'a DeclarationKey, limit: u64) -> Self {
        Self {
            original,
            limit,
            followed: HashSet::new(),
        }
    }

    /// Records the `redefines` edge of `redefining` before a walk follows it.
    pub fn visit(&mut self, redefining: &DeclarationKey) -> Result<(), ModelRefusal> {
        if self.followed.contains(redefining) {
            return Ok(());
        }
        if u64::try_from(self.followed.len()).map_or(true, |count| count >= self.limit) {
            return Err(self.exceeded());
        }
        self.followed.insert(redefining.clone());
        Ok(())
    }

    /// The refusal for the caller-budget path.
    pub fn exceeded(&self) -> ModelRefusal {
        ModelRefusal {
            code: Code::StageLimitExceeded,
            cause: ModelRefusalCause::family_steps(self.original.clone(), self.limit),
            detail: format!(
                "dispatch family for {} exceeded the family_steps limit of {}",
                self.original.node, self.limit
            ),
        }
    }

    /// The typed incomplete record for a direct dispatch-link outcome.
    pub(crate) fn incomplete(&self) -> fsl_foundation::stop_record::StopRecord {
        ModelStepLimit {
            limit_kind: NormalizationLimitKind::FamilySteps,
            limit: self.limit,
            actual: u128::try_from(self.followed.len())
                .unwrap_or(u128::MAX)
                .saturating_add(1),
        }
        .stop_record()
    }
}

/// The family of `original`: `original` itself together with every
/// redefining operation reaching it, by any chain of members' own inline
/// `redefines` property (`model-complete.md`:162), sorted ascending by
/// [`DeclarationKey`] for deterministic reporting. Bounded task stack, never
/// native recursion, over the domain package's own operation members. Each
/// `redefines` edge the walk follows into the family is charged to `steps`
/// before it is followed, one per redefiner admitted, so a linear chain of
/// `n` redefinitions below `original` costs `n` edges.
fn build_family(
    index: &ModelIndex,
    original: &DeclarationKey,
    steps: &mut FamilySteps<'_>,
) -> Result<Vec<DeclarationKey>, ModelRefusal> {
    let mut family = vec![original.clone()];
    let mut frontier: Vec<DeclarationKey> = vec![original.clone()];
    let mut visited: HashSet<DeclarationKey> = HashSet::new();
    visited.insert(original.clone());
    while let Some(target) = frontier.pop() {
        for operation in index.operations() {
            if operation.redefines.as_ref() == Some(&target)
                && visited.insert(operation.key.clone())
            {
                steps.visit(&operation.key)?;
                family.push(operation.key.clone());
                frontier.push(operation.key.clone());
            }
        }
    }
    family.sort();
    Ok(family)
}

/// Whether `p` (by its owner) strictly dominates `q`: `p`'s owner is a
/// proper descendant of `q`'s owner.
fn dominates(
    index: &ModelIndex,
    p_owner: &DeclarationKey,
    q_owner: &DeclarationKey,
    max_steps: u64,
) -> Result<bool, ModelRefusal> {
    if p_owner == q_owner {
        return Ok(false);
    }
    index.conforms(
        p_owner,
        q_owner,
        max_steps,
        fsl_foundation::Setting::ModelAncestorSteps,
    )
}

/// Links `original`'s dispatch family across every effective type `view`
/// admits, per `filament.model.dispatch.single/v1`. See the module docs for
/// this pass's exact scope (link-time only; no runtime selection, no
/// call-graph cycle detection). Reads the operations and the conformance
/// ancestry from `view`'s own [`EffectiveView::model_index`], so there is no
/// second package to pair with the view.
pub fn link_dispatch(
    view: &EffectiveView,
    original: &DeclarationKey,
    closure: GeneralizationClosure,
    meter: &mut NormalizationSteps,
) -> LinkCheckOutcome {
    let mut steps = FamilySteps::new(original, meter.limits().family_steps);
    link_dispatch_counted(view, original, closure, meter, &mut steps)
}

/// [`link_dispatch`] charging its family walk to `steps`, so a caller that
/// walks the family's `redefines` edges again shares one `family_steps`
/// count with the link.
pub fn link_dispatch_counted(
    view: &EffectiveView,
    original: &DeclarationKey,
    closure: GeneralizationClosure,
    meter: &mut NormalizationSteps,
    steps: &mut FamilySteps<'_>,
) -> LinkCheckOutcome {
    if matches!(closure, GeneralizationClosure::Open) {
        return LinkCheckOutcome::OpenClosure(UnclosedMethodSet {
            code: Code::IncompletePopulation,
            cause: ModelRefusalCause::UnclosedMethodSet,
            operation: original.clone(),
        });
    }

    let index = view.model_index();
    let Some(receiver_operation) = index.operation(original) else {
        return LinkCheckOutcome::Refused(ModelRefusal {
            code: Code::DanglingReference,
            cause: ModelRefusalCause::UnknownOriginal {
                original: original.clone(),
            },
            detail: format!("{} is not a declared operation member", original.node),
        });
    };
    let receiver_type = receiver_operation.owner.clone();

    let family = match build_family(index, original, steps) {
        Ok(family) => family,
        Err(refusal) if matches!(&refusal.cause, ModelRefusalCause::FamilySteps { .. }) => {
            return LinkCheckOutcome::Incomplete(steps.incomplete());
        }
        Err(refusal) => return LinkCheckOutcome::Refused(refusal),
    };
    let mut candidates: Vec<DeclarationKey> = family
        .into_iter()
        .filter(|member| index.operation(member).is_some_and(|op| op.has_body))
        .collect();
    candidates.sort();

    // Every effective type conforming to the receiver type, in ascending
    // effective-identity order (the view's own order): type-level entries
    // only, filtered by domain-package-level conformance to `receiver_type`.
    let mut subtypes: Vec<DeclarationKey> = Vec::new();
    for entry in view.declarations() {
        if !entry.is_type() {
            continue; // a member entry, not a type entry.
        }
        let candidate_subtype = entry.original();
        if index.is_abstract(candidate_subtype) {
            continue; // D05: an abstract subtype is never a dispatch target.
        }
        match index.conforms(
            candidate_subtype,
            &receiver_type,
            meter.limits().ancestor_steps,
            fsl_foundation::Setting::ModelAncestorSteps,
        ) {
            Ok(true) => subtypes.push(candidate_subtype.clone()),
            Ok(false) => {}
            Err(refusal) => return LinkCheckOutcome::Refused(refusal),
        }
    }

    let mut candidate_charges: u64 = 0;
    let mut table: Vec<(DeclarationKey, DeclarationKey)> = Vec::new();
    let mut refusals: Vec<SubtypeRefusal> = Vec::new();

    for subtype in &subtypes {
        if let Err(incomplete) =
            meter.visit(StepVisit::new(NormalizationStage::DispatchSubtype))
        {
            return incomplete.into();
        }

        let mut applicable: Vec<DeclarationKey> = Vec::new();
        for candidate in &candidates {
            candidate_charges += 1;
            if let Err(incomplete) = meter.visit(
                StepVisit::new(NormalizationStage::DispatchCandidate).size(
                    NormalizationLimitKind::DispatchCandidates,
                    candidate_charges,
                ),
            ) {
                return incomplete.into();
            }
            let Some(candidate_record) = index.operation(candidate) else {
                return LinkCheckOutcome::Refused(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownCandidate {
                        candidate: candidate.clone(),
                    },
                    detail: format!("{} is not a declared operation member", candidate.node),
                });
            };
            let candidate_owner = &candidate_record.owner;
            match index.conforms(
                subtype,
                candidate_owner,
                meter.limits().ancestor_steps,
                fsl_foundation::Setting::ModelAncestorSteps,
            ) {
                Ok(true) => applicable.push(candidate.clone()),
                Ok(false) => {}
                Err(refusal) => return LinkCheckOutcome::Refused(refusal),
            }
        }

        if applicable.is_empty() {
            refusals.push(SubtypeRefusal {
                subtype: subtype.clone(),
                code: Code::AmbiguousDispatch,
                cause: ModelRefusalCause::NoApplicable,
                candidates: Vec::new(),
                dominance_pairs: Vec::new(),
            });
            continue;
        }

        if applicable.len() == 1 {
            table.push((subtype.clone(), applicable[0].clone()));
            continue;
        }

        if let Err(incomplete) =
            meter.visit(StepVisit::new(NormalizationStage::DispatchDominance))
        {
            return incomplete.into();
        }
        let mut dominance_pairs: Vec<DominancePair> = Vec::new();
        let mut dominated: HashSet<DeclarationKey> = HashSet::new();
        for p in &applicable {
            let Some(p_record) = index.operation(p) else {
                return LinkCheckOutcome::Refused(ModelRefusal {
                    code: Code::DanglingReference,
                    cause: ModelRefusalCause::UnknownCandidate {
                        candidate: p.clone(),
                    },
                    detail: format!("{} is not a declared operation member", p.node),
                });
            };
            let p_owner = &p_record.owner;
            for q in &applicable {
                if p == q {
                    continue;
                }
                let Some(q_record) = index.operation(q) else {
                    return LinkCheckOutcome::Refused(ModelRefusal {
                        code: Code::DanglingReference,
                        cause: ModelRefusalCause::UnknownCandidate {
                            candidate: q.clone(),
                        },
                        detail: format!("{} is not a declared operation member", q.node),
                    });
                };
                let q_owner = &q_record.owner;
                match dominates(index, p_owner, q_owner, meter.limits().ancestor_steps) {
                    Ok(true) => {
                        dominance_pairs.push(DominancePair {
                            dominant: p.clone(),
                            dominated: q.clone(),
                        });
                        dominated.insert(q.clone());
                    }
                    Ok(false) => {}
                    Err(refusal) => return LinkCheckOutcome::Refused(refusal),
                }
            }
        }
        let undominated: Vec<DeclarationKey> = applicable
            .iter()
            .filter(|c| !dominated.contains(*c))
            .cloned()
            .collect();

        if undominated.len() == 1 {
            table.push((subtype.clone(), undominated[0].clone()));
        } else {
            refusals.push(SubtypeRefusal {
                subtype: subtype.clone(),
                code: Code::AmbiguousDispatch,
                cause: ModelRefusalCause::MultipleUndominated,
                candidates: applicable,
                dominance_pairs,
            });
        }
    }

    if refusals.is_empty() {
        LinkCheckOutcome::Completed(DispatchLinkOutcome::Linked(DispatchTable {
            entries: table,
        }))
    } else {
        LinkCheckOutcome::Completed(DispatchLinkOutcome::Ambiguous(refusals))
    }
}
