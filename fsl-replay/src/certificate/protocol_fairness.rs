// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-217, FR-339 and FSpec FR-430 (ADR-027 PA-1, PA-2): the checker's own
//! reading of a protocol fairness set over protocol transition identities.
//!
//! [`class_of`] gives the class of a transition under one member and
//! [`protocol_constraints`] resolves a set to the fairness kernels'
//! constraints. The checker derives both itself from the member's target,
//! granularity and kind, and from the transition's identity and the visibility
//! loads it observed; it does not call the producer's class derivation or its
//! constraint resolution. The constraint order is the specified one: members
//! in set order, each member's classes in class order (`Whole` before
//! `Application` before `Thread`), and the visibility pairs of an `ra` member
//! last (FSpec FR-339 "Protocol subjects").

use std::collections::{BTreeMap, BTreeSet};

use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::memory::MemoryModelName;
use fsl_eval::fairness::{Constraint, Identity, Obligation};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolFairness, ProtocolSystem, ProtocolTarget, ProtocolTransition, StepKind,
};
use fsl_eval::simulation::{ConstraintError, SubjectSystem, TransitionNumbering};
use ix_trace_rs::implements;

use crate::certificate::fairness::enablement_constraint;
use crate::refinement::ProtocolClassKey;

/// Whether `member` is the visibility member of the `ra` model.
fn is_ra_visibility(member: &ProtocolFairness) -> bool {
    matches!(
        member.target(),
        ProtocolTarget::Visibility {
            model: MemoryModelName::Ra
        }
    )
}

/// The class `transition` belongs to under `member` (ADR-027 PA-1, PA-2);
/// `None` when it belongs to none.
#[implements("FR-217-AC-4", "FR-217-AC-7")]
pub(crate) fn class_of(
    member: &ProtocolFairness,
    transition: &ProtocolTransition,
) -> Option<ProtocolClassKey> {
    let each = member.granularity() == FairnessGranularity::Each;
    match member.target() {
        ProtocolTarget::Operation { name } => {
            let application = transition.applied_application()?;
            (application.operation() == name).then(|| {
                if each {
                    ProtocolClassKey::Application(application.clone())
                } else {
                    ProtocolClassKey::Whole
                }
            })
        }
        ProtocolTarget::MemoryStep {
            model,
            step,
            parallel,
            branch,
        } => {
            let identity = transition.memory_step()?;
            let owns = identity.model == *model
                && identity.step == *step
                && identity.thread.steps.last().is_some_and(|last| {
                    last.node() == Some(parallel.as_str()) && last.branch() == Some(branch.as_str())
                });
            owns.then(|| {
                if each {
                    ProtocolClassKey::Thread(identity.thread.clone())
                } else {
                    ProtocolClassKey::Whole
                }
            })
        }
        ProtocolTarget::Visibility { .. } => None,
        ProtocolTarget::AttemptNode { node } => {
            (transition.node() == Some(node.as_str())).then(|| {
                if each {
                    transition
                        .application()
                        .cloned()
                        .map_or(ProtocolClassKey::Whole, ProtocolClassKey::Application)
                } else {
                    ProtocolClassKey::Whole
                }
            })
        }
        ProtocolTarget::CompensationTemplate { template } => {
            if !matches!(transition.kind(), StepKind::CAttempt | StepKind::CEnd) {
                return None;
            }
            let thread = transition.thread()?;
            let owns =
                thread.steps.last().and_then(|step| step.template()) == Some(template.as_str());
            owns.then(|| {
                if each {
                    ProtocolClassKey::Thread(thread.clone())
                } else {
                    ProtocolClassKey::Whole
                }
            })
        }
        ProtocolTarget::Root | ProtocolTarget::Branch { .. } => {
            let thread = transition.thread()?;
            let holds = match (member.target(), thread.steps.last()) {
                (ProtocolTarget::Root, None) => true,
                (ProtocolTarget::Branch { parallel, branch }, Some(step)) => {
                    step.node() == Some(parallel.as_str()) && step.branch() == Some(branch.as_str())
                }
                _ => false,
            };
            holds.then(|| {
                if each {
                    ProtocolClassKey::Thread(thread.clone())
                } else {
                    ProtocolClassKey::Whole
                }
            })
        }
    }
}

/// The fairness kernels' constraints of `fairness` over `transitions`, the
/// protocol transition identities a graph or a loop holds, numbered by
/// `identity`, each with the index of the member it comes from: a `whole`
/// member is one constraint over its class, an `each` member one per class
/// any of `transitions` is in, in class order (ADR-018 FA-1, PA-1). The
/// visibility pairs of an `ra` member follow every other constraint (FR-339):
/// one per (thread, location) pair in ascending identity bytes, over the
/// loads the transitions observed, fresh when they read the mo-last message
/// (ADR-025 MF-2).
///
/// # Errors
///
/// The error `identity` returns.
#[implements("FR-217-AC-4", "FR-217-AC-7", "FR-339-AC-1")]
pub(crate) fn protocol_constraints<E>(
    fairness: &[ProtocolFairness],
    transitions: &[ProtocolTransition],
    identity: impl Fn(&ProtocolTransition) -> Result<Identity, E>,
) -> Result<Vec<(usize, Constraint)>, E> {
    let mut constraints = Vec::new();
    let mut visibility = Vec::new();
    for (index, member) in fairness.iter().enumerate() {
        if is_ra_visibility(member) {
            type Pair = (BTreeSet<Identity>, BTreeSet<Identity>);
            let mut pairs: BTreeMap<(Vec<u8>, Vec<u8>), Pair> = BTreeMap::new();
            for transition in transitions {
                for read in transition.visibility_reads() {
                    let load = identity(transition)?;
                    let pair = pairs
                        .entry((read.thread.clone(), read.location.clone()))
                        .or_default();
                    pair.0.insert(load);
                    if read.fresh {
                        pair.1.insert(load);
                    }
                }
            }
            for (mut loads, fresh) in pairs.into_values() {
                loads.extend(fresh.iter().copied());
                visibility.push((
                    index,
                    Constraint {
                        members: fresh,
                        obligation: Obligation::Visibility { loads },
                    },
                ));
            }
            continue;
        }
        let kind: FairnessKind = member.kind();
        let mut classes: BTreeMap<ProtocolClassKey, Vec<Identity>> = BTreeMap::new();
        match member.granularity() {
            FairnessGranularity::Whole => {
                classes.insert(ProtocolClassKey::Whole, Vec::new());
            }
            FairnessGranularity::Each => {
                if let ProtocolTarget::MemoryStep {
                    parallel, branch, ..
                } = member.target()
                {
                    for transition in transitions {
                        let Some(thread) = transition.thread() else {
                            continue;
                        };
                        if thread.steps.last().is_some_and(|step| {
                            step.node() == Some(parallel.as_str())
                                && step.branch() == Some(branch.as_str())
                        }) {
                            classes
                                .entry(ProtocolClassKey::Thread(thread.clone()))
                                .or_default();
                        }
                    }
                }
            }
        }
        for transition in transitions {
            if let Some(class) = class_of(member, transition) {
                classes
                    .entry(class)
                    .or_default()
                    .push(identity(transition)?);
            }
        }
        for members in classes.into_values() {
            constraints.push((index, enablement_constraint(kind, members)));
        }
    }
    // FR-339 "Protocol subjects": the visibility pairs come last.
    constraints.extend(visibility);
    Ok(constraints)
}

/// A subject whose clause constraints the closure checker resolves: a model
/// subject by its own FR-123 reading, a protocol subject by this module's
/// reading of its fairness set.
pub(crate) trait ClauseConstraints: SubjectSystem {
    /// FR-339: the kernels' resolved constraints of a clause's `authored`
    /// fairness over `transitions`, numbered by `identity`.
    ///
    /// # Errors
    ///
    /// [`ConstraintError`] when a constraint does not resolve or a transition
    /// is not numbered.
    fn resolve(
        &self,
        authored: &[FairnessConstraint],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError>;
}

impl ClauseConstraints for ModelSystem<'_> {
    fn resolve(
        &self,
        authored: &[FairnessConstraint],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError> {
        SubjectSystem::clause_constraints(self, authored, transitions, identity)
    }
}

impl<M: MemoryModel> ClauseConstraints for ProtocolSystem<'_, M> {
    fn resolve(
        &self,
        authored: &[FairnessConstraint],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError> {
        let members = self.fairness_set(authored)?;
        Ok(protocol_constraints(&members, transitions, |transition| {
            identity(transition)?.ok_or(ConstraintError::Unnumbered)
        })?
        .into_iter()
        .map(|(_, constraint)| constraint)
        .collect())
    }
}
