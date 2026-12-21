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

use filament_checked::model::protocol::CheckedProtocol;
use filament_checked::model::protocol::CheckedScheduling;
use filament_checked::model::protocol::ControlStep;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_checked::model::protocol::{CheckedProtocolFairness, CheckedProtocolTarget};
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity, FairnessKind};
use filament_semantic_value::memory::MemoryModelName;
use fsl_eval::fairness::{Constraint, Identity, Obligation};
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::{ModelSystem, ProtocolDefinition};
use fsl_eval::simulation::protocol::{
    FairnessOrigin, MemoryBranch, MemoryModel, ProtocolFairness, ProtocolFairnessError,
    ProtocolSystem, ProtocolTarget, ProtocolTransition, ResolvedMemory, StepKind,
};
use fsl_eval::simulation::{ConstraintError, SubjectSystem, TransitionNumbering};
use fsl_package_read::protocol_view::{ControlBody, ProtocolExecutionView, Scheduling};
use ix_trace_rs::implements;

use crate::certificate::fairness::enablement_constraint;
use crate::certificate::subject::SubjectPackage;
use fsl_replay_base::proof_result::assumption_witness::ProtocolClassKey;
use fsl_semantics::model::object_environment::StepPosition;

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
#[implements("FR-212-AC-3", "FR-217-AC-4", "FR-217-AC-7")]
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
#[implements("FR-217-AC-4", "FR-217-AC-7")]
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

/// What the checker rebuilds a protocol's fairness set from: the protocol and
/// the resolved memory of its own checked subject. It never reads a payload or
/// a value the producer built.
#[derive(Clone)]
pub(crate) struct FairnessInputs {
    protocol: String,
    memory: ResolvedMemory,
}

impl FairnessInputs {
    /// The inputs of `protocol` over `memory`.
    pub(crate) fn new(protocol: String, memory: ResolvedMemory) -> Self {
        Self { protocol, memory }
    }

    /// The inputs of the checked `subject`.
    pub(crate) fn of(subject: &ProtocolSubject<'_>) -> Self {
        Self {
            protocol: subject.protocol.clone(),
            memory: subject.memory.clone(),
        }
    }
}

/// A member of `kind` and `granularity` over `target` from `origin`.
fn member(
    kind: FairnessKind,
    target: ProtocolTarget,
    granularity: FairnessGranularity,
    origin: FairnessOrigin,
) -> ProtocolFairness {
    ProtocolFairness::new(kind, target, granularity, origin)
}

/// Reject an authored target qualified for a different protocol on either
/// source or admitted-package route (FR-212-AC-3).
#[implements("FR-212-AC-3")]
fn require_target_protocol(
    protocol: ProtocolRouteName<'_>,
    constraint: &CheckedProtocolFairness,
) -> Result<(), ProtocolFairnessError> {
    if constraint.protocol() == protocol.as_str() {
        Ok(())
    } else {
        Err(ProtocolFairnessError::UnknownProtocolTarget {
            name: constraint.protocol().to_owned(),
        })
    }
}

#[derive(Clone, Copy)]
enum ProtocolRoute<'a> {
    Source(&'a CheckedProtocol),
    Package {
        view: &'a ProtocolExecutionView<'a>,
        admitted: Option<&'a filament_contract_model::CheckedPackageV2>,
    },
}

#[derive(Clone, Copy, Debug)]
enum ProtocolRouteName<'a> {
    Source(&'a str),
    Package(&'a str),
}

impl<'a> ProtocolRouteName<'a> {
    fn as_str(self) -> &'a str {
        match self {
            Self::Source(name) | Self::Package(name) => name,
        }
    }
}

impl ProtocolRoute<'_> {
    fn name(&self) -> ProtocolRouteName<'_> {
        match self {
            Self::Source(protocol) => ProtocolRouteName::Source(protocol.name()),
            Self::Package { view, .. } => ProtocolRouteName::Package(&view.name),
        }
    }
}

/// The `fair weak whole` scheduler constraint over `target` (ADR-027 PA-3).
fn scheduler(target: ProtocolTarget) -> ProtocolFairness {
    member(
        FairnessKind::Weak,
        target,
        FairnessGranularity::Whole,
        FairnessOrigin::Scheduler,
    )
}

/// The branch `branch` of the `parallel` at `parallel`.
fn branch_target(parallel: &str, branch: &str) -> ProtocolTarget {
    ProtocolTarget::Branch {
        parallel: parallel.to_owned(),
        branch: branch.to_owned(),
    }
}

/// The fairness set of a clause whose authored operation constraints are
/// `authored` and authored protocol targets `targets`, over the protocol of
/// `inputs` as `system` steps it (FSpec FR-430): the authored members, the
/// scheduler constraints unless the protocol declares `scheduling
/// adversarial` (one per branch of each `parallel`, one over the root, one per
/// compensation template) and the `memory` members of the models that govern
/// its `parallel`s, each once, in ascending JCS bytes. The checker reads the
/// protocol from the system's checked input and the governing models from the
/// subject's resolved memory.
///
/// # Errors
///
/// [`ProtocolFairnessError`] when an authored operation is not one the model
/// applies, a protocol target does not resolve, or a member has no canonical
/// encoding.
#[implements("FR-212-AC-3", "FR-217-AC-4", "FR-217-AC-7", "FR-940-AC-74")]
pub(crate) fn fairness_set<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    inputs: &FairnessInputs,
    authored: &[FairnessConstraint],
    targets: &[CheckedProtocolFairness],
) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
    let unresolved = || ProtocolFairnessError::UnknownProtocolTarget {
        name: inputs.protocol.clone(),
    };
    let input = system.model().input();
    let definition = input
        .protocol_definition(&inputs.protocol)
        .ok_or_else(unresolved)?;
    let mut members = Vec::new();
    let operations = |members: &mut Vec<ProtocolFairness>| {
        for constraint in authored {
            let operation = constraint.operation();
            let name = system
                .model()
                .operation_text(operation.declaring_type(), operation.name())
                .ok_or_else(|| ProtocolFairnessError::UnknownOperation {
                    name: operation.name().to_owned(),
                })?;
            members.push(member(
                constraint.kind(),
                ProtocolTarget::Operation {
                    name: name.to_owned(),
                },
                constraint.granularity(),
                FairnessOrigin::Authored,
            ));
        }
        Ok(())
    };
    let branches = match &definition {
        ProtocolDefinition::Source(protocol) => {
            operations(&mut members)?;
            for constraint in targets {
                members.push(member(
                    constraint.kind(),
                    route_target(ProtocolRoute::Source(protocol), constraint)?,
                    constraint.granularity(),
                    FairnessOrigin::Authored,
                ));
            }
            members.extend(route_scheduler(ProtocolRoute::Source(protocol))?);
            let governing = inputs
                .memory
                .governing(protocol)
                .map_err(|_| unresolved())?;
            route_branches(ProtocolRoute::Source(protocol), &governing)
        }
        ProtocolDefinition::Package(view) => {
            operations(&mut members)?;
            for constraint in targets {
                members.push(member(
                    constraint.kind(),
                    route_target(
                        ProtocolRoute::Package {
                            view,
                            admitted: input.admitted_package(),
                        },
                        constraint,
                    )?,
                    constraint.granularity(),
                    FairnessOrigin::Authored,
                ));
            }
            members.extend(route_scheduler(ProtocolRoute::Package {
                view,
                admitted: input.admitted_package(),
            })?);
            let governing = inputs
                .memory
                .governing_package(view)
                .map_err(|_| unresolved())?;
            route_branches(
                ProtocolRoute::Package {
                    view,
                    admitted: input.admitted_package(),
                },
                &governing,
            )
        }
    };
    members.extend(system.memory().fairness(&branches));
    let mut keyed: BTreeMap<Vec<u8>, ProtocolFairness> = BTreeMap::new();
    for member in members {
        let bytes = filament_canonical::to_vec(&member, filament_canonical::Limits::new(u64::MAX))
            .map_err(|error| ProtocolFairnessError::Encoding(error.to_string()))?;
        keyed.entry(bytes).or_insert(member);
    }
    Ok(keyed.into_values().collect())
}

#[implements("FR-212-AC-3", "FR-940-AC-74")]
fn route_target(
    route: ProtocolRoute<'_>,
    constraint: &CheckedProtocolFairness,
) -> Result<ProtocolTarget, ProtocolFairnessError> {
    let unknown = || ProtocolFairnessError::UnknownProtocolTarget {
        name: constraint.protocol().to_owned(),
    };
    require_target_protocol(route.name(), constraint)?;
    Ok(match constraint.target() {
        CheckedProtocolTarget::Root => ProtocolTarget::Root,
        CheckedProtocolTarget::AttemptNode { node } => {
            let control_path = match route {
                ProtocolRoute::Source(protocol) => protocol
                    .controls()
                    .control(ProtocolNodeId::new(node.index()))
                    .map(|control| control.path().join("/")),
                ProtocolRoute::Package { view, .. } => {
                    let control = view
                        .controls
                        .iter()
                        .find(|control| control.id.index() == node.index());
                    if control.is_some_and(|control| {
                        control.operation
                            != fsl_package_read::protocol_view::ControlOperation::Attempt
                    }) {
                        return Err(unknown());
                    }
                    control.map(|control| control.path.join("/"))
                }
            }
            .ok_or_else(unknown)?;
            ProtocolTarget::AttemptNode { node: control_path }
        }
        CheckedProtocolTarget::Branch { parallel, branch } => {
            let parallel_path = match route {
                ProtocolRoute::Source(protocol) => protocol
                    .controls()
                    .control(ProtocolNodeId::new(parallel.index()))
                    .map(|control| control.path().join("/")),
                ProtocolRoute::Package { view, .. } => {
                    let control = view
                        .controls
                        .iter()
                        .find(|control| control.id.index() == parallel.index())
                        .ok_or_else(unknown)?;
                    let ControlBody::Parallel { branches, .. } = &control.body else {
                        return Err(unknown());
                    };
                    if !branches.iter().any(|(label, _)| *label == branch) {
                        return Err(unknown());
                    }
                    Some(control.path.join("/"))
                }
            }
            .ok_or_else(unknown)?;
            branch_target(&parallel_path, branch)
        }
        CheckedProtocolTarget::CompensationTemplate { index } => {
            let template = match route {
                ProtocolRoute::Source(protocol) => protocol
                    .obligations()
                    .compensations()
                    .get(*index)
                    .map(|compensation| format!("{}::{}", protocol.name(), compensation.name())),
                ProtocolRoute::Package { view, admitted } => {
                    let package = admitted.ok_or_else(unknown)?;
                    let declarations =
                        fsl_package_read::protocol_view::compensation_declarations(package, view)
                            .map_err(|_| unknown())?;
                    let name = declarations
                        .get(*index)
                        .and_then(|node| node.declaration.as_ref())
                        .and_then(|declaration| declaration.qualified_name.last())
                        .ok_or_else(unknown)?;
                    Some(format!("{}::{name}", view.name))
                }
            }
            .ok_or_else(unknown)?;
            ProtocolTarget::CompensationTemplate { template }
        }
    })
}

/// The source and package scheduler members under the same FR-212 rule.
#[implements("FR-212-AC-3", "FR-940-AC-74")]
fn route_scheduler(
    route: ProtocolRoute<'_>,
) -> Result<Vec<ProtocolFairness>, ProtocolFairnessError> {
    let adversarial = match route {
        ProtocolRoute::Source(protocol) => protocol.scheduling() == CheckedScheduling::Adversarial,
        ProtocolRoute::Package { view, .. } => {
            view.protocol.scheduling() == Some(Scheduling::Adversarial)
        }
    };
    if adversarial {
        return Ok(Vec::new());
    }
    let mut members = vec![scheduler(ProtocolTarget::Root)];
    match route {
        ProtocolRoute::Source(protocol) => {
            let tree = &protocol.controls();
            for control in tree.controls() {
                if control.step() != ControlStep::Parallel {
                    continue;
                }
                let parallel = control.path().join("/");
                for child in control
                    .children()
                    .iter()
                    .filter_map(|node| tree.control(*node))
                {
                    if child.step() == ControlStep::Branch {
                        members.push(scheduler(branch_target(&parallel, child.name())));
                    }
                }
            }
            for compensation in protocol.obligations().compensations() {
                members.push(scheduler(ProtocolTarget::CompensationTemplate {
                    template: format!("{}::{}", protocol.name(), compensation.name()),
                }));
            }
        }
        ProtocolRoute::Package { view, admitted } => {
            for control in &view.controls {
                if let ControlBody::Parallel { branches, .. } = &control.body {
                    let parallel = control.path.join("/");
                    for (label, _) in branches {
                        members.push(scheduler(branch_target(&parallel, label)));
                    }
                }
            }
            for compensation in view.protocol.compensations() {
                let name = admitted
                    .and_then(|package| {
                        package
                            .resolved_graph()
                            .nodes
                            .iter()
                            .find(|node| &node.node_id == *compensation)
                    })
                    .and_then(|node| node.declaration.as_ref())
                    .and_then(|declaration| declaration.qualified_name.last())
                    .ok_or_else(|| ProtocolFairnessError::UnknownProtocolTarget {
                        name: view.name.clone(),
                    })?;
                members.push(scheduler(ProtocolTarget::CompensationTemplate {
                    template: format!("{}::{name}", view.name),
                }));
            }
        }
    }
    Ok(members)
}

/// The source and package branches governed by `memory`, under the same rule.
#[implements("FR-212-AC-3", "FR-940-AC-74")]
fn route_branches(
    route: ProtocolRoute<'_>,
    governing: &BTreeMap<ProtocolNodeId, MemoryModelName>,
) -> Vec<MemoryBranch> {
    let mut branches = Vec::new();
    match route {
        ProtocolRoute::Source(protocol) => {
            let tree = &protocol.controls();
            for control in tree.controls() {
                if control.step() != ControlStep::Parallel {
                    continue;
                }
                let Some(model) = governing.get(&control.node()) else {
                    continue;
                };
                let parallel = control.path().join("/");
                for child in control
                    .children()
                    .iter()
                    .filter_map(|node| tree.control(*node))
                {
                    if child.step() == ControlStep::Branch {
                        branches.push(MemoryBranch {
                            model: *model,
                            parallel: parallel.clone(),
                            branch: child.name().to_owned(),
                        });
                    }
                }
            }
        }
        ProtocolRoute::Package { view, .. } => {
            for control in &view.controls {
                let (
                    Some(model),
                    ControlBody::Parallel {
                        branches: labels, ..
                    },
                ) = (governing.get(&control.id), &control.body)
                else {
                    continue;
                };
                let parallel = control.path.join("/");
                for (label, _) in labels {
                    branches.push(MemoryBranch {
                        model: *model,
                        parallel: parallel.clone(),
                        branch: (*label).to_owned(),
                    });
                }
            }
        }
    }
    branches
}

/// A subject whose clause constraints the closure checker resolves: a model
/// subject by its own FR-123 reading, a protocol subject by this module's
/// reading of its fairness set.
pub(crate) trait ClauseConstraints: SubjectSystem {
    /// What the subject's constraints are resolved from beside the system.
    type Context;

    /// FR-339: the kernels' resolved constraints of a clause's `authored`
    /// fairness over `transitions`, numbered by `identity`.
    ///
    /// # Errors
    ///
    /// [`ConstraintError`] when a constraint does not resolve or a transition
    /// is not numbered.
    fn resolve(
        &self,
        context: &Self::Context,
        authored: &[FairnessConstraint],
        authored_targets: &[CheckedProtocolFairness],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError>;

    /// FSpec FR-828: the protocol position the step into a state gives an
    /// identity read, derived by the checker from the step and its own
    /// `package` (FSpec FR-828-AC-3); `None` when the subject has no protocol
    /// position to give.
    fn read_position(
        &self,
        context: &Self::Context,
        package: &SubjectPackage<'_>,
        step: Option<&Self::TransitionId>,
        identity_bytes: u64,
    ) -> Option<StepPosition>;
}

impl ClauseConstraints for ModelSystem<'_> {
    type Context = ();

    fn resolve(
        &self,
        _context: &(),
        authored: &[FairnessConstraint],
        authored_targets: &[CheckedProtocolFairness],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError> {
        SubjectSystem::clause_constraints(self, authored, authored_targets, transitions, identity)
    }

    fn read_position(
        &self,
        _context: &(),
        _package: &SubjectPackage<'_>,
        _step: Option<&Self::TransitionId>,
        _identity_bytes: u64,
    ) -> Option<StepPosition> {
        None
    }
}

impl<M: MemoryModel> ClauseConstraints for ProtocolSystem<'_, M> {
    type Context = FairnessInputs;

    fn resolve(
        &self,
        context: &FairnessInputs,
        authored: &[FairnessConstraint],
        authored_targets: &[CheckedProtocolFairness],
        transitions: &[Self::TransitionId],
        identity: &TransitionNumbering<'_, Self::TransitionId>,
    ) -> Result<Vec<Constraint>, ConstraintError> {
        let members = fairness_set(self, context, authored, authored_targets)?;
        Ok(protocol_constraints(&members, transitions, |transition| {
            identity(transition)?.ok_or(ConstraintError::Unnumbered)
        })?
        .into_iter()
        .map(|(_, constraint)| constraint)
        .collect())
    }

    fn read_position(
        &self,
        context: &FairnessInputs,
        package: &SubjectPackage<'_>,
        step: Option<&Self::TransitionId>,
        identity_bytes: u64,
    ) -> Option<StepPosition> {
        fsl_eval::simulation::protocol::protocol_step_position(
            &crate::certificate::subject::subject_input(package),
            &context.protocol,
            step,
            identity_bytes,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::{require_target_protocol, ProtocolRouteName};
    use filament_checked::model::protocol::{CheckedProtocolFairness, CheckedProtocolTarget};
    use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
    use ix_trace_rs::trace;

    fn make_target(protocol: &str) -> CheckedProtocolFairness {
        filament_checked::construct::checked_protocol_fairness(
            protocol.to_owned(),
            CheckedProtocolTarget::Root,
            FairnessKind::Weak,
            FairnessGranularity::Whole,
        )
    }

    #[test]
    #[trace("FR-212-AC-3")]
    fn authored_protocol_targets_must_match_on_both_routes() {
        for (route, expected) in [
            (ProtocolRouteName::Source("SourceFlow"), "SourceFlow"),
            (ProtocolRouteName::Package("PackageFlow"), "PackageFlow"),
        ] {
            let target = make_target("OtherFlow");

            assert!(
                require_target_protocol(route, &target).is_err(),
                "{route:?} route accepted a target qualified for another protocol"
            );
            let matching = make_target(expected);
            assert!(
                require_target_protocol(route, &matching).is_ok(),
                "{route:?} route rejected its matching protocol target"
            );
        }
    }
}
