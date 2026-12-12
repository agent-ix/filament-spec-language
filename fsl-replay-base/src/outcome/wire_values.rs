// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two wire values that the counterexample writers share with the document.

use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use crate::outcome::counterexample::{typed_reference, CounterexampleWireError};
use crate::shared_wire::TransitionIdentity;

/// FSpec FR-181's task-transition identity.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaskTransitionWire {
    #[serde(rename = "type")]
    kind: TaskTransitionTag,
    action: TaskActionWire,
    taskset: String,
    task: String,
    job: u64,
    slot: u64,
    generation: u64,
    release: TransitionIdentity<'static>,
    #[serde(deserialize_with = "Option::deserialize")]
    source_transition: Option<TransitionIdentity<'static>>,
    demand: serde_json::Value,
    jitter: serde_json::Value,
    deadline: serde_json::Value,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    priority: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    budget_delta: Option<serde_json::Value>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum TaskTransitionTag {
    TaskTransition,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum TaskActionWire {
    Activate,
    Release,
    Dispatch,
    Preempt,
    Resume,
    Complete,
    BudgetChange,
    DeadlineMiss,
}

pub(super) fn task_rational(value: &filament_exact::Rational) -> serde_json::Value {
    serde_json::json!({
        "numerator": value.numerator().to_string(),
        "denominator": value.denominator().to_string(),
    })
}

impl From<&fsl_foundation::task_transition::TaskTransitionIdentity> for TaskTransitionWire {
    fn from(identity: &fsl_foundation::task_transition::TaskTransitionIdentity) -> Self {
        use fsl_foundation::task_transition::TaskTransitionAction as Action;
        let action = match identity.action {
            Action::Activate => TaskActionWire::Activate,
            Action::Release => TaskActionWire::Release,
            Action::Dispatch => TaskActionWire::Dispatch,
            Action::Preempt => TaskActionWire::Preempt,
            Action::Resume => TaskActionWire::Resume,
            Action::Complete => TaskActionWire::Complete,
            Action::BudgetChange => TaskActionWire::BudgetChange,
            Action::DeadlineMiss => TaskActionWire::DeadlineMiss,
        };
        Self {
            kind: TaskTransitionTag::TaskTransition,
            action,
            taskset: identity.task_set.clone(),
            task: identity.task.clone(),
            job: identity.job,
            slot: identity.slot,
            generation: identity.generation,
            release: TransitionIdentity::owned(identity.release.clone()),
            source_transition: identity
                .source_transition
                .as_ref()
                .cloned()
                .map(TransitionIdentity::owned),
            demand: task_rational(&identity.demand),
            jitter: task_rational(&identity.jitter),
            deadline: task_rational(&identity.deadline),
            priority: identity.priority,
            budget_delta: identity.budget_delta.as_ref().map(task_rational),
        }
    }
}

/// The `{type: "instance", parameter, key}` binding that names the claim
/// instance a state-graph item rests on (FR-621-AC-24, FR-628-AC-4), and
/// that each FSpec FR-393 evidence arm carries. The one writer of that wire
/// shape: `key` is the bound object's reference in typed canonical form, and
/// both members are null for a clause with no object parameter.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StateGraphInstance {
    #[serde(rename = "type")]
    kind: InstanceTag,
    // Both members are written, and read as present, when `null`.
    #[serde(deserialize_with = "Option::deserialize")]
    parameter: Option<String>,
    #[serde(deserialize_with = "Option::deserialize")]
    key: Option<serde_json::Value>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(super) enum InstanceTag {
    Instance,
}

impl StateGraphInstance {
    /// The binding of the claim parameter `parameter` to the object `over`.
    ///
    /// # Errors
    ///
    /// [`CounterexampleWireError`] for a reference with no spelling.
    #[implements("FR-628-AC-4")]
    pub fn new(
        parameter: Option<&str>,
        over: Option<&filament_exact::ObjectReference>,
    ) -> Result<Self, CounterexampleWireError> {
        Ok(Self {
            kind: InstanceTag::Instance,
            parameter: parameter.map(str::to_owned),
            key: over.map(typed_reference).transpose()?,
        })
    }

    /// The bound object parameter, `None` for a clause with none.
    pub fn parameter(&self) -> Option<&str> {
        self.parameter.as_deref()
    }

    /// The bound object in typed canonical form.
    pub fn key(&self) -> Option<&serde_json::Value> {
        self.key.as_ref()
    }
}
