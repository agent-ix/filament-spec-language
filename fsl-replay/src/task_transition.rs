// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-100-AC-8: task transition spellings used by replay's task certificate.

use filament_semantic_value::model_transition::ModelTransition;

use fsl_foundation::task_transition::TaskTransitionAction;

pub(crate) const ACTIONS: [(&str, TaskTransitionAction); 8] = [
    ("activate", TaskTransitionAction::Activate),
    ("release", TaskTransitionAction::Release),
    ("dispatch", TaskTransitionAction::Dispatch),
    ("preempt", TaskTransitionAction::Preempt),
    ("resume", TaskTransitionAction::Resume),
    ("complete", TaskTransitionAction::Complete),
    ("budget-change", TaskTransitionAction::BudgetChange),
    ("deadline-miss", TaskTransitionAction::DeadlineMiss),
];

pub(crate) fn action_name(action: TaskTransitionAction) -> &'static str {
    ACTIONS
        .iter()
        .find(|(_, candidate)| *candidate == action)
        .map_or("", |(name, _)| name)
}

/// The finite identity used on task-product certificate edges and
/// bounded-subtraction rows (FSpec FR-418). Exact job occurrence and
/// generation remain on `TaskTransitionIdentity` in `fsl-foundation`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskTransitionTemplate {
    /// The scheduler action.
    pub action: TaskTransitionAction,
    /// The task-set name.
    pub task_set: String,
    /// The task name.
    pub task: String,
    /// Canonical rank among this task's live jobs.
    pub job_rank: u64,
    /// The finite slot bound to `job_rank`.
    pub slot: u64,
    /// The source release operation identity.
    pub release: ModelTransition,
    /// The source operation enabling this task action, absent for autonomous
    /// scheduler actions.
    pub source_transition: Option<ModelTransition>,
    /// The declared priority, omitted for tasks without one.
    pub priority: Option<u64>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Rational;
    use fsl_foundation::task_transition::TaskTransitionIdentity;
    use ix_trace_rs::trace;

    /// The task wire spelling retains every scheduler identity field.
    #[trace("FR-100-AC-8", "TC-471", "FR-120-AC-40")]
    #[test]
    fn task_transition_wire_preserves_identity_and_alphabet() {
        let source = ModelTransition::new(
            r#"{"name":"release"}"#.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(4096),
        )
        .expect("source transition");
        let rational = |value| Rational::from_integer(filament_exact::Integer::from(value));
        for (expected_name, action) in ACTIONS {
            let identity = TaskTransitionIdentity {
                action,
                task_set: "tasks".to_owned(),
                task: "worker".to_owned(),
                job: 3,
                slot: 5,
                generation: 7,
                release: source.clone(),
                source_transition: Some(source.clone()),
                demand: rational(11_u64),
                jitter: rational(13_u64),
                deadline: rational(17_u64),
                priority: Some(19),
                budget_delta: Some(rational(23_u64)),
            };
            let wire = crate::task_transition_wire(&identity).expect("task spelling");
            assert_eq!(wire["taskset"], "tasks");
            assert_eq!(wire["task"], "worker");
            assert_eq!(wire["job"], 3);
            assert_eq!(wire["slot"], 5);
            assert_eq!(wire["generation"], 7);
            assert_eq!(wire["demand"]["numerator"], "11");
            assert_eq!(wire["jitter"]["numerator"], "13");
            assert_eq!(wire["deadline"]["numerator"], "17");
            assert_eq!(wire["priority"], 19);
            assert_eq!(wire["budget_delta"]["numerator"], "23");
            assert_eq!(wire["release"]["operation"], r#"{"name":"release"}"#);
            assert_eq!(
                wire["source_transition"]["operation"],
                r#"{"name":"release"}"#
            );
            assert_eq!(wire["action"], expected_name);
        }
    }
}
