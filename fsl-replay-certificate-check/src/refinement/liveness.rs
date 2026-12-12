// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-143 "Enabled and taken through the mapping" (ADR-018 FA-1, ADR-020
//! CO-2): the classes of the abstract fairness set `F_A`, and when a class is
//! enabled at a mapped state or taken by a step.
//!
//! The engine's second phase and replay's lasso check both read the classes
//! here, so a lasso replay never disagrees with the engine about which
//! abstract operation a loop leaves undelivered.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::Cancel;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{Constraint, EdgeLabel, Identity, Vertex};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::ProtocolTransition;
use ix_trace_rs::implements;

use crate::refinement::failure::Taken;
use crate::refinement::vocabulary::{
    AbstractClassData, CandidateFairState, CandidateFairStep, CandidateLivenessError,
};

pub use super::vocabulary::AbstractClassData as AbstractClass;

/// Read checker decisions for the parity test against the independent kernel
/// implementation. This surface exists only for development tests.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn abstract_class_decisions(
    class: &AbstractClassData,
    transition: &ModelTransition,
    enabled: &[ModelTransition],
    taken: &Taken,
    path: &[ProtocolTransition],
) -> (bool, bool, bool, bool) {
    (
        abstract_class_covers(class, transition),
        abstract_class_is_enabled_in(class, enabled),
        abstract_class_is_taken_by(class, taken),
        abstract_class_is_taken_along(class, path),
    )
}

/// Resolve a candidate row's destination ordinal from its occurrence among
/// ordered relation rows with the same post-state. Duplicate keys retain
/// destination order even when distinct source keys converge to them.
pub fn candidate_edge_target_ordinal(
    source: &[CandidateFairState],
    target: &[CandidateFairState],
    pre_candidate: usize,
    post_state: &[u8],
    post_occurrence: usize,
) -> Result<usize, CandidateLivenessError> {
    source
        .iter()
        .find(|candidate| candidate.ordinal == pre_candidate)
        .ok_or(CandidateLivenessError::InvalidGraph)?;
    let matches: Vec<usize> = target
        .iter()
        .filter(|candidate| candidate.key == post_state)
        .map(|candidate| candidate.ordinal)
        .collect();
    if matches.len() == 1 {
        return Ok(matches[0]);
    }
    matches
        .get(post_occurrence)
        .copied()
        .ok_or(CandidateLivenessError::InvalidGraph)
}

/// Resolve the destination block of a stutter row. Stuttering preserves a
/// candidate's key, so its occurrence is counted among prior source rows
/// with that same key that also survive at the target.
pub fn candidate_stutter_target_ordinal(
    source: &[CandidateFairState],
    target: &[CandidateFairState],
    pre_candidate: usize,
    surviving_candidates: &[usize],
) -> Result<usize, CandidateLivenessError> {
    let source_index = source
        .iter()
        .position(|candidate| candidate.ordinal == pre_candidate)
        .ok_or(CandidateLivenessError::InvalidGraph)?;
    let source_candidate = &source[source_index];
    let post_occurrence = source[..=source_index]
        .iter()
        .filter(|candidate| {
            candidate.key == source_candidate.key
                && surviving_candidates.contains(&candidate.ordinal)
        })
        .count()
        .saturating_sub(1);
    candidate_edge_target_ordinal(
        source,
        target,
        pre_candidate,
        &source_candidate.key,
        post_occurrence,
    )
}


/// Whether `transition` belongs to an abstract fairness class.
#[implements("FR-143-AC-3")]
pub fn abstract_class_covers(class: &AbstractClassData, transition: &ModelTransition) -> bool {
    transition.operation() == class.operation
        && class
            .identity
            .as_ref()
            .is_none_or(|identity| identity == transition)
}

/// Whether an abstract fairness class is enabled by any transition in `enabled`.
#[implements("FR-143-AC-3")]
pub fn abstract_class_is_enabled_in(
    class: &AbstractClassData,
    enabled: &[ModelTransition],
) -> bool {
    enabled
        .iter()
        .any(|transition| abstract_class_covers(class, transition))
}

/// Whether the step took an abstract fairness class. A stutter takes none.
#[implements("FR-143-AC-3")]
pub fn abstract_class_is_taken_by(class: &AbstractClassData, taken: &Taken) -> bool {
    match taken {
        Taken::Stutter | Taken::Failing => false,
        Taken::Abstract(transitions) => transitions
            .iter()
            .any(|transition| abstract_class_covers(class, transition)),
        Taken::CandidateSteps(steps) => steps
            .iter()
            .filter_map(|step| step.transition.as_ref())
            .any(|transition| abstract_class_covers(class, transition)),
        Taken::Protocol(transitions) => abstract_class_is_taken_along(class, transitions),
        Taken::ProtocolTraces(traces) => traces
            .iter()
            .any(|trace| abstract_class_is_taken_along(class, &trace.transitions)),
        Taken::ProtocolPathRefs(paths) => paths.iter().any(|path| {
            let mut current = path.tail.as_deref();
            while let Some(node) = current {
                if node
                    .transition
                    .applied_application()
                    .is_some_and(|transition| abstract_class_covers(class, transition))
                {
                    return true;
                }
                current = node.previous.as_deref();
            }
            abstract_class_is_taken_along(class, &path.seed.transitions)
        }),
    }
}

/// Whether a protocol path applies a transition of an abstract fairness class.
#[implements("FR-143-AC-3")]
pub fn abstract_class_is_taken_along(
    class: &AbstractClassData,
    path: &[ProtocolTransition],
) -> bool {
    path.iter()
        .filter_map(ProtocolTransition::applied_application)
        .any(|transition| abstract_class_covers(class, transition))
}

/// The classes of `fairness`, in its source order and, within an `each`
/// constraint, in the order of `identities`, which are the abstract
/// transition identities the behaviour enables or takes.
///
/// # Errors
///
/// [`InternalFault`] when a constraint names an operation the abstract
/// subject does not declare, which the checked refinement rules out.
#[implements("FR-143-AC-3")]
pub fn abstract_classes(
    system: &ModelSystem<'_>,
    fairness: &[FairnessConstraint],
    identities: &[ModelTransition],
) -> Result<Vec<AbstractClass>, InternalFault> {
    let mut classes = Vec::new();
    for (index, constraint) in fairness.iter().enumerate() {
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| {
                InternalFault::new(
                    "refinement-liveness",
                    "an-abstract-fairness-names-a-declared-operation",
                )
            })?;
        match constraint.granularity() {
            FairnessGranularity::Whole => classes.push(AbstractClassData {
                constraint: index,
                operation: text.to_owned(),
                identity: None,
            }),
            FairnessGranularity::Each => classes.extend(
                identities
                    .iter()
                    .filter(|transition| transition.operation() == text)
                    .map(|transition| AbstractClassData {
                        constraint: index,
                        operation: text.to_owned(),
                        identity: Some(transition.clone()),
                    }),
            ),
        }
    }
    Ok(classes)
}

#[cfg(test)]
mod candidate_tests {
    use super::{
        candidate_edge_target_ordinal, candidate_stutter_target_ordinal,
    };
    use crate::certificate::candidate_liveness::{
        candidate_lasso_has_fair_run, candidate_lasso_has_fair_run_with_recurring_edge,
    };
    use crate::refinement::vocabulary::{CandidateFairHop, CandidateFairState, CandidateFairStep};
    use filament_exact::Cancel;
    use fsl_eval::fairness::{Constraint, Identity};
    use ix_trace_rs::trace;

    fn state(ordinal: usize, key: &[u8], enabled: &[Identity]) -> CandidateFairState {
        CandidateFairState {
            ordinal,
            key: key.to_vec(),
            enabled: enabled.to_vec(),
        }
    }

    fn step(
        pre_candidate: usize,
        pre: &[u8],
        transition: Option<Identity>,
        post_candidate: usize,
        post: &[u8],
    ) -> CandidateFairStep {
        CandidateFairStep {
            pre_candidate,
            pre_state: pre.to_vec(),
            transition,
            post_candidate,
            post_state: post.to_vec(),
            interior: Vec::new(),
        }
    }

    /// A one-candidate loop whose edge runs through one intermediate
    /// configuration enabling `middle`, the second hop taking `taken`.
    fn through(middle: &[Identity], taken: Option<Identity>) -> Vec<Vec<CandidateFairStep>> {
        vec![vec![CandidateFairStep {
            pre_candidate: 0,
            pre_state: b"c".to_vec(),
            transition: None,
            post_candidate: 0,
            post_state: b"c".to_vec(),
            interior: vec![CandidateFairHop {
                enabled: middle.to_vec(),
                transition: taken,
            }],
        }]]
    }

    #[trace("FSpec-FR-740-AC-5")]
    #[test]
    fn timed_candidate_liveness_requires_a_recurring_abstract_tick_edge() {
        let positions = vec![vec![state(0, b"c", &[])]];
        let steps = vec![vec![step(0, b"c", None, 0, b"c")]];
        let constraints: Vec<Constraint> = Vec::new();
        let cancel = Cancel::new();
        assert!(!candidate_lasso_has_fair_run_with_recurring_edge(
            &positions,
            &steps,
            &[vec![false]],
            &constraints,
            &cancel,
        )
        .expect("candidate graph checks"));
        assert!(candidate_lasso_has_fair_run_with_recurring_edge(
            &positions,
            &steps,
            &[vec![true]],
            &constraints,
            &cancel,
        )
        .expect("candidate graph checks"));
        let tick = Identity::new(7);
        let interior = through(&[], Some(tick));
        assert!(candidate_lasso_has_fair_run_with_recurring_edge(
            &positions,
            &interior,
            &[vec![true]],
            &[Constraint::strong([tick])],
            &cancel,
        )
        .expect("the interior tick hop witnesses both fairness and recurring liveness"));
        let no_interior_tick = through(&[tick], None);
        assert!(!candidate_lasso_has_fair_run_with_recurring_edge(
            &positions,
            &no_interior_tick,
            &[vec![true]],
            &[Constraint::strong([tick])],
            &cancel,
        )
        .expect("the candidate graph is closed"));
    }

    /// Equal state keys do not make two timed candidate blocks one run. The
    /// first block has the recurring tick but never takes the enabled strong
    /// fairness class; the second takes the class but has no recurring tick.
    #[trace("FSpec-FR-740-AC-5")]
    #[test]
    fn duplicate_candidate_keys_cannot_union_tick_and_fairness_witnesses() {
        let tick = Identity::new(7);
        let positions = vec![vec![state(0, b"same", &[tick]), state(1, b"same", &[tick])]];
        let steps = vec![vec![
            step(0, b"same", None, 0, b"same"),
            step(1, b"same", Some(tick), 1, b"same"),
        ]];
        let constraints = [Constraint::strong([tick])];
        let recurring = [vec![true, false]];

        assert!(!candidate_lasso_has_fair_run_with_recurring_edge(
            &positions,
            &steps,
            &recurring,
            &constraints,
            &Cancel::new(),
        )
        .expect("candidate blocks are checked independently"));
    }

    #[test]
    #[trace("TC-2536", "FR-899-AC-6")]
    fn cx1_rejects_a_candidate_graph_with_no_fair_loop() {
        let advance = Identity::new(0);
        let fire = Identity::new(1);
        let positions = vec![vec![
            state(0, b"0", &[]),
            state(1, b"1", &[fire]),
            state(2, b"2", &[fire]),
        ]];
        let steps = vec![vec![
            step(0, b"0", Some(advance), 1, b"1"),
            step(1, b"1", Some(fire), 2, b"2"),
            step(2, b"2", None, 2, b"2"),
        ]];
        assert!(!candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::weak([fire])],
            &Cancel::new(),
        )
        .expect("the candidate graph is closed"));
    }

    #[test]
    #[trace("TC-2536", "FR-899-AC-7")]
    fn cx2_checks_all_fairness_constraints_on_one_candidate_run() {
        let fire1 = Identity::new(1);
        let fire2 = Identity::new(2);
        let positions = vec![vec![
            state(0, b"A", &[fire1, fire2]),
            state(1, b"B", &[fire1, fire2]),
        ]];
        let steps = vec![vec![
            step(0, b"A", Some(fire1), 0, b"A"),
            step(1, b"B", Some(fire2), 1, b"B"),
        ]];
        assert!(!candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::weak([fire1]), Constraint::weak([fire2])],
            &Cancel::new(),
        )
        .expect("the candidate graph is closed"));
    }

    #[test]
    #[trace("TC-2536", "FR-899-AC-8")]
    fn cx3_keeps_a_candidate_that_never_enables_the_fair_operation() {
        let fire = Identity::new(1);
        let positions = vec![vec![state(0, b"A", &[fire]), state(1, b"B", &[])]];
        let steps = vec![vec![
            step(0, b"A", None, 0, b"A"),
            step(1, b"B", None, 1, b"B"),
        ]];
        assert!(candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::weak([fire])],
            &Cancel::new(),
        )
        .expect("the candidate graph is closed"));
    }

    #[test]
    #[trace("FSpec-FR-740-AC-5", "FR-899-AC-6")]
    fn duplicate_candidate_keys_keep_enabled_and_taken_rows_separate() {
        let first = Identity::new(11);
        let owed = Identity::new(12);
        let other = Identity::new(13);
        let positions = vec![vec![
            state(0, b"same", &[first]),
            state(1, b"same", &[owed, other]),
        ]];
        let steps = vec![vec![
            step(0, b"same", Some(first), 0, b"same"),
            step(1, b"same", Some(other), 1, b"same"),
        ]];
        assert!(candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::strong([first]), Constraint::strong([owed])],
            &Cancel::new(),
        )
        .expect("duplicate-key candidate graph is closed"));
    }

    #[trace("FSpec-FR-740-AC-5", "FR-899-AC-6")]
    #[test]
    fn converging_candidate_rows_keep_ordered_duplicate_post_blocks() {
        let owed = Identity::new(21);
        let source = vec![state(0, b"A", &[owed]), state(1, b"B", &[])];
        let target = vec![
            state(0, b"same", &[]),
            state(1, b"same", &[]),
            state(2, b"same", &[]),
        ];
        // Candidate A has two transition alternatives into equal-key post
        // blocks; candidate B converges into the third block. The target
        // ordinal follows relation row order, including row multiplicity.
        let ordered = [(1, b"same".as_slice()), (0, b"same"), (0, b"same")];
        let forward = ordered
            .iter()
            .enumerate()
            .map(|(row_index, (pre_candidate, post_state))| {
                let occurrence = ordered
                    .iter()
                    .enumerate()
                    .filter(|(prior_index, (prior_candidate, prior_post))| {
                        prior_post == post_state
                            && (*prior_candidate, *prior_index) <= (*pre_candidate, row_index)
                    })
                    .count()
                    - 1;
                let post_candidate = candidate_edge_target_ordinal(
                    &source,
                    &target,
                    *pre_candidate,
                    post_state,
                    occurrence,
                )
                .expect("row maps to its ordered duplicate target");
                step(
                    *pre_candidate,
                    if *pre_candidate == 0 { b"A" } else { b"B" },
                    None,
                    post_candidate,
                    post_state,
                )
            })
            .collect();
        let reverse = vec![
            step(0, b"same", None, 0, b"A"),
            step(1, b"same", None, 0, b"A"),
            step(2, b"same", None, 1, b"B"),
        ];
        assert!(candidate_lasso_has_fair_run(
            &[source, target],
            &[forward, reverse],
            &[Constraint::strong([owed])],
            &Cancel::new(),
        )
        .expect("converging duplicate-key candidate graph is closed"));
    }

    #[trace("FSpec-FR-740-AC-5", "FR-899-AC-6")]
    #[test]
    fn stutter_rows_rank_duplicate_keys_across_mixed_candidate_keys() {
        let source = vec![
            state(0, b"A", &[]),
            state(1, b"B", &[]),
            state(2, b"A", &[]),
        ];
        let target = vec![state(0, b"A", &[]), state(1, b"A", &[])];
        assert_eq!(
            candidate_stutter_target_ordinal(&source, &target, 0, &[0, 2]),
            Ok(0)
        );
        assert_eq!(
            candidate_stutter_target_ordinal(&source, &target, 2, &[0, 2]),
            Ok(1)
        );
    }

    #[test]
    #[trace("TC-2536", "FR-899-AC-10")]
    fn a_strong_class_enabled_only_inside_a_trace_edge_is_owed() {
        // The class is enabled at the intermediate configuration of every
        // loop iteration and no hop takes it: strong fairness is violated.
        let owed = Identity::new(1);
        let positions = vec![vec![state(0, b"c", &[])]];
        let steps = through(&[owed], None);
        assert!(!candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::strong([owed])],
            &Cancel::new(),
        )
        .expect("the candidate graph is closed"));
        // A hop that takes it discharges the obligation.
        let steps = through(&[owed], Some(owed));
        assert!(candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::strong([owed])],
            &Cancel::new(),
        )
        .expect("the candidate graph is closed"));
    }

    #[test]
    #[trace("TC-2536", "FR-899-AC-10")]
    fn a_weak_class_is_enabled_everywhere_only_when_every_configuration_enables_it() {
        let owed = Identity::new(1);
        // Enabled at the start and the intermediate configuration, never
        // taken: weak fairness is violated.
        let positions = vec![vec![state(0, b"c", &[owed])]];
        let steps = through(&[owed], None);
        assert!(!candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::weak([owed])],
            &Cancel::new(),
        )
        .expect("the candidate graph is closed"));
        // Disabled at the intermediate configuration: the class is not
        // enabled at every position, so the run is fair.
        let steps = through(&[], None);
        assert!(candidate_lasso_has_fair_run(
            &positions,
            &steps,
            &[Constraint::weak([owed])],
            &Cancel::new(),
        )
        .expect("the candidate graph is closed"));
    }
}
