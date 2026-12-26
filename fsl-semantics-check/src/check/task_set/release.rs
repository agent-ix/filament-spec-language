// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-249 (FSpec FR-419): S3's check of the `release S.t on M::o;`
//! declarations of a unit.
//!
//! A declaration names a task set of the unit, a task of that set and an
//! operation of a model. Each name that does not resolve is refused
//! `missing_declaration`/`missing-name` (an operation of several declaring
//! types is `ambiguous_declaration`/`ambiguous-name`), every one reported. An
//! operation may release several tasks, each at most once: a second
//! declaration of one task on one operation is refused
//! `conflicting_declaration`/`duplicate-declaration`. A checked declaration is
//! recorded as a `CheckedRelease` on the unit's task sets, the record
//! FSL FR-249's lowering reads. This stage lowers nothing and settles no
//! `StopwatchRequired`.

use super::{TaskSetDeclaration, TaskSetsDraft};
use crate::check::probabilistic::{ProbabilisticInput, Unresolved};
use crate::check::refusal::TemporalCause;
use filament_checked::construct;

/// Check the unit's `release` declarations against its task sets and the
/// operations `input` resolves, recording each valid one in `model`.
/// Each refusal comes with the index of its declaration among `declarations`.
pub(in crate::check) fn check_releases(
    declarations: &[TaskSetDeclaration],
    input: &ProbabilisticInput<'_>,
    model: &mut TaskSetsDraft,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Vec<(usize, TemporalCause)> {
    let mut causes = Vec::new();
    for (position, declaration) in declarations.iter().enumerate() {
        let TaskSetDeclaration::Release(form) = declaration else {
            continue;
        };
        // A task set name resolves to the first task set of the name, as a
        // claim's does.
        let set = declarations.iter().find_map(|candidate| match candidate {
            TaskSetDeclaration::Taskset(set) if set.name.name == form.task_set.name => Some(set),
            _ => None,
        });
        let mut resolved = true;
        match set {
            None => {
                resolved = false;
                causes.push((
                    position,
                    TemporalCause::UnknownReleaseTaskSet {
                        name: form.task_set.name.clone(),
                        operation: form.operation.name.clone(),
                        span: form.task_set.span,
                    },
                ));
            }
            Some(set) => {
                if !set
                    .tasks
                    .iter()
                    .any(|task| task.name.name == form.task.name)
                {
                    resolved = false;
                    causes.push((
                        position,
                        TemporalCause::UnknownReleaseTask {
                            task_set: form.task_set.name.clone(),
                            task: form.task.name.clone(),
                            span: form.task.span,
                        },
                    ));
                }
            }
        }
        let operation =
            match input.operation(&form.operation, None, input.seen_by_task_set(position), exact) {
                // A stop ends the check: no later declaration is read.
                Err(stop) => {
                    causes.push((position, TemporalCause::Stopped(stop)));
                    return causes;
                }
                Ok(Ok((operation, _))) => operation,
                Ok(Err(fault)) => {
                    causes.push((
                        position,
                        match fault {
                            Unresolved::Missing => TemporalCause::UnresolvedReleaseOperation {
                                name: form.operation.name.clone(),
                                span: form.operation.span,
                            },
                            Unresolved::Ambiguous => TemporalCause::AmbiguousReleaseOperation {
                                name: form.operation.name.clone(),
                                span: form.operation.span,
                            },
                        },
                    ));
                    continue;
                }
            };
        if !resolved {
            continue;
        }
        let first = model.releases.iter().find(|(earlier, _)| {
            earlier.operation().key() == operation.key()
                && earlier.task_set() == form.task_set.name
                && earlier.task() == form.task.name
        });
        if let Some((_, first)) = first {
            causes.push((
                position,
                TemporalCause::DuplicateRelease {
                    task_set: form.task_set.name.clone(),
                    task: form.task.name.clone(),
                    operation: form.operation.name.clone(),
                    first: *first,
                    span: form.span,
                },
            ));
            continue;
        }
        model.releases.push((
            construct::checked_release(
                form.task_set.name.clone(),
                form.task.name.clone(),
                operation.clone(),
            ),
            form.span,
        ));
    }
    causes
}
