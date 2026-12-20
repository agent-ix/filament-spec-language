// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL FR-249 (FSpec FR-419 "Criticality mode"): S3's check of the
//! `mode S hi on M::o;` declarations of a unit.
//!
//! A declaration names a task set of the unit and an operation of a model,
//! each resolved as a `release` resolves it: a name that does not resolve is
//! refused `missing_declaration`/`missing-name` (an operation of several
//! declaring types is `ambiguous_declaration`/`ambiguous-name`), every one
//! reported. A second `mode S hi` on one operation is refused
//! `conflicting_declaration`/`duplicate-declaration` at the second
//! declaration. A checked declaration is recorded, in source order, as a
//! `CheckedModeSwitch` on the unit's task sets beside its releases. A
//! mode switch does not make a claim release-backed.

use super::{TaskSetDeclaration, TaskSetsDraft};
use crate::check::probabilistic::{ProbabilisticInput, Unresolved};
use crate::check::refusal::TemporalCause;
use filament_checked::construct;

/// Check the unit's `mode` switch declarations against its task sets and the
/// operations `input` resolves, recording each valid one in `model`.
/// Each refusal comes with the index of its declaration among `declarations`.
pub(in crate::check) fn check_mode_switches(
    declarations: &[TaskSetDeclaration],
    input: &ProbabilisticInput<'_>,
    model: &mut TaskSetsDraft,
    exact: crate::check::exact_ops::Exact<'_>,
) -> Vec<(usize, TemporalCause)> {
    let mut causes = Vec::new();
    for (position, declaration) in declarations.iter().enumerate() {
        let TaskSetDeclaration::ModeSwitch(form) = declaration else {
            continue;
        };
        let known = declarations.iter().any(|candidate| {
            matches!(candidate, TaskSetDeclaration::Taskset(set) if set.name.name == form.task_set.name)
        });
        if !known {
            causes.push((
                position,
                TemporalCause::UnknownModeSwitchTaskSet {
                    name: form.task_set.name.clone(),
                    operation: form.operation.name.clone(),
                    span: form.task_set.span,
                },
            ));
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
                            Unresolved::Missing => TemporalCause::UnresolvedModeSwitchOperation {
                                name: form.operation.name.clone(),
                                span: form.operation.span,
                            },
                            Unresolved::Ambiguous => TemporalCause::AmbiguousModeSwitchOperation {
                                name: form.operation.name.clone(),
                                span: form.operation.span,
                            },
                        },
                    ));
                    continue;
                }
            };
        if !known {
            continue;
        }
        let first = model.mode_switches.iter().find(|(earlier, _)| {
            earlier.operation().key() == operation.key() && earlier.task_set() == form.task_set.name
        });
        if let Some((_, first)) = first {
            causes.push((
                position,
                TemporalCause::DuplicateModeSwitch {
                    task_set: form.task_set.name.clone(),
                    operation: form.operation.name.clone(),
                    first: *first,
                    span: form.span,
                },
            ));
            continue;
        }
        model.mode_switches.push((
            construct::checked_mode_switch(form.task_set.name.clone(), operation.clone()),
            form.span,
        ));
    }
    causes
}
