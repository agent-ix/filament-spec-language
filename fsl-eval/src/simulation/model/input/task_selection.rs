// SPDX-License-Identifier: AGPL-3.0-or-later
//! Selection borrows the original task premises and original funding authority.

use super::*;
use ix_trace_rs::implements;

impl<'a> ModelCheckInput<'a> {
    /// Task premises belonging to this exact retained claim occurrence.
    #[implements("FR-940-AC-76")]
    pub fn task_sets_for(
        &self,
        occurrence: &OccurrenceKey,
    ) -> Option<&'a filament_checked::model::task::CheckedTaskSets> {
        match self.task_sets_for_funded(
            occurrence,
            &mut |_| Ok::<_, core::convert::Infallible>(()),
            &mut |left, right| Ok(left == right),
        ) {
            Ok(found) => found,
            Err(never) => match never {},
        }
    }

    /// Resolve the exact occurrence while the caller funds each visited collection
    /// and claim before its comparison, including unsuccessful lookups.
    ///
    /// # Errors
    /// The original caller's first stop is returned before the unpaid visit.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    pub fn task_sets_for_funded<E>(
        &self,
        occurrence: &OccurrenceKey,
        fund: &mut impl FnMut(usize) -> Result<(), E>,
        compare_keys: &mut impl FnMut(&NodeKey, &NodeKey) -> Result<bool, E>,
    ) -> Result<Option<&'a filament_checked::model::task::CheckedTaskSets>, E> {
        self.task_sets_for_identity_funded(
            occurrence.node(),
            occurrence.origin().ordinal(),
            occurrence.origin().role().as_str(),
            fund,
            compare_keys,
        )
    }

    /// Borrow the original claim key without constructing a copied occurrence.
    ///
    /// # Errors
    /// The caller funds actual visits and canonical key comparison preparation.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    pub fn task_sets_for_identity_funded<E>(
        &self,
        node: &NodeKey,
        ordinal: u64,
        role: &str,
        fund: &mut impl FnMut(usize) -> Result<(), E>,
        compare_keys: &mut impl FnMut(&NodeKey, &NodeKey) -> Result<bool, E>,
    ) -> Result<Option<&'a filament_checked::model::task::CheckedTaskSets>, E> {
        let mut found = None;
        for sets in self.task_sets {
            fund(1)?;
            let mut matches = false;
            for claim in sets.claims() {
                fund(1)?;
                if claim.occurrence() != ordinal {
                    continue;
                }
                fund(role.len().saturating_add(6))?;
                if role != "claim" {
                    continue;
                }
                let Some(candidate) = claim.node() else {
                    continue;
                };
                if compare_keys(candidate, node)? {
                    matches = true;
                    break;
                }
            }
            if matches {
                if found.is_some() {
                    return Ok(None);
                }
                found = Some(sets);
            }
        }
        Ok(found)
    }

    /// Select original task premises under the caller's original preparation context.
    ///
    /// # Errors
    /// Preserves the original first unpaid event or observing cancellation.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    pub fn prepare_task_occurrence(
        &self,
        occurrence: &OccurrenceKey,
        context: &mut fsl_package_read::input_preparation::InputPreparation<'_>,
    ) -> Result<
        Option<TaskProductSelection<'a>>,
        fsl_package_read::input_preparation::InputPreparationFailure,
    > {
        let mut selected = None;
        for sets in self.task_sets {
            context.poll()?;
            for claim in sets.claims() {
                context.poll()?;
                if claim.occurrence() != occurrence.origin().ordinal() {
                    continue;
                }
                context.poll()?;
                if occurrence.origin().role().as_str() != "claim" {
                    continue;
                }
                let Some(node) = claim.node() else {
                    continue;
                };
                if !fsl_package_base::wire_id::compare_node_keys_native(
                    node,
                    occurrence.node(),
                    context,
                )?
                .is_eq()
                {
                    continue;
                }
                context.poll()?;
                if !matches!(
                    claim.claim(),
                    filament_checked::model::task::ScheduleClaim::Schedulable(_)
                ) {
                    continue;
                }
                if selected.is_some() {
                    return Ok(None);
                }
                let mut task_set = None;
                for candidate in sets.task_sets() {
                    context.poll()?;
                    if candidate.name() == claim.task_set() {
                        task_set = Some(candidate);
                        break;
                    }
                }
                let Some(task_set) = task_set else {
                    return Ok(None);
                };
                let mut first: Option<&filament_checked::model::task::CheckedRelease> = None;
                for release in sets.releases() {
                    context.poll()?;
                    if release.task_set() != task_set.name() {
                        continue;
                    }
                    if let Some(held) = first {
                        context.poll()?;
                        if held.operation().model() != release.operation().model()
                            || held.operation().key().package != release.operation().key().package
                        {
                            return Ok(None);
                        }
                    } else {
                        first = Some(release);
                    }
                }
                let Some(first) = first else {
                    return Ok(None);
                };
                context.reserve_bytes(0)?;
                selected = Some((sets, claim, task_set, first));
            }
        }
        Ok(selected)
    }

    /// Task premises for an unambiguous authored claim name.
    #[implements("FR-940-AC-76")]
    pub(in super::super) fn task_sets_named(
        &self,
        name: &str,
    ) -> Option<&'a filament_checked::model::task::CheckedTaskSets> {
        let mut matches = self.task_sets.iter().flat_map(|sets| {
            sets.claims()
                .iter()
                .filter(move |claim| claim.name() == name)
                .map(move |_| sets)
        });
        let selected = matches.next()?;
        matches.next().is_none().then_some(selected)
    }
}

impl<'p> PackageModelInput<'p> {
    /// Borrow the selected original task premises before constructing an engine.
    ///
    /// # Errors
    /// The caller's bounds or storage stop preparation.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    pub fn prepare_task_selection(
        &self,
        declaration: &CheckedNodeId,
        ordinal: u64,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<
        Option<TaskProductSelection<'_>>,
        fsl_package_read::input_preparation::InputPreparationFailure,
    > {
        use fsl_package_read::input_preparation::InputPreparation;
        let mut context = InputPreparation::new(
            bounds,
            storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "task-product-selection",
            },
        );
        for (at, (identity, held_ordinal)) in self.task_input_identities.iter().enumerate() {
            context.poll()?;
            if *held_ordinal != ordinal
                || !fsl_package_base::wire_id::compare_node_ids_native(
                    identity,
                    declaration,
                    &mut context,
                )?
                .is_eq()
            {
                continue;
            }
            context.poll()?;
            let Some(sets) = self.task_sets.get(at) else {
                return Ok(None);
            };
            let [claim] = sets.claims() else {
                return Ok(None);
            };
            let [task_set] = sets.task_sets() else {
                return Ok(None);
            };
            context.poll()?;
            if task_set.name() != claim.task_set() {
                return Ok(None);
            }
            let mut first = None;
            for release in sets.releases() {
                context
                    .poll()?;
                if release.task_set() != task_set.name() {
                    continue;
                }
                if let Some(held) = first {
                    let held: &filament_checked::model::task::CheckedRelease = held;
                    context.poll()?;
                    if held.operation().model() != release.operation().model()
                        || held.operation().key().package != release.operation().key().package
                    {
                        return Ok(None);
                    }
                } else {
                    first = Some(release);
                }
            }
            if let Some(first) = first {
                context.reserve_bytes(0)?;
                return Ok(Some((sets, claim, task_set, first)));
            }
            return Ok(None);
        }
        Ok(None)
    }
}
