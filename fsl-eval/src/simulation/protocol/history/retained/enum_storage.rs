// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native enum owners in the SAME request retained-value walker.

use ix_trace_rs::implements;

use super::{
    push, reserve_slot, retain, work, LogicalValueRetention, ProjectionStop, Seen, StorageId, Task,
    PAYLOAD, REFERENCE,
};
use filament_exact::{ValueArc, VariantId};
use filament_semantic_value::enumeration::{EnumMemberIndex, EnumValue};

impl LogicalValueRetention<'_> {
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::protocol::history) fn retain_enum_members(
        &mut self,
        index: &EnumMemberIndex,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::EnumMembers(index))
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::protocol::history) fn mark_enum_members(
        &mut self,
        index: &EnumMemberIndex,
    ) -> Result<(), ProjectionStop> {
        debug_assert!(self.mark.is_some());
        self.walk(Task::EnumMembers(index))
    }

    #[implements("FR-226-AC-13")]
    fn enum_owner_position(
        &self,
        index: &EnumMemberIndex,
    ) -> Result<Option<usize>, ProjectionStop> {
        work(self.owner, 1)?;
        let mut held = self.seen.iter().enumerate();
        loop {
            work(self.owner, 1)?;
            let Some((position, held)) = held.next() else {
                break;
            };
            if matches!(held, Seen::EnumMembers(held) if held.shares_storage_with(index)) {
                return Ok(Some(position));
            }
        }
        Ok(None)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn enum_members<'value>(
        &mut self,
        index: &'value EnumMemberIndex,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        let held = self.enum_owner_position(index)?;
        if let Some(marked) = self.mark.as_mut() {
            if let Some(position) = held {
                work(self.owner, 1)?;
                let mut visited = marked.enum_roots.iter();
                loop {
                    work(self.owner, 1)?;
                    let Some(visited) = visited.next() else { break };
                    if *visited == position {
                        return Ok(());
                    }
                }
                push(self.owner, &mut marked.enum_roots, position)?;
            }
            // Untracked prior-input parents still lend their actual children
            // for marking; no new input payload/pin is granted by baseline.
        } else {
            if held.is_some() {
                return Ok(());
            }
            let owner = self.owner;
            let pin = index.pin_with_admission(&mut || {
                retain(owner, REFERENCE)?;
                reserve_slot(owner, &mut self.seen)
            })?;
            self.seen.push(Seen::EnumMembers(pin));
            self.payload(PAYLOAD)?;
        }
        let owner = self.owner;
        let mut before = || work(owner, 1);
        let entries = index.entries_with_admission(&mut before)?;
        for entry in entries {
            let (variant, member) = entry?;
            // Official SV1542ad original OrderedIndex has ONE Vec<(K,V)>; these
            // are already initialized input rows, not a future-copy grant.
            self.payload_sequence::<(VariantId, EnumValue)>(1)?;
            push(owner, pending, Task::Variant(variant))?;
            push(owner, pending, Task::Node(member.declaration_ref()))?;
            push(owner, pending, Task::Node(member.member_ref()))?;
            self.payload_text(member.case())?;
            self.payload(REFERENCE)?;
            push(
                owner,
                pending,
                Task::EnumMemberNames(member.declaration_members_owner()),
            )?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn enum_member_names(
        &mut self,
        names: &ValueArc<Vec<String>>,
    ) -> Result<(), ProjectionStop> {
        if self.remember(
            StorageId::EnumMemberNames(ValueArc::as_ptr(names) as usize),
            || Seen::EnumMemberNames(ValueArc::clone(names)),
        )? {
            self.payload(PAYLOAD)?;
            self.payload_sequence::<String>(names.len())?;
            work(self.owner, 1)?;
            let mut names = names.iter();
            loop {
                work(self.owner, 1)?;
                let Some(name) = names.next() else { break };
                self.payload_text(name)?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticUsage};
    use ix_trace_rs::trace;

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_enum_index_retention_uses_actual_shared_owner_and_original_mark_pass() {
        // Real native empty indexes are distinct owned allocations. This
        // qualifies opaque-owner storage identity, not enum semantic admission.
        let index = EnumMemberIndex::default();
        let other = EnumMemberIndex::default();
        let shared = index
            .pin_with_admission(&mut || Ok::<_, core::convert::Infallible>(()))
            .expect("actual native shallow pin");
        assert!(index.shares_storage_with(&shared));
        assert!(!index.shares_storage_with(&other));
        let owner = DiagnosticBudget::new(
            100_000_000,
            super::super::super::source_tests::LIMITS,
            &Cancel::new(),
        );
        let mut retained = LogicalValueRetention::new(&owner);
        retained
            .retain_enum_members(&index)
            .expect("actual native index input");
        retained
            .retain_enum_members(&shared)
            .expect("same native root");
        assert_eq!(
            retained
                .seen
                .iter()
                .filter(|pin| matches!(pin, Seen::EnumMembers(_)))
                .count(),
            1
        );
        retained
            .retain_enum_members(&other)
            .expect("independent equal empty index");
        assert_eq!(
            retained
                .seen
                .iter()
                .filter(|pin| matches!(pin, Seen::EnumMembers(_)))
                .count(),
            2
        );
        retained.begin_mark();
        retained
            .mark_enum_members(&shared)
            .expect("same native owner marks its original root");
        let plan = retained
            .finish_mark()
            .expect("actual existing atomic mark preparation");
        retained.sweep(plan);
        assert!(retained
            .enum_owner_position(&index)
            .expect("same native sharing probe")
            .is_some());
        assert!(retained
            .enum_owner_position(&other)
            .expect("independent native owner probe")
            .is_none());
        retained.begin_mark();
        let plan = retained.finish_mark().expect("empty native baseline");
        retained.sweep(plan);
        assert!(retained
            .enum_owner_position(&index)
            .expect("actual dead ledger root removed")
            .is_none());
        // Opaque native index has no Weak/count API. This asserts actual ledger
        // pin release; it does not pretend the still-held input deallocated.
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn checked_source_enum_members_keep_one_actual_name_owner_through_original_gc() {
        use crate::simulation::sampled::world::{Model, World};
        let world = World::with_profiles(
            &Model {
                package: "test/native-enum-input-storage",
                object: "Cell",
                population: "cells",
                key: "c",
                integers: Vec::new(),
                fields: Vec::new(),
                operations: Vec::new(),
                body: r#"
ordered enum Mode { READY, DONE }
function same using e(left: Mode, right: Mode): Boolean pure { left = right }
"#
                .to_owned(),
                initial: serde_json::json!({}),
            },
            &[("e", "filament.value.complete/v1")],
        );
        let index = world.package.checked().scope().enum_member_index();
        let entries: Vec<_> = index.entries().collect();
        assert_eq!(
            entries.len(),
            2,
            "real checking produced both declared members"
        );
        let names = ValueArc::clone(entries[0].1.declaration_members_owner());
        assert!(entries
            .iter()
            .all(|(_, member)| ValueArc::ptr_eq(&names, member.declaration_members_owner())));
        let outside = ValueArc::strong_count(&names);
        let owner = DiagnosticBudget::new(
            100_000_000,
            super::super::super::source_tests::LIMITS,
            &Cancel::new(),
        );
        let mut retained = LogicalValueRetention::new(&owner);
        retained
            .retain_enum_members(index)
            .expect("actual populated native input index");
        assert_eq!(
            ValueArc::strong_count(&names),
            outside + 1,
            "ledger pins the actual shared member-name allocation once"
        );
        retained
            .retain_enum_members(index)
            .expect("same original enum owner");
        assert_eq!(ValueArc::strong_count(&names), outside + 1);
        assert_eq!(
            retained
                .seen
                .iter()
                .filter(|held| matches!(held, Seen::EnumMemberNames(_)))
                .count(),
            1
        );
        retained.begin_mark();
        retained
            .mark_enum_members(index)
            .expect("actual original enum baseline");
        let marked = retained.finish_mark().expect("funded native mark pass");
        retained.sweep(marked);
        assert_eq!(ValueArc::strong_count(&names), outside + 1);
        retained.begin_mark();
        let dead = retained.finish_mark().expect("actual empty root pass");
        retained.sweep(dead);
        assert_eq!(
            ValueArc::strong_count(&names),
            outside,
            "original ledger releases its pin; checked input and probe still live"
        );
    }

    fn run(grant: u64, work: u64) -> (Result<(), ProjectionStop>, DiagnosticUsage) {
        let index = EnumMemberIndex::default();
        let limits = filament_exact::ScalarLimits {
            work_units: work,
            ..super::super::super::source_tests::LIMITS
        };
        let owner = DiagnosticBudget::new(grant, limits, &Cancel::new());
        let mut retained = LogicalValueRetention::new(&owner);
        let result = retained.retain_enum_members(&index);
        owner.cancel(CancelCause::Requested);
        if result.is_err() {
            assert!(
                retained.seen.is_empty(),
                "failed native registration rolls back its actual strong pin"
            );
        }
        (result, owner.usage())
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_enum_owner_registration_keeps_zero_exact_and_cancelled_denial_prefixes() {
        let (result, exact) = run(100_000_000, 1_000_000);
        result.expect("real native empty-index storage pipeline");
        for grant in [
            0,
            exact.retained_bytes - 1,
            exact.retained_bytes,
            exact.retained_bytes + 1,
        ] {
            let (result, used) = run(grant, 1_000_000);
            if grant >= exact.retained_bytes {
                result.expect("same native initialized input fits");
                assert_eq!(used, exact);
            } else {
                assert!(matches!(
                    result,
                    Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
                ));
                assert!(used.retained_bytes <= grant);
            }
        }
        for work in [
            0,
            exact.work_units - 1,
            exact.work_units,
            exact.work_units + 1,
        ] {
            let (result, used) = run(100_000_000, work);
            if work >= exact.work_units {
                result.expect("actual native callback/ledger work fits");
                assert_eq!(used, exact);
            } else {
                assert!(matches!(
                    result,
                    Err(ProjectionStop::Owned(BudgetStop::Accounting(_)))
                ));
                assert!(used.work_units <= work);
            }
        }
    }
}
