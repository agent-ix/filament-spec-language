// SPDX-License-Identifier: AGPL-3.0-or-later
//! Guard forms expressible by the existing flat timed-clause carrier.

use filament_checked::model::timed::{CheckedClockGuard, CheckedClockGuardPart, ClockSlotRef};
use fsl_forms::QuantifierKind;
use ix_trace_rs::implements;

use super::TimedModelDraft;
use crate::check::source_facts::PartFacts;

type GuardPart<'a> = (
    &'a CheckedClockGuardPart,
    &'a PartFacts,
    Option<(QuantifierKind, &'a str)>,
);

impl TimedModelDraft {
    /// Read the same representable guard part for omission checks and lowering.
    /// A single atomic family keeps its quantifier around its original body;
    /// grouped or nested families require a richer carrier.
    #[implements("FR-230-AC-70", "FR-940-AC-6")]
    pub(crate) fn wire_guard_part<'a>(
        &'a self,
        guard: &CheckedClockGuard,
        part: &'a CheckedClockGuardPart,
        facts: &'a PartFacts,
    ) -> Option<GuardPart<'a>> {
        if part.families().is_empty() {
            return Some((part, facts, None));
        }
        if self
            .guards()
            .iter()
            .filter(|candidate| candidate.operation() == guard.operation())
            .count()
            != 1
        {
            return None;
        }
        let (child, child_facts, each) = self.atomic_family_part(part, facts)?;
        let [name] = facts.family_names.as_slice() else {
            return None;
        };
        Some((
            child,
            child_facts,
            Some((
                if each {
                    QuantifierKind::Forall
                } else {
                    QuantifierKind::Exists
                },
                name.as_str(),
            )),
        ))
    }

    #[implements("FR-230-AC-70", "FR-940-AC-6")]
    fn atomic_family_part<'a>(
        &'a self,
        part: &'a CheckedClockGuardPart,
        facts: &'a PartFacts,
    ) -> Option<(&'a CheckedClockGuardPart, &'a PartFacts, bool)> {
        let [family] = part.families() else {
            return None;
        };
        let [child] = family.parts() else { return None };
        let [family_facts] = facts.families() else {
            return None;
        };
        let [child_facts] = family_facts.as_slice() else {
            return None;
        };
        if part.data().is_some()
            || !part.presences().is_empty()
            || !part.element_presences().is_empty()
            || !part.elements().is_empty()
            || !part.binders().is_empty()
            || !part.clocks().is_empty()
            || part.empty_collection_branch()
            || child.data().is_some()
            || !child.presences().is_empty()
            || !child.element_presences().is_empty()
            || !child.elements().is_empty()
            || !child.families().is_empty()
            || child.empty_collection_branch()
            || child.clocks().is_empty()
        {
            return None;
        }
        let [binding] = child.binders() else {
            return None;
        };
        if binding.path() != family.path() || binding.slot() != ClockSlotRef::Family {
            return None;
        }
        for constraint in child.clocks() {
            if constraint.parameter().is_some()
                || !constraint.via().is_empty()
                || constraint.slots() != [ClockSlotRef::Family]
                || constraint.binding() != Some(binding)
            {
                return None;
            }
            let mut shapes = self.clocks().get(constraint.clock().index())?.slots();
            let shape = shapes.next()?;
            if shapes.next().is_some()
                || !shape.ordered()
                || shape.unique()
                || shape.is_map()
                || (*shape).max().is_some()
            {
                return None;
            }
        }
        Some((child, child_facts, family.each()))
    }
}
