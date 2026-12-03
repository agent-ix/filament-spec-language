// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the actual recorded native source points before diagnostic execution.

use ix_trace_rs::implements;

use filament_exact::{NodeKey, Origin, ReservationDenied};
use filament_semantic_value::location::ExpressionLocation;

use super::footprint::FootprintBudget;
use super::FslCheckedGraph;
use crate::source::BodyTerm;

impl FslCheckedGraph {
    /// Borrow this original checked protocol's lowered binder/point keys.
    /// All possible native text-index comparison work is admitted before the
    /// original lookup; neither the source owner nor its key table is copied.
    ///
    /// # Errors
    /// The caller's exact work/cancellation error, unchanged.
    #[implements("FR-226-AC-13")]
    pub fn diagnostic_protocol_keys_with_work<E>(
        &self,
        name: &str,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&super::CheckedProtocolNodeKeys>, E> {
        work(1)?;
        let mut keys = self.protocol_node_keys.keys();
        loop {
            work(1)?;
            let Some(candidate) = keys.next() else { break };
            work(1)?;
            for text in [candidate.as_str(), name] {
                for _ in 0..text.len() {
                    work(1)?;
                }
            }
        }
        Ok(self.protocol_node_keys(name))
    }

    /// The original native occurrence at an actual semantic location under
    /// caller admission. Missing recorded metadata remains genuinely absent.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn diagnostic_point_at_with_budget<'a>(
        &'a self,
        location: &ExpressionLocation,
        budget: &mut (impl FootprintBudget + ?Sized),
    ) -> Result<Option<(&'a NodeKey, &'a Origin)>, ReservationDenied> {
        super::observation::admit_location_match_with_work(location, &mut |units| {
            budget.work(units)
        })?;
        budget.work(1)?;
        let mut locations = self.occurrences_by_location.keys();
        loop {
            budget.work(1)?;
            let Some(candidate) = locations.next() else {
                break;
            };
            super::observation::location_equal_with_work(candidate, location, &mut |units| {
                budget.work(units)
            })?;
        }
        let Some(occurrences) = self.occurrences_by_location.get(location) else {
            return Ok(None);
        };
        self.point_in_rows(occurrences, budget)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn point_in_rows<'a>(
        &'a self,
        occurrences: &'a [(NodeKey, Origin)],
        budget: &mut (impl FootprintBudget + ?Sized),
    ) -> Result<Option<(&'a NodeKey, &'a Origin)>, ReservationDenied> {
        let mut rows = occurrences.iter();
        loop {
            budget.work(1)?;
            let Some((node, origin)) = rows.next() else {
                break;
            };
            let semantic = self.semantic_graph.node_ref_with_budget(node, budget)?;
            if matches!(
                semantic.map(|node| node.body()),
                Some(BodyTerm::Application(_))
            ) {
                return Ok(Some((node, origin)));
            }
        }
        Ok(occurrences.first().map(|(node, origin)| (node, origin)))
    }

    /// Whether these graphs retain the same original checked owner token.
    /// Exact native clones preserve it; equal package names, locations or
    /// checked contents never establish this ownership relation.
    #[implements("FR-226-AC-13")]
    pub fn shares_checked_owner_with(&self, other: &Self) -> bool {
        self.graph_identity.matches(&other.graph_identity)
    }

    /// Whether this original check owns the body's actual identity token.
    /// Exact native clones preserve that token. Literal-only bodies still have
    /// an owner row even though their individual node keys can be absent.
    /// Work covers the original scalar-key lookup before it runs; no source
    /// location, body contents or wrapper address establishes this relation.
    #[implements("FR-226-AC-13")]
    pub fn authenticates_checked_body_with_work<E>(
        &self,
        body: &super::ir::CheckedBody,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<bool, E> {
        work(1)?;
        let identity = body.identity();
        let owner = std::sync::Arc::as_ptr(identity) as usize;
        for _ in 0..self.checked_node_keys.len() {
            work(1)?;
        }
        let Some(retained) = self.checked_node_keys.get(&owner) else {
            return Ok(false);
        };
        Ok(std::sync::Arc::ptr_eq(identity, &retained.owner))
    }

    /// Visit this original graph's recorded locations and the native occurrence
    /// the evaluator selects there: the first application, else the first row.
    ///
    /// No node, origin, location or iterator product is copied. The callback
    /// borrows the original owner row and its actual caller budget. Work denial
    /// retains the caller's error and stops before the next owner access.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn try_for_each_diagnostic_point<'a, B, E>(
        &'a self,
        budget: &mut B,
        visit: &mut impl FnMut(
            &'a ExpressionLocation,
            Option<(&'a NodeKey, &'a Origin)>,
            &mut B,
        ) -> Result<(), E>,
    ) -> Result<(), E>
    where
        B: FootprintBudget + ?Sized,
        E: From<ReservationDenied>,
    {
        budget.work(1)?;
        let mut locations = self.occurrences_by_location.iter();
        loop {
            budget.work(1)?;
            let Some((location, occurrences)) = locations.next() else {
                break;
            };
            let selected = self.point_in_rows(occurrences, budget)?;
            visit(location, selected, budget)?;
        }
        Ok(())
    }
}
