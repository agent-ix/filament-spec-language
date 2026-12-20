// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence that requires a recomputed edge even when every successor
//! already has coverage elsewhere in the certificate.

use ix_trace_rs::implements;
use serde::Deserialize;

use super::{
    at_edge, reject, CertificateLocus, CertificateRule, Checker, Halt, SilentMove, Step,
    ZoneCertificateVerdict,
};

#[derive(Deserialize)]
struct Kind<'a> {
    #[serde(rename = "type")]
    tag: &'a str,
}

impl<O> Checker<'_, '_, '_, '_, O> {
    /// A match in reach() already compared the complete recomputed argument
    /// identity, including the source object's live slot coordinates. Require
    /// such a match even for a surplus edge or one from an unreached node.
    #[implements("FR-245-AC-20", "FSpec-FR-418-AC-23")]
    pub(super) fn check_edge_bindings(&mut self, node: usize) -> Step<(), O> {
        let failure = self.refinement_failures.remove(&node);
        for &index in &self.leaving[node] {
            self.poll()?;
            self.count_live_work(1)?;
            if matches!(failure.as_ref().map(|failure| &failure.at),
                Some(CertificateLocus::ZoneEdge { edge, .. }) if usize::try_from(*edge) == Ok(index))
            {
                break;
            }
            if self.covers[index].is_some() {
                continue;
            }
            let edge = &self.certificate.edges[index];
            if self.states[node].is_some() && matches!(edge.silent, Some(SilentMove::Dies { .. })) {
                return reject(CertificateRule::SuccessorsDiffer, at_edge(index));
            }
            let Some(transition) = &edge.transition else {
                continue;
            };
            for argument in transition.arguments() {
                self.poll()?;
                if matches!(
                    serde_json::from_str::<Kind<'_>>(argument),
                    Ok(Kind { tag: "clock_place" })
                ) {
                    return reject(CertificateRule::SuccessorsDiffer, at_edge(index));
                }
            }
        }
        if let Some(rejection) = failure {
            return Err(Halt::Verdict(ZoneCertificateVerdict::Rejected(rejection)));
        }
        Ok(())
    }
}
