// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence that requires a recomputed edge even when every successor
//! already has coverage elsewhere in the certificate.

use filament_exact::{Charge, ChargePoint, Integer};
use ix_trace_rs::implements;
use serde::Deserialize;

use super::{
    at_edge, reject, CertificateLocus, CertificateRule, Checker, Halt, IncompleteCause,
    ModelCheckLimit, SilentMove, Step, ZoneCertificateVerdict,
};

#[derive(Deserialize)]
struct Kind<'a> {
    #[serde(rename = "type")]
    tag: &'a str,
}

impl<O> Checker<'_, '_, O> {
    /// A match in reach() already compared the complete recomputed argument
    /// identity, including the source object's live slot coordinates. Require
    /// such a match even for a surplus edge or one from an unreached node.
    #[implements("FR-245-AC-20", "FSpec-FR-418-AC-23")]
    pub(super) fn check_edge_bindings(&mut self, node: usize) -> Step<(), O> {
        let failure = self.refinement_failures.remove(&node);
        let mut meter = self.shape_meter();
        for &index in &self.leaving[node] {
            self.poll()?;
            self.charge_live_work(1)?;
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
                let units = u64::try_from(argument.len()).unwrap_or(u64::MAX);
                if let Err(stop) =
                    meter.charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
                {
                    self.poll()?;
                    return Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
                        IncompleteCause::LimitReached {
                            limit: ModelCheckLimit::EvaluationMeter {
                                counter: stop.limit_kind,
                            },
                            value: stop.limit,
                            required: None,
                        },
                    )));
                }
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
