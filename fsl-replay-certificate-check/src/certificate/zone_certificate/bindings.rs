// SPDX-License-Identifier: AGPL-3.0-or-later
//! Evidence that requires a recomputed edge even when every successor
//! already has coverage elsewhere in the certificate.

use filament_exact::{Charge, ChargePoint, Integer};
use ix_trace_rs::implements;
use serde::Deserialize;

use super::{
    at_edge, reject, CertificateRule, Checker, Halt, IncompleteCause, ModelCheckLimit, SilentMove,
    Step, ZoneCertificateVerdict,
};

#[derive(Deserialize)]
struct Kind<'a> {
    #[serde(rename = "type")]
    tag: &'a str,
}

impl<O> Checker<'_, '_, O> {
    // A candidate's death must follow from the independent recomputation.
    pub(super) fn check_deaths(&self, node: usize) -> Step<(), O> {
        for &index in &self.leaving[node] {
            if matches!(
                self.certificate.edges[index].silent,
                Some(SilentMove::Dies { .. })
            ) && self.covers[index].is_none()
            {
                return reject(CertificateRule::SuccessorsDiffer, at_edge(index));
            }
        }
        Ok(())
    }

    /// A match in reach() already compared the complete recomputed argument
    /// identity, including the source object's live slot coordinates. Require
    /// such a match even for a surplus edge or one from an unreached node.
    #[implements("FR-245-AC-20", "FSpec-FR-418-AC-23")]
    pub(super) fn check_unmatched_places(&self) -> Step<(), O> {
        let mut meter = self.shape_meter();
        for (index, edge) in self.certificate.edges.iter().enumerate() {
            self.poll()?;
            if self.covers[index].is_some() {
                continue;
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
        Ok(())
    }
}
