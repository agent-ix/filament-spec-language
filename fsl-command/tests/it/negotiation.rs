// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FSpec FR-290 negotiation `fsl_command::command::run` takes (FR-961),
//! as a test double of the driver's adapter over CG's `negotiate_item`.

/// One candidate is `supported`, none `unsupported`, several
/// `invalid-request` `ambiguous-backend`, and an unregistered named backend
/// `invalid-request` `unknown-backend`.
pub(crate) struct Fr290;

impl fsl_analyze::analyze::document::Negotiate for Fr290 {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        use fsl_analyze::analyze::{DispositionDiagnostic, Payload};
        use fsl_route::routing::RouteDisposition;
        use fsl_route::NegotiationOutcome;
        Ok(match candidates {
            fsl_route::CandidateOutcome::UnknownBackend(backend) => (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic {
                    code: NegotiationOutcome::UnknownBackend.code(),
                    payload: Payload::Backend(backend.clone()),
                }),
            ),
            fsl_route::CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (RouteDisposition::Supported(candidate.clone()), None),
                [] => (
                    RouteDisposition::Unsupported,
                    Some(DispositionDiagnostic {
                        code: NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        payload: Payload::Kind(item.kind),
                    }),
                ),
                _ => (
                    RouteDisposition::InvalidRequest,
                    Some(DispositionDiagnostic::new(
                        NegotiationOutcome::AmbiguousBackend.code(),
                    )),
                ),
            },
        })
    }
}

/// An FR-290 negotiation that lives as long as the program, for requests that
/// outlive the statement building them.
pub(crate) fn fr290() -> &'static mut Fr290 {
    Box::leak(Box::new(Fr290))
}
