// SPDX-License-Identifier: AGPL-3.0-or-later
//! C5 loop loans. Only the shared temporal checker can issue these values.

/// Opaque proof that the checked protocol request admits this exact loop with
/// zero counted progress on every edge, including the closing edge.
///
/// The checked protocol owner issues this value only after validating the
/// request and every loop edge, including the closing edge. Consumers cannot
/// create it from a boolean or a `counted_edge` observation.
#[derive(Debug)]
pub struct ZeroCountProtocolAdmission<'a, Request, Edge> {
    original_request: &'a Request,
    ordered_edges: &'a [Edge],
    _private: (),
}

impl<'a, Request, Edge> ZeroCountProtocolAdmission<'a, Request, Edge> {
    /// Original checked request bound to this proof.
    #[must_use]
    pub const fn original_request(&self) -> &'a Request {
        self.original_request
    }

    /// Complete ordered loop edges, including the closing edge.
    #[must_use]
    pub const fn ordered_edges(&self) -> &'a [Edge] {
        self.ordered_edges
    }
}

/// Complete loop observation bound to its original checked request and the
/// full ordered edge sequence, including the closing edge.
///
/// This type has no public constructor. A checked owner may issue it after
/// establishing loop completeness. Ordinary bounded lassos carry no admission
/// proof and remain refused by consumers that require protocol authorization.
#[derive(Debug)]
pub struct CompleteLoopObservation<'a, Request, Edge> {
    original_request: &'a Request,
    ordered_edges: &'a [Edge],
    admission: Option<ZeroCountProtocolAdmission<'a, Request, Edge>>,
}

impl<'a, Request, Edge> CompleteLoopObservation<'a, Request, Edge> {
    /// Original checked request that produced this loop.
    #[must_use]
    pub const fn original_request(&self) -> &'a Request {
        self.original_request
    }

    /// Every edge in canonical loop order, including the closing edge.
    #[must_use]
    pub const fn ordered_edges(&self) -> &'a [Edge] {
        self.ordered_edges
    }

    /// Checked protocol admission for the exact request and edge sequence.
    /// Ordinary loops do not carry this proof.
    #[must_use]
    pub const fn protocol_admission(
        &self,
    ) -> Option<&ZeroCountProtocolAdmission<'a, Request, Edge>> {
        self.admission.as_ref()
    }
}

#[cfg(test)]
mod compile_controls {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-11")]
    fn protocol_observation_lends_its_original_loop() {
        let request = 17_u32;
        let edges = [2_u32, 3, 5];
        let observation = CompleteLoopObservation {
            original_request: &request,
            ordered_edges: &edges,
            admission: Some(ZeroCountProtocolAdmission {
                original_request: &request,
                ordered_edges: &edges,
                _private: (),
            }),
        };
        let proof = observation.protocol_admission().expect("checked loop");
        assert!(std::ptr::eq(proof.original_request(), &request));
        assert!(std::ptr::eq(proof.ordered_edges(), &edges[..]));
        let ordinary = CompleteLoopObservation {
            admission: None,
            ..observation
        };
        assert!(ordinary.protocol_admission().is_none());
    }
}
