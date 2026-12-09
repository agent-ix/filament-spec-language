// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-057-AC-15: the one negotiation cause type.

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::BackendId;
use fsl_route::{NegotiationCause, NegotiationOutcome};
use ix_trace_rs::trace;

const KIND: Capability = Capability::OperationContract;

fn id(name: &str) -> BackendId {
    BackendId::new(name)
}

#[test]
#[trace("TC-155", "FR-057-AC-15", "FR-575-AC-4")]
fn outcomes_spell_their_codes_and_causes_carry_payloads() {
    assert_eq!(
        NegotiationOutcome::UnknownBackend.code(),
        CatalogCode::new("invalid_capability", "unknown-backend")
    );
    assert_eq!(
        NegotiationOutcome::AmbiguousBackend.code(),
        CatalogCode::new("invalid_capability", "ambiguous-backend")
    );
    assert_eq!(
        NegotiationOutcome::UnsupportedRequestedCapability.code(),
        CatalogCode::new("unsupported_projection", "unsupported-requested-capability")
    );

    let causes = [
        (
            NegotiationCause::UnknownBackend(id("z")),
            NegotiationOutcome::UnknownBackend,
        ),
        (
            NegotiationCause::AmbiguousBackend(vec![id("a"), id("b")]),
            NegotiationOutcome::AmbiguousBackend,
        ),
        (
            NegotiationCause::UnsupportedRequestedCapability(KIND, Some(id("a"))),
            NegotiationOutcome::UnsupportedRequestedCapability,
        ),
    ];
    for (cause, outcome) in causes {
        assert_eq!(cause.outcome(), outcome);
        assert_eq!(cause.code(), outcome.code());
    }
}
