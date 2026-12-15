// SPDX-License-Identifier: AGPL-3.0-or-later
//! Eligibility for a checked property with an authored induction.

use super::*;

/// Recognize the exact checked property body before adapting parameter domains.
/// A projection failure must never route this claim to finite enumeration.
#[implements("FSpec-FR-347-AC-2")]
pub(crate) fn applies(package: &CheckedPackage, item: &ClaimItem) -> bool {
    let graph = package.checker_record();
    item.kind == Capability::ValueValidity
        && matches!(item.claim.origin().role().as_str(), "claim" | "declaration")
        && graph.inductions().iter().any(|declaration| {
            graph
                .semantic_graph()
                .node(declaration.property().clone())
                .and_then(|node| node.function_body())
                .as_ref()
                == Some(item.claim.node())
        })
        && graph
            .checked()
            .occurrences()
            .resolve(item.claim.node(), item.claim.origin())
            .is_some()
}

#[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
pub(super) fn source(
    package: &CheckedPackage,
    registry: &Registry,
    resolved: ResolvedItem,
) -> ResolvedItem {
    let ResolvedItem::Claim(claim) = resolved else {
        return resolved;
    };
    if applies(package, &claim.item) {
        negotiate(registry, claim)
    } else {
        ResolvedItem::Claim(claim)
    }
}

#[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
pub(super) fn negotiate(registry: &Registry, mut claim: Box<ResolvedClaim>) -> ResolvedItem {
    claim.item.extent = ExtentClassification::Unbounded {
        finite_bound_available: false,
    };
    claim
        .candidates
        .restrict_to_induction(|id| registry.descriptor(id));
    claim.item.candidates = candidate_list(&claim.candidates);
    if matches!(&claim.candidates, CandidateOutcome::Candidates(set) if set.candidates().is_empty())
    {
        let record = TerminalRecord::disposition_unsupported(
            claim.item.request_index,
            fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
            Payload::Induction.detail(),
        );
        return ResolvedItem::SettledClaim {
            claim,
            record: Box::new(record),
        };
    }
    ResolvedItem::Claim(claim)
}

/// A typed request can supply its own negotiated disposition. Never dispatch
/// an induction to an incapable backend, even with that external selection.
#[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
pub(crate) fn refusal<'a>(
    engines: &Engines,
    negotiated: &NegotiatedItem,
    family: Option<filament_checked::model::capability::DeclarationFamily>,
) -> Option<super::super::AnalyzeItem<'a>> {
    match &negotiated.disposition {
        RouteDisposition::InvalidRequest => return None,
        RouteDisposition::Supported(candidate) => {
            let engine = engines.get(candidate.id())?;
            if engine.descriptor().supports_induction() && engine.provider().is_some() {
                return None;
            }
        }
        RouteDisposition::Unsupported | RouteDisposition::RequiresBound => {}
    }
    let item = &negotiated.item;
    Some(
        super::super::AnalyzeItem::unadapted(item.request_index, item.kind, family)
            .required(item.options.required)
            .disposed(
                RouteDisposition::Unsupported,
                Some(DispositionDiagnostic {
                    code: fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                    payload: Payload::Induction,
                }),
            ),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_foundation::bound::DomainKind;
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, ProviderParty};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-347-AC-2")]
    fn induction_requires_opt_in_and_unbounded_value_validity_even_when_named() {
        let mut registry = Registry::new();
        let descriptor = |name, mode| {
            BackendDescriptor::new(
                Candidate::new(BackendId::new(name)),
                ProviderOrigin::Linked,
                ProviderParty::FirstParty,
                [(Capability::ValueValidity, mode)],
                Some(BTreeSet::from([DomainKind::Collection])),
                None,
            )
            .unwrap()
        };
        registry
            .register(descriptor("ordinary", Mode::Unbounded))
            .unwrap();
        registry
            .register(descriptor("bounded", Mode::Bounded).with_induction())
            .unwrap();
        registry
            .register(descriptor("complete", Mode::Unbounded).with_induction())
            .unwrap();
        let eligible = |named: Option<&BackendId>| {
            let mut candidates = registry.candidates(Capability::ValueValidity, named);
            candidates.restrict_to_induction(|id| registry.descriptor(id));
            candidates
        };
        let complete = BackendId::new("complete");
        for named in [None, Some(&complete)] {
            assert_eq!(
                candidate_list(&eligible(named)),
                [Candidate::new(complete.clone())]
            );
        }
        for name in ["ordinary", "bounded"] {
            assert!(
                matches!(eligible(Some(&BackendId::new(name))), CandidateOutcome::Candidates(set) if set.candidates().is_empty())
            );
        }
        assert!(matches!(
            eligible(Some(&BackendId::new("unknown"))),
            CandidateOutcome::UnknownBackend(_)
        ));
    }
}
