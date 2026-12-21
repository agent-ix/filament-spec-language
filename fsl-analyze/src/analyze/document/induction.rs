// SPDX-License-Identifier: AGPL-3.0-or-later
//! Eligibility for a checked property with an authored induction.

use super::*;
use filament_semantic_value::location::ExpressionOwner;

#[implements("FSpec-FR-347-AC-2")]
pub(super) fn value_clause_occurrence(
    package: &CheckedPackage,
    node: &filament_exact::NodeKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<OccurrenceKey>, filament_exact::Stop> {
    let graph = package.checker_record();
    let Some(body) = graph
        .semantic_graph()
        .node(node.clone())
        .and_then(|node| node.function_body())
    else {
        return Ok(None);
    };
    Ok(graph
        .occurrences(bounds, storage)?
        .filter(|(key, origin, _)| {
            *key == body && matches!(origin.role().as_str(), "claim" | "declaration")
        })
        .map(|(key, origin, _)| OccurrenceKey::new(key, origin))
        .filter(|claim| {
            clause_owner(package, claim).is_none_or(|owner| {
                graph
                    .checked()
                    .functions()
                    .callable(owner)
                    .is_some_and(|function| function.identity() == node)
            })
        })
        .find(|clause| crate::claim_family::boolean_expression(graph, clause)))
}

/// Equal predicate bodies may share a structural node. The source occurrence
/// still belongs to the function that declared it, including a non-property
/// sibling that happens to have the same expression.
#[implements("FSpec-FR-347-AC-2")]
pub(crate) fn clause_owner<'a>(
    package: &'a CheckedPackage,
    claim: &OccurrenceKey,
) -> Option<&'a str> {
    let graph = package.checker_record();
    if graph.inductions().is_empty()
        || !matches!(claim.origin().role().as_str(), "claim" | "declaration")
    {
        return None;
    }
    let location = graph
        .checked()
        .occurrences()
        .resolve(claim.node(), claim.origin())?;
    match &location.origin {
        ExpressionOwner::Body { function, .. } => Some(function),
        _ => None,
    }
}

/// Recognize the exact checked property body before adapting parameter domains.
/// A projection failure must never route this claim to finite enumeration.
#[implements("FSpec-FR-347-AC-2")]
pub(crate) fn applies(package: &CheckedPackage, item: &ClaimItem) -> bool {
    let graph = package.checker_record();
    item.kind == Capability::ValueValidity
        && clause_owner(package, &item.claim)
            .and_then(|name| graph.checked().functions().callable(name))
            .is_some_and(|owner| {
                graph
                    .inductions()
                    .iter()
                    .any(|i| i.property() == owner.identity())
            })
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
