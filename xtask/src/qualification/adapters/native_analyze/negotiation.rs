// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed projection into CG's authoritative native backend negotiation.

use std::collections::{BTreeMap, BTreeSet};

use filament_contract_codegen as cg;
use filament_semantic_value::catalog::CatalogCode;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, Diagnostic, Engines, ItemForm, Payload};
use fsl_foundation::BackendId;
use fsl_route::routing::Disposition;
use fsl_route::{Candidate, CandidateOutcome};
use fsl_semantics::check::Capability;
use ix_trace_rs::implements;

pub(super) struct NativeNegotiation {
    manifest: Vec<cg::BackendDescriptor>,
}

impl NativeNegotiation {
    #[implements("FR-350-AC-27")]
    pub(super) fn new(engines: &Engines) -> Self {
        Self {
            manifest: engines.registrations().map(manifest_entry).collect(),
        }
    }
}

impl Negotiate for NativeNegotiation {
    #[implements("FR-350-AC-27")]
    fn negotiate(
        &self,
        item: &ClaimItem,
        candidates: &CandidateOutcome,
    ) -> (Disposition, Option<Diagnostic>) {
        settle(&self.manifest, item, candidates)
    }
}

/// CG's manifest entry for one linked engine's registration.
#[implements("FR-350-AC-27")]
fn manifest_entry(descriptor: &fsl_route::BackendDescriptor) -> cg::BackendDescriptor {
    let mut advertised: Vec<_> = descriptor
        .advertises()
        .filter_map(|(kind, mode)| {
            cg::CapabilityKind::from_label(kind.to_wire()).map(|kind| (kind, cg_mode(mode)))
        })
        .collect();
    advertised.sort();
    let profile = profile_of(descriptor);
    cg::BackendDescriptor {
        identity: descriptor.id().as_str().to_owned(),
        advertised,
        origin: match descriptor.origin() {
            fsl_route::ProviderOrigin::Linked => cg::ProviderOrigin::Linked,
            fsl_route::ProviderOrigin::Process => cg::ProviderOrigin::Process,
        },
        domains: descriptor.domains().cloned(),
        bounds: descriptor
            .max_cases()
            .map(|cases| BTreeMap::from([("max_cases".to_owned(), cases.get())])),
        profile,
    }
}

/// What the registration declares beyond its modes and domains, as CG reads it.
#[implements("FR-350-AC-27")]
fn profile_of(descriptor: &fsl_route::BackendDescriptor) -> cg::BackendProfile {
    cg::BackendProfile {
        dynamics: descriptor
            .dynamics()
            .map(|kinds| {
                kinds
                    .iter()
                    .map(|kind| match kind {
                        fsl_route::DynamicsKind::Discrete => cg::Dynamics::Discrete,
                        fsl_route::DynamicsKind::Hybrid => cg::Dynamics::Hybrid,
                    })
                    .collect()
            })
            .unwrap_or_default(),
        fairness_kinds: descriptor
            .fairness_kinds()
            .iter()
            .copied()
            .map(cg_fairness)
            .collect(),
        state_graph_forms: descriptor
            .state_graph_forms()
            .iter()
            .map(|form| match form {
                fsl_route::StateGraphFormKind::Possible => cg::StateGraphForm::Possible,
                fsl_route::StateGraphFormKind::AlwaysPossible => cg::StateGraphForm::AlwaysPossible,
                fsl_route::StateGraphFormKind::UniquePath => cg::StateGraphForm::UniquePath,
            })
            .collect(),
        reductions: descriptor
            .reductions()
            .iter()
            .copied()
            .map(cg_reduction)
            .collect(),
        obligation_forms: BTreeSet::new(),
        evidence_kinds: descriptor
            .evidence_kinds()
            .iter()
            .copied()
            .map(cg_evidence)
            .collect(),
    }
}

#[implements("FR-350-AC-27")]
fn cg_mode(mode: fsl_route::Mode) -> cg::Mode {
    match mode {
        fsl_route::Mode::Bounded => cg::Mode::Bounded,
        fsl_route::Mode::Unbounded => cg::Mode::Unbounded,
    }
}

#[implements("FR-350-AC-27")]
fn route_mode(mode: cg::Mode) -> fsl_route::Mode {
    match mode {
        cg::Mode::Bounded => fsl_route::Mode::Bounded,
        cg::Mode::Unbounded => fsl_route::Mode::Unbounded,
    }
}

#[implements("FR-350-AC-27")]
fn cg_fairness(kind: filament_semantic_value::fairness::FairnessKind) -> cg::FairnessKind {
    match kind {
        filament_semantic_value::fairness::FairnessKind::Weak => cg::FairnessKind::Weak,
        filament_semantic_value::fairness::FairnessKind::Strong => cg::FairnessKind::Strong,
    }
}

#[implements("FR-350-AC-27")]
fn cg_reduction(kind: fsl_foundation::ReductionKind) -> cg::Reduction {
    match kind {
        fsl_foundation::ReductionKind::Symmetry => cg::Reduction::Symmetry,
        fsl_foundation::ReductionKind::PartialOrder => cg::Reduction::PartialOrder,
        fsl_foundation::ReductionKind::StateConstraint => cg::Reduction::Constraint,
    }
}

#[implements("FR-350-AC-27")]
fn cg_evidence(kind: fsl_route::EvidenceKind) -> cg::EvidenceKind {
    match kind {
        fsl_route::EvidenceKind::Statistical => cg::EvidenceKind::Statistical,
        fsl_route::EvidenceKind::Exact => cg::EvidenceKind::Exact,
    }
}

/// The request item CG settles for `item` over the candidates FSL computed.
#[implements("FR-350-AC-27")]
fn request_item(item: &ClaimItem, candidates: &CandidateOutcome) -> cg::RequestItem {
    let (extent, finite_bound_available) = match item.extent {
        fsl_route::request::ExtentClassification::Bounded => (cg::Mode::Bounded, false),
        fsl_route::request::ExtentClassification::Unbounded {
            finite_bound_available,
        } => (cg::Mode::Unbounded, finite_bound_available),
    };
    let mut requirements = cg::ItemRequirements::default();
    let mut bounds = Vec::new();
    match &item.form {
        Some(ItemForm::Temporal(temporal)) => {
            bounds.clone_from(&temporal.proof_bounds);
            requirements.fairness = temporal
                .fairness
                .iter()
                .map(|constraint| cg_fairness(constraint.kind()))
                .collect();
            requirements.reductions = temporal
                .reductions
                .selected()
                .into_iter()
                .map(cg_reduction)
                .collect();
        }
        Some(ItemForm::Hybrid(hybrid)) => {
            bounds.clone_from(&hybrid.proof_bounds);
            requirements.hybrid_dynamics = true;
        }
        Some(ItemForm::Composition(_)) => {
            // Derived premise slots remain FSL's provider request data; the
            // common capability, extent and candidate projection applies.
        }
        Some(ItemForm::FiniteHyper(_)) => {
            // The checked clause's bound limits its trace population, which
            // FSL evaluates with ItemOptions::traces. It is not a substituted
            // proof-domain bound or an additional CG manifest requirement.
            // Kind, extent and candidates still use the common projection.
        }
        Some(ItemForm::Probabilistic(probabilistic)) => {
            requirements.evidence = Some(cg::RequestedEvidence::Known(cg_evidence(
                probabilistic.evidence,
            )));
        }
        None => {}
    }
    let (named_backend, candidates) = match candidates {
        CandidateOutcome::Candidates(set) => (
            set.requested_backend().map(|id| id.as_str().to_owned()),
            cg::Candidates::Set(
                set.candidates()
                    .iter()
                    .map(|candidate| cg::Candidate {
                        identity: candidate.id().as_str().to_owned(),
                    })
                    .collect(),
            ),
        ),
        CandidateOutcome::UnknownBackend(id) => (
            Some(id.as_str().to_owned()),
            cg::Candidates::UnknownBackend(id.as_str().to_owned()),
        ),
    };
    cg::RequestItem {
        kind: cg::CapabilityKind::from_label(item.kind.to_wire()).map_or_else(
            || cg::RequestedKind::Unknown(item.kind.to_wire().to_owned()),
            cg::RequestedKind::Known,
        ),
        extent: Some(cg::ExtentClassification {
            extent,
            finite_bound_available,
            domains: Vec::new(),
            bounds,
        }),
        named_backend,
        candidates,
        kani_form: None,
        requirements,
    }
}

/// The settlement of `item` over `candidates` through CG's item entry.
#[implements("FR-350-AC-27")]
fn settle(
    manifest: &[cg::BackendDescriptor],
    item: &ClaimItem,
    candidates: &CandidateOutcome,
) -> (Disposition, Option<Diagnostic>) {
    let request = request_item(item, candidates);
    match cg::negotiate_item(manifest, &request) {
        Ok(disposition) => read_back(manifest, item, &request, disposition),
        Err(_) => (Disposition::InvalidRequest, Some(inconsistent(&request))),
    }
}

#[implements("FR-350-AC-27")]
fn inconsistent(request: &cg::RequestItem) -> Diagnostic {
    Diagnostic {
        code: CatalogCode::new("invalid_capability", "inconsistent-candidates"),
        payload: request
            .named_backend
            .as_deref()
            .map_or(Payload::None, |id| Payload::Backend(BackendId::new(id))),
    }
}

/// CG's disposition as the disposition and diagnostic FSL takes.
#[implements("FSpec-FR-290-AC-14")]
#[implements("FR-350-AC-27")]
fn read_back(
    manifest: &[cg::BackendDescriptor],
    item: &ClaimItem,
    request: &cg::RequestItem,
    disposition: cg::Disposition,
) -> (Disposition, Option<Diagnostic>) {
    match disposition {
        cg::Disposition::Supported { backend } => (
            Disposition::Supported(Candidate::new(BackendId::new(backend))),
            None,
        ),
        // FSpec FR-290-AC-14: a `requires-bound` disposition is written with
        // `requires_bound`/`requires-bound`; `unbounded-extent` is only the
        // extent with no finite bound (FSpec FR-290 advertised-mode table).
        cg::Disposition::RequiresBound { .. } => (
            Disposition::RequiresBound,
            Some(Diagnostic::new(CatalogCode::new(
                "requires_bound",
                "requires-bound",
            ))),
        ),
        cg::Disposition::Unsupported { cause } => (
            Disposition::Unsupported,
            Some(cause_diagnostic(manifest, item, request, cause)),
        ),
        cg::Disposition::InvalidRequest { cause } => (
            Disposition::InvalidRequest,
            Some(cause_diagnostic(manifest, item, request, cause)),
        ),
    }
}

/// The `unbounded-extent` diagnostic: the kind, the candidate and the modes
/// its manifest advertises for the kind.
#[implements("FR-350-AC-27")]
fn unbounded(manifest: &[cg::BackendDescriptor], kind: Capability, backend: String) -> Diagnostic {
    let modes = cg::CapabilityKind::from_label(kind.to_wire())
        .and_then(|kind| {
            manifest
                .iter()
                .find(|entry| entry.identity == backend)
                .map(|entry| {
                    entry
                        .advertised
                        .iter()
                        .filter(|(advertised, _)| *advertised == kind)
                        .map(|(_, mode)| route_mode(*mode))
                        .collect()
                })
        })
        .unwrap_or_default();
    Diagnostic {
        code: CatalogCode::new("unsupported_projection", "unbounded-extent"),
        payload: Payload::Unbounded {
            kind,
            candidate: BackendId::new(backend),
            modes,
        },
    }
}

/// The FR-272 code and payload CG's `cause` is reported under.
#[implements("FR-350-AC-27")]
fn cause_diagnostic(
    manifest: &[cg::BackendDescriptor],
    item: &ClaimItem,
    request: &cg::RequestItem,
    cause: cg::Cause,
) -> Diagnostic {
    let unsupported = |cause| Diagnostic {
        code: CatalogCode::new("unsupported_projection", cause),
        payload: Payload::Kind(item.kind),
    };
    let invalid = |cause| Diagnostic::new(CatalogCode::new("invalid_capability", cause));
    match cause {
        cg::Cause::UnknownBackend { backend } => Diagnostic {
            code: CatalogCode::new("invalid_capability", "unknown-backend"),
            payload: Payload::Backend(BackendId::new(backend)),
        },
        cg::Cause::AmbiguousBackend { .. } => invalid("ambiguous-backend"),
        cg::Cause::InconsistentCandidates { .. } | cg::Cause::KaniFormInvalid { .. } => {
            inconsistent(request)
        }
        cg::Cause::AbsentKind => invalid("absent-kind"),
        cg::Cause::UnknownKind { .. } => invalid("unknown-kind"),
        cg::Cause::AbsentExtent => invalid("absent-extent"),
        cg::Cause::AbsentEvidenceKind => invalid("absent-evidence-kind"),
        cg::Cause::UnknownEvidenceKind { .. } => invalid("unknown-evidence-kind"),
        cg::Cause::UnboundedExtent { backend, .. } => unbounded(manifest, item.kind, backend),
        cg::Cause::UnsupportedRequestedCapability { .. }
        | cg::Cause::UnsupportedRequirement { .. }
        | cg::Cause::UnsupportedDomain { .. }
        | cg::Cause::UnsupportedKaniForm { .. }
        | cg::Cause::KaniFormRefused { .. }
        | cg::Cause::KaniStateFrameRefused { .. } => {
            unsupported("unsupported-requested-capability")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{NodeKey, Origin, PathSegment, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::RequestIndex;
    use fsl_route::request::ExtentClassification;
    use fsl_route::{BackendDescriptor, Mode, ProviderOrigin, Registry};
    use ix_trace_rs::trace;

    fn bounded_singleton(finite_bound_available: bool) -> (Disposition, Diagnostic) {
        let kind = Capability::TemporalSatisfaction;
        let mut registry = Registry::new();
        registry
            .register(
                BackendDescriptor::new(
                    Candidate::new(BackendId::new("bounded-only")),
                    ProviderOrigin::Linked,
                    [(kind, Mode::Bounded)],
                    Some(BTreeSet::from([fsl_foundation::bound::DomainKind::Integer])),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        let negotiation = NativeNegotiation {
            manifest: registry.descriptors().map(manifest_entry).collect(),
        };
        let node = NodeKey::new(
            "qualification",
            vec![PathSegment::Text("claim".to_owned())],
            0,
        )
        .unwrap();
        let item = ClaimItem {
            request_index: RequestIndex::new(0),
            claim: OccurrenceKey::new(node, Origin::new(Role::new("claim"), 0)),
            kind,
            extent: ExtentClassification::Unbounded {
                finite_bound_available,
            },
            backend: None,
            candidates: Vec::new(),
            options: fsl_analyze::analyze::ItemOptions::default(),
            form: None,
        };
        let candidates = registry.candidates(kind, None);
        let (disposition, diagnostic) = negotiation.negotiate(&item, &candidates);
        (
            disposition,
            diagnostic.expect("the extent refusal retains its actual diagnostic"),
        )
    }

    #[test]
    #[trace("FR-350-AC-27", "FSpec-FR-290-AC-14")]
    fn bounded_singleton_with_available_finite_bound_requires_bound() {
        let (disposition, diagnostic) = bounded_singleton(true);
        assert_eq!(disposition, Disposition::RequiresBound);
        assert_eq!(
            diagnostic.code,
            CatalogCode::new("requires_bound", "requires-bound")
        );
        assert_eq!(diagnostic.payload, Payload::None);
    }

    #[test]
    #[trace("FR-350-AC-27")]
    fn bounded_singleton_without_finite_bound_is_unsupported() {
        let (disposition, diagnostic) = bounded_singleton(false);
        assert_eq!(disposition, Disposition::Unsupported);
        assert_eq!(
            diagnostic.code,
            CatalogCode::new("unsupported_projection", "unbounded-extent")
        );
        assert_eq!(
            diagnostic.payload,
            Payload::Unbounded {
                kind: Capability::TemporalSatisfaction,
                candidate: BackendId::new("bounded-only"),
                modes: vec![Mode::Bounded],
            }
        );
    }
}
