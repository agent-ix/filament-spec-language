// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-898: route a checked finite-hyperproperty over its request population.

use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::evidence::EvidenceMode;
use fsl_replay::settle::finite_hyper::{settle_finite_hyper, FiniteHyperRefusal};
use fsl_replay::FiniteHyperReplayRequest;
use ix_trace_rs::implements;

use super::{AnalyzeItem, EngineReport, FiniteHyperReport, Refusal, RunInput, SubjectBinding};
use crate::analyze::{AnalyzeLimits, ClaimItem, FiniteHyperItem};

#[ix_trace_rs::string_edge]
#[implements("FR-898-AC-3", "FR-898-AC-4", "FR-898-AC-6")]
#[implements("FR-898-AC-8")]
#[implements("FSpec-FR-191-AC-7")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
pub(super) fn item<'a>(
    analysis: &'a RunInput<'a>,
    binding: &SubjectBinding<'a>,
    item: &'a ClaimItem,
    form: &'a FiniteHyperItem,
    limits: &AnalyzeLimits,
    evidence_mode: EvidenceMode,
) -> AnalyzeItem<'a> {
    let package = analysis.package;
    let request = item.clone();
    let request_index = item.request_index;
    let binding = binding.clone();
    let population_path = form.population_path.clone();
    let limits = *limits;
    AnalyzeItem::new(
        request_index,
        item.kind,
        crate::claim_family::claim_family(
            package,
            fsl_route::request::ItemKind::Formula,
            &item.claim,
        ),
        fsl_route::Mode::Bounded,
        crate::model_check::manifest::BACKEND_ID,
        move |cancel| {
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let Some(reference) = request.options.traces.as_ref() else {
                return invalid_population(
                    None,
                    None,
                    None,
                    "finite trace population is not selected",
                );
            };
            let input = FiniteHyperReplayRequest {
                source: package,
                claim: request.claim.clone(),
                binding: binding.clone(),
                traces: reference.clone(),
                accounting: limits.value,
                cancel,
            };
            match settle_finite_hyper(request_index, &input, evidence_mode, &mut exec) {
                Ok(result) => {
                    let (terminal, counterexample, checked) = result.into_parts();
                    EngineReport::FiniteHyper(Box::new(FiniteHyperReport {
                        terminal,
                        counterexample,
                        checked,
                    }))
                }
                Err(FiniteHyperRefusal::Population { pointer, message }) => invalid_population(
                    Some(reference),
                    population_path.as_deref(),
                    pointer,
                    message,
                ),
                Err(FiniteHyperRefusal::Canonical(refusal)) => {
                    EngineReport::Refused(canonical_read_refusal(*refusal))
                }
                Err(FiniteHyperRefusal::Expansion(failure)) => match failure {
                    fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                        EngineReport::Refused(Refusal::Incomplete(crate::analyze::stop_cause(
                            &record,
                        )))
                    }
                    failure => EngineReport::Refused(super::items::native_construction(failure)),
                },
                Err(FiniteHyperRefusal::RequiresBound { bound, found }) => {
                    EngineReport::Refused(Refusal::RequiresFiniteHyperBound { bound, found })
                }
                Err(FiniteHyperRefusal::Fault) => EngineReport::Refused(Refusal::Failed(
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                )),
            }
        },
    )
    .at_claim(package, fsl_route::request::ItemKind::Formula, &item.claim)
}

#[implements("FR-898-AC-8")]
fn canonical_read_refusal(refusal: fsl_replay::spine::RunRefusal) -> Refusal {
    use filament_semantic_value::catalog::Category;
    use fsl_replay::{DeclineCode, IncompleteCause, ProofRefusalCause};

    if let Some(source) = refusal.cancel_cause() {
        return Refusal::Incomplete(crate::analyze::interrupted_cause(source));
    }
    let refusal = match refusal {
        fsl_replay::spine::RunRefusal::Stopped(stop) => {
            return Refusal::Incomplete(IncompleteCause::Stopped { stop });
        }
        fsl_replay::spine::RunRefusal::KernelStop(stop) => {
            if let Some(requested) =
                fsl_replay_base::shared_wire::diagnostic::stop_allocation_bytes(&stop)
            {
                return Refusal::Allocation {
                    requested,
                    location: None,
                };
            }
            return Refusal::ReplayMaterialization(Box::new(
                fsl_replay::ReplayRefusal::ValueMaterialization(stop),
            ));
        }
        other => other,
    };

    let category = refusal.category();
    let code = refusal.code();
    let catalog = CatalogCode::new(
        code.as_str(),
        match category {
            Category::Unsupported => "unsupported-feature",
            Category::Incomplete => "resource-exhausted",
            Category::InternalFailure => "established-invariant-broken",
            _ => "invalid-input",
        },
    );

    match category {
        Category::Incomplete => Refusal::Incomplete(IncompleteCause::ResourceExhausted),
        Category::InternalFailure => match refusal {
            fsl_replay::spine::RunRefusal::Fault(fault) => Refusal::Failed(fault.catalog_code()),
            _ => Refusal::Failed(catalog),
        },
        Category::Unsupported => Refusal::Unsupported(catalog),
        _ => Refusal::Declined(
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(code),
            catalog,
        ),
    }
}

#[cfg(test)]
mod refusal_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-898-AC-8")]
    fn canonical_value_cancel_refusal_stays_incomplete() {
        let report = canonical_read_refusal(fsl_replay::spine::RunRefusal::Cancelled(
            filament_exact::CancelCause::Requested,
        ));
        assert!(matches!(
            report,
            Refusal::Incomplete(fsl_replay::IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
    }
}

fn invalid_population_code() -> CatalogCode {
    CatalogCode::new("invalid_runtime_input", "invalid-value")
}

/// The FR-898 invalid population refusal, naming `trace` when one is at fault.
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
fn invalid_population(
    reference: Option<&fsl_semantics::model::observation::DocumentRef>,
    path: Option<&str>,
    pointer: Option<String>,
    message: impl Into<String>,
) -> EngineReport {
    let cause = fsl_replay::ProofRefusalCause::InvalidInput;
    let decline = fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput);
    let locus = pointer.map(|pointer| fsl_replay::OutcomeLocus::Document {
        document: reference.and_then(|reference| {
            fsl_foundation::source::provenance::RawSourceRef::new(
                reference.authority.clone(),
                reference.identity.clone(),
            )
            .ok()
        }),
        path: path.map(str::to_owned),
        member: pointer_member(&pointer),
        pointer,
        object: None,
    });
    let diagnostic = fsl_replay::OutcomeDiagnostic::new(
        Some(invalid_population_code().cause()),
        invalid_population_code().code(),
        locus,
        message,
    );
    EngineReport::Refused(Refusal::DeclinedWithOutcomeDiagnostic(
        cause,
        decline,
        invalid_population_code(),
        Box::new(diagnostic),
    ))
}

fn pointer_member(pointer: &str) -> Option<String> {
    let member = pointer.rsplit('/').next()?;
    (!member.is_empty()).then(|| member.replace("~1", "/").replace("~0", "~"))
}
