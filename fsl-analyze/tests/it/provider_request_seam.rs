// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-950 (TC-2660): analyze builds the complete FSpec FR-331 provider
//! request after routing and negotiation, and the provider only receives it.

use fsl_semantics::check::capability_wire;
use std::sync::{Arc, Mutex};

use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{counter_request, label, Workspace};

const PROVIDER: &str = "fsl.test-recording-provider";

/// What the recording provider saw of the request it was given.
#[derive(Debug, Default)]
struct Seen {
    calls: usize,
    complete: Vec<Option<CompleteRequest>>,
    proof_jobs: Vec<(
        u64,
        filament_checked::model::capability::Capability,
        Vec<u8>,
        bool,
    )>,
}
/// The FR-331 members FR-950 requires the request to carry.
#[derive(Debug)]
struct CompleteRequest {
    package: Vec<u8>,
    request_indexes: Vec<u64>,
    manifest_backend: String,
    deadline_ms: u64,
}

/// The FR-331 members of `request`: the admitted package bytes, the routed
/// items' request indexes, the negotiated manifest entry and the deadline.
fn complete(request: &fsl_analyze::provider::ProviderRequest<'_>) -> Option<CompleteRequest> {
    Some(CompleteRequest {
        package: request.package().bytes().to_vec(),
        request_indexes: request
            .items()
            .iter()
            .map(|item| u64::try_from(item.index().get()).expect("an index fits"))
            .collect(),
        manifest_backend: request.backend().as_str().to_owned(),
        deadline_ms: request.deadline_ms(),
    })
}

#[derive(Debug)]
struct Recording(Arc<Mutex<Seen>>);

impl fsl_analyze::provider::ExternalProvider for Recording {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            let mut seen = self.0.lock().expect("the record lock");
            seen.calls += 1;
            seen.complete.push(complete(request));
            for item in request.items() {
                let job = fsl_analyze::provider::ProofJob::try_new(request, item.index())
                    .expect("the proof job binds the original target");
                assert_eq!(job.item().occurrence(), job.target().claim());
                assert_eq!(job.item().kind(), job.role());
                assert!(job.max_cases().get() > 0);
                assert_eq!(
                    job.value_limits()
                        .expect("the selected value target has its original limits"),
                    &fsl_replay_base::limits::default_value_limits()
                );
                let missing = fsl_analyze::provider::ProofJob::try_new(
                    request,
                    fsl_foundation::RequestIndex::new(item.index().get().saturating_add(10_000)),
                );
                assert!(matches!(
                    missing,
                    Err(fsl_analyze::provider::ProofJobRefusal::MissingItem)
                ));
                seen.proof_jobs.push((
                    u64::try_from(job.index().get()).expect("request index fits wire count"),
                    job.role(),
                    job.package_bytes().to_vec(),
                    job.dependencies().is_empty(),
                ));
            }
            crate::provider_test_support::answers(
                request,
                request
                    .items()
                    .iter()
                    .map(|_| fsl_analyze::provider::ProviderVerdict::Proved),
            )
        })
    }
}

fn recording_provider(seen: Arc<Mutex<Seen>>) -> fsl_analyze::analyze::Engine {
    provider_engine(Box::new(Recording(seen)))
}

fn provider_engine(
    provider: Box<dyn fsl_analyze::provider::ExternalProvider>,
) -> fsl_analyze::analyze::Engine {
    use filament_checked::model::capability::Capability;
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(PROVIDER)),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(Capability::ValueValidity)),
            Some(fsl_route::Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises the external value arm");
    fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        provider,
    )
    .expect("the descriptor is unbounded")
}

/// FR-950-AC-1: the provider is called once with a complete request whose
/// package, items, manifest entry and deadline come from analyze.
#[trace("TC-2660", "FR-950-AC-1")]
#[test]
fn the_provider_receives_the_complete_request_analyze_built() {
    let seen = Arc::new(Mutex::new(Seen::default()));
    let body = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n".to_owned()
        + &crate::analyze_cli_support::bounded();
    let ws = Workspace::new("provider-request-seam");
    let request = counter_request(
        &ws,
        &body,
        json!([{"claim": "Even", "kind": "value-validity", "backend": PROVIDER},
            {"claim": "Bounded"}]),
    );
    let run = crate::analyze_cli_support::analyze_with_providers(
        &request,
        vec![recording_provider(Arc::clone(&seen))],
    );
    assert_eq!(label(&run.item(0)), "proved", "{}", run.item(0));
    let seen = seen.lock().expect("the record lock");
    assert_eq!(seen.calls, 1, "one request for the one provider backend");
    let complete = seen.complete[0]
        .as_ref()
        .expect("the request carries the FR-331 package, items, manifest and limits");
    assert!(!complete.package.is_empty(), "the admitted package bytes");
    assert_eq!(complete.request_indexes, vec![0], "only the routed item");
    assert_eq!(complete.manifest_backend, PROVIDER);
    assert_eq!(complete.deadline_ms, 600_000, "FR-287's default deadline");
    assert_eq!(seen.proof_jobs.len(), 1);
    assert_eq!(seen.proof_jobs[0].0, 0);
    assert!(!seen.proof_jobs[0].2.is_empty());
    assert!(
        seen.proof_jobs[0].3,
        "the fixture has no package dependencies"
    );
}
