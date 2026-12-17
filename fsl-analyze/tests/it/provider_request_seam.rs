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
}

/// The FR-331 members FR-950 requires the request to carry.
#[derive(Debug)]
struct CompleteRequest {
    package: Vec<u8>,
    request_indexes: Vec<u64>,
    manifest_backend: String,
    deadline_ms: u64,
    entry_values: Vec<fsl_analyze::provider::EntryValue>,
}

/// The FR-331 members of `request`: the admitted package bytes, the routed
/// items' request indexes, the negotiated manifest entry and the deadline.
fn complete(request: &fsl_analyze::provider::ProviderRequest<'_>) -> Option<CompleteRequest> {
    let checked_package = request
        .checked_package()
        .expect("the source route retains the checked package");
    let target = request
        .targets()
        .first()
        .expect("the provider request retains its selected target");
    let claim = target.claim();
    // `Even` is a function claim with no requirement row, so FR-307 has no
    // item to export. That per-item refusal does not make the FR-331 request
    // incomplete.
    let bound_item = request
        .bound_item(0)
        .expect("the source route retains the FR-307 result for request position 0");
    assert!(
        matches!(
            bound_item,
            Err(fsl_analyze::provider::ProviderBoundItemRefusal::Export(
                fsl_package::ExportRefusal::UnknownItem { item }
            )) if item == claim
        ),
        "the function claim keeps its typed FR-307 UnknownItem refusal"
    );
    let claim_locus = request
        .claim_locus(0)
        .expect("the source route retains the claim locus for request position 0");
    assert_eq!(
        claim_locus, claim,
        "the claim locus names the selected target"
    );
    assert_eq!(
        checked_package.name(),
        request.package().name(),
        "the checked package is the source of the request package bytes"
    );
    let entry_values = request
        .entry_values(0)
        .expect("the checked source route projects entry values for position 0");
    let package = request.package();
    Some(CompleteRequest {
        package: package.bytes().to_vec(),
        request_indexes: request
            .items()
            .iter()
            .map(|item| u64::try_from(item.index().get()).expect("an index fits"))
            .collect(),
        manifest_backend: request.backend().as_str().to_owned(),
        deadline_ms: request.deadline_ms(),
        entry_values: entry_values.values().to_vec(),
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
            crate::provider_test_support::answers(
                request,
                vec![fsl_analyze::provider::ProviderVerdict::Proved; request.items().len()],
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
    let [entry] = complete.entry_values.as_slice() else {
        panic!("the value claim has one typed declared parameter")
    };
    let fsl_analyze::provider::EntryValueSlot::Parameter { name, .. } = entry.slot() else {
        panic!(
            "the value entry is a declared parameter: {:?}",
            entry.slot()
        );
    };
    assert_eq!(
        name,
        "n",
        "the entry preserves its source declaration name; slot: {:?}",
        entry.slot()
    );
    assert!(matches!(
        entry.domain(),
        fsl_analyze::provider::EntryValueDomain::Integer { .. }
    ));
    assert!(entry.read());
}

#[derive(Debug)]
struct AccountedProvider;

impl fsl_analyze::provider::ExternalProvider for AccountedProvider {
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
            request
                .items()
                .iter()
                .map(|item| {
                    let core =
                        fsl_replay::outcome::accounting::ItemAccounting::read_provider(json!({
                            "request_index": item.index().get(), "settled_by":"result",
                            "limits":{"max_cases":7},
                            "tool":{"name":"accounting-provider","version":"2",
                                "target":"native-test-target","solver":"test-solver",
                                "bounds":{"max_solver_steps":7},"options":{"mode":"exact"}}
                        }))
                        .expect("typed provider-owned metadata");
                    fsl_analyze::provider::ProviderAnswer::new(
                        item.index(),
                        item.kind(),
                        fsl_analyze::provider::ProviderVerdict::Proved,
                    )
                    .expect("the actual local request index")
                    .with_accounting(core)
                })
                .collect()
        })
    }
}

#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-950-AC-1")]
#[test]
fn provider_accounting_reaches_the_nonzero_native_item_without_losing_tool_fields() {
    let body = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n".to_owned()
        + &crate::analyze_cli_support::bounded();
    let ws = Workspace::new("provider-native-accounting");
    let request = counter_request(
        &ws,
        &body,
        json!([
            {"claim":"Bounded"},
            {"claim":"Even","kind":"value-validity","backend":PROVIDER}
        ]),
    );
    let run = crate::analyze_cli_support::analyze_with_providers(
        &request,
        vec![provider_engine(Box::new(AccountedProvider))],
    );
    let item = run.item(1);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["accounting"], json!({
        "request_index":1,"settled_by":"result","limits":{"max_cases":7},
        "tool":{"name":"accounting-provider","version":"2",
            "target":"native-test-target","solver":"test-solver",
            "bounds":{"max_solver_steps":7},"options":{"mode":"exact"}}
    }), "one canonical provider core reaches the native writer unchanged except the owner rebinding");
    let native =
        fsl_replay::outcome::accounting::ItemAccounting::read_native(item["accounting"].clone())
            .expect("strict native admission preserves all provider-owned members");
    assert_eq!(native.request_index(), 1);
}
