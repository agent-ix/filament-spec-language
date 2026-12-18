// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signature preparation stops precede generation-input errors and dispatch.

use super::*;
use filament_exact::{Cancel, CancelCause};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use std::sync::{
    atomic::{AtomicU64, Ordering},
    Arc, OnceLock,
};

#[derive(Default)]
struct Count(std::cell::Cell<u64>);

impl Negotiate for Count {
    fn negotiate(
        &self,
        _: &ClaimItem,
        _: &CandidateOutcome,
    ) -> (RouteDisposition, Option<DispositionDiagnostic>) {
        self.0.set(self.0.get() + 1);
        (RouteDisposition::Unsupported, None)
    }
}

fn invoke(root: &Path, allowance: u64, cancel: &Cancel, count: &Count) -> (u8, Value) {
    let path = root.join("preflight.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2", "request":{
            "models":models(), "package":{"directory":"handoff"},
            "verification_plan":{"plan":"Release","document":{"file":"plan.json"},"seed":7},
            "requirements":{"backend":fsl_route::tie::EN1}
        }}))
        .unwrap(),
    )
    .unwrap();
    let limits = BTreeMap::from([(Setting::I2WorkUnits, allowance)]);
    let request = RunRequest {
        cancel: Some(cancel),
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..RunRequest::new(&path, count)
    };
    match command::run(&request) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn fixture() -> tempfile::TempDir {
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    let directory = fixture_with_program(&format!(
        r#"{declarations}
function Connected using v(x: Integer, t: Text[0,4; nfc]): Boolean pure {{
 x >= 0 and size(t) >= 0
}}
verify Release using v {{
 check first_step claim Safe method model_check domain M::Counter bound 6;
 check pending_step claim Connected method model_based_test domain M::Counter bound 20;
}}
"#
    ));
    emitted_plan(directory.path());
    std::fs::remove_file(directory.path().join("program.native")).unwrap();
    directory
}

fn minimum_signature_budget(root: &Path, count: &Count) -> u64 {
    let cancel = Cancel::new();
    let (mut low, mut high) = (0, 1_u64 << 40);
    let missing = invoke(root, high, &cancel, count);
    assert_eq!(missing.0, 20);
    assert_eq!(missing.1["cause"], "missing-member");
    assert!(missing.1.to_string().contains("max_value_bits"));
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        let probe = invoke(root, middle, &cancel, count);
        match probe.0 {
            20 => {
                assert_eq!(probe.1["cause"], "missing-member");
                assert!(probe.1.to_string().contains("max_value_bits"));
                high = middle;
            }
            22 => {
                assert_eq!(probe.1["code"], "stage_limit_exceeded");
                low = middle;
            }
            other => panic!("allowance{middle} gave exit{other}: {probe:?}"),
        }
    }
    high
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn whole_plan_signature_denial_after_world_acquisition_precedes_missing_bits_and_dispatch() {
    let directory = fixture();
    let root = directory.path();
    let count = Count::default();
    let high = minimum_signature_budget(root, &count);
    let cancel = Cancel::new();
    let stopped = invoke(root, high - 1, &cancel, &count);
    assert_eq!(stopped.0, 22);
    assert_eq!(stopped.1["code"], "stage_limit_exceeded");
    let message = stopped.1["message"].as_str().unwrap();
    eprintln!("signature-denial: {message}");
    for fact in [
        "i2.work_units",
        "paid",
        "denied",
        "locus",
        "callable-signature-input",
    ] {
        assert!(
            message.contains(fact),
            "original signature stop retains {fact}: {message}"
        );
    }
    assert!(message.contains(&(high - 1).to_string()));
    assert!(stopped.1.get("verification_plan").is_none());
    assert_eq!(count.0.get(), 0);
}

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn whole_plan_signature_cancellation_precedes_missing_bits_and_dispatch() {
    let directory = fixture();
    let root = directory.path();
    let count = Count::default();
    let allowance = minimum_signature_budget(root, &count) - 1;
    let polls = Arc::new(AtomicU64::new(0));
    let observed = polls.clone();
    let observer = Cancel::observing(move || {
        observed.fetch_add(1, Ordering::SeqCst);
    });
    let denied = invoke(root, allowance, &observer, &count);
    assert_eq!(denied.0, 22);
    assert_eq!(denied.1["code"], "stage_limit_exceeded");
    let denied_message = denied.1["message"].as_str().unwrap();
    assert!(denied_message.contains("callable-signature-input"));
    let paid = denied_message
        .split_once("paid: ")
        .unwrap()
        .1
        .split_once(", locus:")
        .unwrap()
        .0;
    let final_poll = polls.load(Ordering::SeqCst);
    assert!(final_poll > 1);
    polls.store(0, Ordering::SeqCst);
    let slot = Arc::new(OnceLock::<Cancel>::new());
    let retained = Arc::downgrade(&slot);
    let observed = polls.clone();
    let cancel = Cancel::observing(move || {
        if observed.fetch_add(1, Ordering::SeqCst) + 1 == final_poll {
            if let Some(handle) = retained.upgrade().and_then(|slot| slot.get().cloned()) {
                handle.cancel(CancelCause::Deadline);
            }
        }
    });
    slot.set(cancel.clone()).unwrap();
    let stopped = invoke(root, allowance, &cancel, &count);
    assert_eq!(stopped.0, 22, "{stopped:?}");
    assert_eq!(stopped.1["code"], "cancelled");
    assert_eq!(stopped.1["cause"], "deadline");
    let message = stopped.1["message"].as_str().unwrap();
    eprintln!("signature-cancellation: {message}");
    assert!(message.contains("callable-signature-input"), "{message}");
    assert!(message.contains("paid"), "{message}");
    assert!(
        message.contains(&format!("paid: {paid}")),
        "the same signature work charge retains its complete paid prefix: {message}"
    );
    assert!(stopped.1.get("verification_plan").is_none());
    assert_eq!(count.0.get(), 0);
}
