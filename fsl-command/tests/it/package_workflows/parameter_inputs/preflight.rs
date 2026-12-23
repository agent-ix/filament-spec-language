// SPDX-License-Identifier: AGPL-3.0-or-later
//! Signature preparation stops precede generation-input errors and dispatch.

use super::*;
use filament_exact::Cancel;
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_route::{routing::RouteDisposition, CandidateOutcome};

#[derive(Default)]
struct Count(std::cell::Cell<u64>);

impl Negotiate for Count {
    fn negotiate(
        &mut self,
        _: &ClaimItem,
        _: &CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), filament_exact::Stop> {
        self.0.set(self.0.get() + 1);
        Ok((RouteDisposition::Unsupported, None))
    }
}

fn invoke(root: &Path, cancel: &Cancel, count: &mut Count) -> (u8, Value) {
    let path = root.join("preflight.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format":"native-run/1", "request":{
            "models":models(), "package":{"directory":"handoff"},
            "verification_plan":{"plan":"Release","document":{"file":"plan.json"},"seed":7},
            "requirements":{"backend":fsl_route::tie::EN1}
        }}))
        .unwrap(),
    )
    .unwrap();
    let mut request = RunRequest {
        cancel: Some(cancel),
        ..RunRequest::new(&path, count)
    };
    match command::run(&mut request) {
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

#[trace("FR-753-AC-11", "FR-752-AC-26")]
#[test]
fn whole_plan_signature_cancellation_precedes_missing_bits_and_dispatch() {
    let directory = fixture();
    let root = directory.path();
    let mut count = Count::default();
    let live_fixture = FixtureContext::new();
    let live_cancel = live_fixture.bounds().cancel();
    let live = invoke(root, live_cancel, &mut count);
    assert_eq!(live.0, 20);
    assert_eq!(live.1["cause"], "missing-member");
    assert!(live.1.to_string().contains("max_value_bits"));
    let fixture = FixtureContext::new().with_deadline();
    let cancel = fixture.bounds().cancel();
    let stopped = invoke(root, cancel, &mut count);
    assert_eq!(stopped.0, 22, "{stopped:?}");
    assert_eq!(stopped.1["code"], "cancelled");
    assert_eq!(stopped.1["cause"], "deadline");
    let message = stopped.1["message"].as_str().unwrap();
    eprintln!("signature-cancellation: {message}");
    assert!(stopped.1.get("verification_plan").is_none());
    assert_eq!(count.0.get(), 0);
}
