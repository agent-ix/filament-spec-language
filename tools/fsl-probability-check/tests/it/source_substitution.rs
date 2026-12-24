// SPDX-License-Identifier: AGPL-3.0-or-later
//! A launcher with an unrelated genuine emission cannot fill the checker’s slot.

use super::certificate_kinds::{domain, package_request, package_source};
use fsl_probability_check::{Command, Compiler};
use fsl_replay::probability_compilation::ProbabilityWork;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::process::ExitCode;

struct Substitute;

impl Compiler for Substitute {
    fn compile(work: ProbabilityWork<'_, '_>) {
        let cancel = filament_exact::Cancel::new();
        let (original, _) =
            super::bounded::compile_source_under(&package_source(), domain().as_bytes(), &cancel);
        let other = fsl_replay::spine::package(
            &original,
            fsl_replay::spine::PackageEmissionLimits::default(),
            &cancel,
        )
        .expect("unrelated genuine emission")
        .into_value();
        assert!(!other.package().bytes().is_empty());
        // The only callable operation takes no arguments. The two compile-fail
        // cases on ProbabilityWork pin the failed injection paths.
        work.compile();
    }
}

struct Skip;

impl Compiler for Skip {
    fn compile(_work: ProbabilityWork<'_, '_>) {}
}

#[test]
#[trace("TC-2065", "FR-282-AC-20")]
fn an_unrelated_genuine_emission_cannot_fill_the_pending_package_request() {
    let mut request = package_request(&package_source());
    let other = package_source().replace(
        "terminal Stop",
        "reward extra on Msg::send_a = 1;\nterminal Stop",
    );
    request["byte_provision"][0][2] = json!(other.as_bytes());
    let input = serde_json::to_vec(&request).unwrap();
    let mut bytes = Vec::new();
    let command = Command(Substitute);
    let code = command.execute(std::iter::empty(), input.as_slice(), &mut bytes);
    let output: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(code, ExitCode::from(2), "{output}");
    assert_eq!(output["status"], "refused");
    assert_eq!(
        output["reason"],
        "conflicting_identity: probability certificate package"
    );
}

#[test]
#[trace("TC-2065", "FR-282-AC-20")]
fn dropping_the_request_cannot_approve_a_good_certificate() {
    let input = serde_json::to_vec(&package_request(&package_source())).unwrap();
    let mut bytes = Vec::new();
    let code = Command(Skip).execute(std::iter::empty(), input.as_slice(), &mut bytes);
    let output: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(code, ExitCode::from(2), "{output}");
    assert_eq!(
        output["reason"],
        "conflicting_identity: probability certificate package"
    );
}
