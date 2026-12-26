// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host-only tool cross-checks for FR-1051. Cargo excludes this target by
//! default; `make external-oracle` selects its two live test functions.

use std::collections::BTreeSet;
use std::path::Path;
use std::time::Duration;

use ix_trace_rs::trace;

#[path = "support/claims.rs"]
pub mod claims;
#[path = "support/world.rs"]
mod shared_world;

#[path = "it/analyze_cli_support.rs"]
mod analyze_cli_support;
#[path = "it/analyze_family_support.rs"]
#[expect(
    dead_code,
    reason = "shared integration fixture helpers span multiple test binaries"
)]
mod analyze_family_support;
#[expect(
    dead_code,
    reason = "shared integration fixture helpers span multiple test binaries"
)]
#[path = "support/counter.rs"]
mod counter;
#[path = "it/external_oracle/mod.rs"]
pub(crate) mod external_oracle;
#[path = "it/external_oracle_rows.rs"]
mod external_oracle_rows;
#[path = "it/external_oracle_timed.rs"]
mod external_oracle_timed;
#[path = "it/fixture_ids.rs"]
mod fixture_ids;
#[path = "support/letters.rs"]
mod letters;
#[path = "it/litmus.rs"]
mod litmus;
#[path = "it/long_run_certificate.rs"]
mod long_run_certificate;
#[path = "it/long_run_support.rs"]
mod long_run_support;
#[path = "it/model_intake_support.rs"]
mod model_intake_support;
#[path = "it/model_settle_support.rs"]
mod model_settle_support;
#[path = "it/prob_world.rs"]
mod prob_world;
#[path = "it/probability_forgery_support.rs"]
#[expect(
    dead_code,
    reason = "shared integration fixture helpers span multiple test binaries"
)]
mod probability_forgery_support;
#[path = "support/route.rs"]
#[allow(
    dead_code,
    reason = "shared integration fixture helpers span multiple test binaries"
)]
mod route;
#[path = "support/timed_world.rs"]
mod timed_world;
#[path = "it/timed_zone_checker.rs"]
mod timed_zone_checker;
#[path = "it/zone_replay.rs"]
mod zone_replay;
#[path = "it/zone_search.rs"]
#[expect(
    dead_code,
    reason = "shared integration fixture helpers span multiple test binaries"
)]
mod zone_search;
#[path = "it/zone_support.rs"]
mod zone_support;

#[trace("FR-1051-AC-28")]
#[test]
fn storm_agrees_with_each_exported_hand_value() {
    let cases = external_oracle::probabilistic::storm_cases();
    let found: BTreeSet<_> = cases.iter().map(|case| case.route.clone()).collect();
    assert_eq!(
        found,
        external_oracle_rows::routes("Storm"),
        "the external cross-check has a case for every Storm row"
    );

    let pins = external_oracle::runner::pins();
    let docker = std::env::var_os("STORM_DOCKER")
        .map(std::path::PathBuf::from)
        .expect("storm: set STORM_DOCKER to the provisioned Docker executable");
    let models = Path::new(env!("CARGO_TARGET_TMPDIR"));
    let version = external_oracle::runner::storm(
        &pins.storm,
        &docker,
        models,
        &format!("fsl-oracle-version-{}", std::process::id()),
        &["--version"],
    )
    .expect("storm: build a pinned invocation");
    let version = external_oracle::runner::run(version, Duration::from_secs(30))
        .expect("storm: run the pinned image");
    external_oracle::runner::check_storm_version(&version, &pins.storm.version)
        .expect("storm: verify the pinned semantic version");

    for case in cases {
        let filename = format!("{}.pm", case.name);
        let file = models.join(&filename);
        std::fs::write(&file, case.model)
            .unwrap_or_else(|error| panic!("{}: {error}", file.display()));
        let container = format!("fsl-oracle-{}-{}", case.name, std::process::id());
        let arguments = [
            "--prism",
            &format!("/model/{filename}"),
            "--prop",
            &case.property,
            "--exact",
        ];
        let output = external_oracle::runner::run(
            external_oracle::runner::storm(&pins.storm, &docker, models, &container, &arguments)
                .unwrap_or_else(|failure| panic!("{}: {failure}", case.route)),
            Duration::from_secs(180),
        )
        .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        let parsed = external_oracle::runner::parse_storm_output(&output)
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        assert_eq!(parsed.value, case.value, "{} {}", case.route, case.name);
        assert_eq!(parsed.states, case.states, "{} states", case.route);
        assert_eq!(
            parsed.transitions, case.transitions,
            "{} transitions",
            case.route
        );
    }
}

#[trace("FR-1051-AC-34")]
#[test]
fn tck_reach_agrees_with_each_exported_hand_answer() {
    let cases = external_oracle_timed::tchecker_cases();
    let found: BTreeSet<_> = cases.iter().map(|case| case.route.clone()).collect();
    assert_eq!(
        found,
        external_oracle_rows::routes("TChecker"),
        "the external cross-check has a case for every TChecker row"
    );

    let pin = external_oracle::runner::pins().tchecker;
    assert_eq!(
        pin.commit, "fa36f8aa26bc642510d92b56def4b6220845a588",
        "tck-reach configured source revision"
    );
    println!(
        "{}",
        external_oracle::runner::tchecker_source_evidence(&pin)
    );
    let program = std::env::var_os("TCK_REACH")
        .map(std::path::PathBuf::from)
        .expect("tck-reach: set TCK_REACH to the executable to cross-check");

    for case in cases {
        let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{}.tck", case.name));
        std::fs::write(&file, case.system)
            .unwrap_or_else(|error| panic!("{}: {error}", file.display()));
        let mut invocation = external_oracle::runner::tck_reach(&program)
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        invocation
            .command
            .args(["-a", "reach", "-l", case.label])
            .arg(&file);
        let output = external_oracle::runner::run(invocation, Duration::from_secs(180))
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        let reachable = external_oracle::runner::parse_tck_reach_output(&output)
            .unwrap_or_else(|failure| panic!("{}: {failure}", case.route));
        assert_eq!(reachable, case.reachable, "{} {}", case.route, case.name);
    }
}
