// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-8 over every record family the checker emits: for each admission
//! corpus fixture, and for the timed, probabilistic, protocol and refusing
//! units added here, the canonical package bytes, every occurrence's
//! `Location` and source region, every node's declaration key, the claim
//! occurrence a clause is found by, and each refusal in order.
//!
//! Each section is recorded as its line count and a 128-bit FNV-1a digest.
//! Set `FR400_PARITY_CAPTURE_PATH` to a directory to write the digest file and
//! the full text each digest covers.

use std::fmt::Write as _;

use ix_trace_rs::trace;

use super::*;

const EXPECTED: &str = include_str!("fr400_parity.expected");

/// The digest lines the test compares, and the full text behind them.
#[derive(Default)]
pub(super) struct Recording {
    pub(super) digests: String,
    pub(super) full: String,
}

impl Recording {
    pub(super) fn section(&mut self, name: &str, lines: &[String]) {
        let mut digest: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
        for line in lines {
            for byte in line.bytes().chain(*b"\n") {
                digest ^= u128::from(byte);
                digest = digest.wrapping_mul(0x0000_0000_0100_0000_0000_0000_0000_013b);
            }
        }
        writeln!(self.digests, "{name}|lines={}|{digest:032x}", lines.len())
            .expect("writing to a string succeeds");
        for line in lines {
            writeln!(self.full, "{name}|{line}").expect("writing to a string succeeds");
        }
    }

    fn emission(&mut self, name: &str, emission: &Emission) {
        let bytes = emission.package().bytes();
        self.section(
            &format!("{name}|bytes={}", bytes.len()),
            &[String::from_utf8_lossy(bytes).into_owned()],
        );
        let omitted = emission
            .omitted()
            .iter()
            .map(|node| format!("{node:?}"))
            .collect::<Vec<_>>();
        self.section(&format!("{name}|omitted"), &omitted);
    }

    fn graph(&mut self, name: &str, package: &CheckedPackage) {
        let (bounds, storage) = crate::emit::tests::execution();
        let graph = package.checker_record();
        let occurrences = graph
            .occurrences(&bounds, &storage)
            .expect("an uncancelled occurrence walk")
            .map(|(node, origin, location)| {
                format!(
                    "{}|{}|{}|{location:?}|{:?}",
                    crate::emit::tests::key_text(&node),
                    origin.role().as_str(),
                    origin.ordinal(),
                    graph.region(location),
                )
            })
            .collect::<Vec<_>>();
        self.section(&format!("{name}|occurrences"), &occurrences);
        let declarations = graph
            .semantic_graph()
            .nodes()
            .map(|node| {
                format!(
                    "{}|{:?}",
                    crate::emit::tests::key_text(&node.key()),
                    graph.checked().resolve_declaration(&node.key())
                )
            })
            .collect::<Vec<_>>();
        self.section(&format!("{name}|declarations"), &declarations);
        // The clause node each clause is found by (a certificate request
        // names a clause item by that node's claim occurrence).
        let clauses = graph
            .checked()
            .temporal_clauses()
            .iter()
            .map(|node| {
                let found = graph
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .position(|other| other.clause() == node.clause());
                format!(
                    "{}|found={found:?}|claim={}|{}",
                    crate::emit::tests::key_text(node.identity()),
                    node.claim().role().as_str(),
                    node.claim().ordinal(),
                )
            })
            .collect::<Vec<_>>();
        self.section(&format!("{name}|temporal-claims"), &clauses);
    }

    /// Compare the digest lines with `expected`, or write them and the full
    /// text under `FR400_PARITY_CAPTURE_PATH` as `<name>.*`.
    pub(super) fn compare(&self, name: &str, expected: &str) {
        if let Some(path) = std::env::var_os("FR400_PARITY_CAPTURE_PATH") {
            let path = std::path::PathBuf::from(path);
            std::fs::create_dir_all(&path).expect("create the capture directory");
            std::fs::write(path.join(format!("{name}.expected")), &self.digests)
                .expect("capture the digests");
            std::fs::write(path.join(format!("{name}.full")), &self.full)
                .expect("capture the full text");
            return;
        }
        assert_eq!(self.digests, expected);
    }

    pub(super) fn refusals(&mut self, name: &str, refusals: &[SemanticCheckRefusal]) {
        let lines = refusals
            .iter()
            .map(|refusal| format!("{refusal:?}"))
            .collect::<Vec<_>>();
        self.section(&format!("{name}|refusals"), &lines);
    }
}

/// A unit over the ConfigVersion model under the event-position profile with
/// `declarations`, checked.
pub(super) fn probabilistic_refusals(declarations: &[&str]) -> Vec<SemanticCheckRefusal> {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n",
    );
    let unit = format!("{unit}{}\n", declarations.join("\n"));
    match check_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
        CheckMode::Linked,
        CheckingLimits::default(),
    ) {
        Ok(_) => panic!("the unit refuses"),
        Err(refusals) => refusals,
    }
}

fn record() -> Recording {
    let mut recording = Recording::default();
    for fixture in Fixture::ALL {
        for (index, emitted) in fixture.emit().into_iter().enumerate() {
            let name = format!("{fixture:?}[{index}]");
            recording.emission(&name, &emitted.emission);
            recording.graph(&name, &emitted.package);
        }
    }

    // Timed model: clock guards, resets, a time invariant and an urgency.
    let (_, guards) = super::super::timed_clauses::emitted(
        &super::super::timed_clauses::document(false),
        "pre Late using v on Config::ConfigVersion::attemptUpdate { \
         self.x >= 1 ms and self.versionNumber > 0 or self.x < 5 ms }\n\
         post Reset using v on Config::ConfigVersion::attemptUpdate { self.x = 0 ms }\n\
         time invariant Bounded when { self.versionNumber >= 0 } { self.x <= 9 ms }\n\
         urgent Always when { true };\n",
    );
    recording.section("TimedModel|wire", &[guards.to_string()]);

    // Timed temporal clause over a model time source.
    let (timed, _) = super::super::timed_no_row::emitted(&super::super::timed_no_row::unit(
        "filament.temporal.timed/v1",
        "time Config dense unit ms;\n",
    ));
    recording.emission("TimedClause", &timed);

    // Probabilistic claims, one per activation form.
    let claims = super::super::probabilistic::claims_package(&[
        &super::super::probabilistic::claim("Stable", "0.5"),
        "probabilistic PerVersion using ev on Config under every scheduler \
         on each (m: Config::ConfigVersion) { probability >= 0.25 [ holds(true) ] }",
    ]);
    recording.emission(
        "ProbabilisticClaims",
        &emit_checked(&claims).expect("the claims emit"),
    );
    recording.graph("ProbabilisticClaims", &claims);

    // Protocol compensation templates, then two of their refusals in order.
    let (compensation, ..) = super::super::protocol_compensation::emitted_unit("", "true", "false")
        .expect("the compensation unit checks");
    recording.emission("Compensation", &compensation);
    let refused = super::super::protocol_compensation::emitted_unit("", "missing", "unknown")
        .expect_err("the unreadable names refuse");
    recording.refusals("Compensation", &refused);

    recording.refusals(
        "Probabilistic",
        &probabilistic_refusals(&[
            "probabilistic High using ev on Config under every scheduler on origin \
             { probability >= 1.5 [ holds(true) ] }",
            "probabilistic Unread using ev on Config under every scheduler on origin \
             { probability >= 0.5 [ holds(missing) ] }",
            "reward cost on ConfigVersion::missing = 1;",
        ]),
    );
    recording
}

/// FR-400-AC-8: nothing the checker publishes for any record family changes
/// when the types it builds move.
#[test]
#[trace("FR-400-AC-8")]
fn every_record_family_publishes_the_recorded_facts() {
    record().compare("fr400_parity", EXPECTED);
}
