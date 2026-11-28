// SPDX-License-Identifier: AGPL-3.0-or-later
//! In-process peak-RSS measurements for the TC-3242 redefinition fixture.

use std::{
    path::{Path, PathBuf},
    time::Instant,
};

use fsl_command::command::{self, RequestOverrides, RunLimits};
use fsl_foundation::Setting;
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[derive(Default)]
struct PhaseStats {
    active: Vec<(fsl_package::test_support::S4Phase, Instant)>,
    elapsed: Vec<(fsl_package::test_support::S4Phase, u128)>,
}

impl PhaseStats {
    fn record(&mut self, event: fsl_package::test_support::EmitProbeEvent<'_>) {
        use fsl_package::test_support::EmitProbeEvent as Event;

        match event {
            Event::PhaseStarted(phase) => self.active.push((phase, Instant::now())),
            Event::PhaseFinished(phase) => {
                if let Some(index) = self
                    .active
                    .iter()
                    .rposition(|(active, _)| *active == phase)
                {
                    let (_, started) = self.active.remove(index);
                    self.elapsed.push((phase, started.elapsed().as_micros()));
                }
            }
            Event::NodeIdSlotVisited
            | Event::ReadIndexWork(_)
            | Event::WriteIndexDiagnostics(_)
            | Event::DocumentNodeDiagnostics(_)
            | Event::RetainedCounts(_)
            | Event::TypedGraph(_, _) => {}
        }
    }

    fn longest_phase(&self) -> Option<(fsl_package::test_support::S4Phase, u128)> {
        self.elapsed
            .iter()
            .copied()
            .max_by_key(|(_, elapsed)| *elapsed)
    }
}

fn peak_rss_kib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    status.lines().find_map(|line| {
        let value = line.strip_prefix("VmHWM:")?.split_whitespace().next()?;
        value.parse().ok()
    })
}

fn redefinition_model(links: usize) -> Vec<u8> {
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../fixtures/cli-contract/counter.semantic-ir.json"
    ))
    .expect("counter model fixture is JSON");
    let types = model["types"].as_array_mut().expect("types");

    for index in 0..=links {
        let name = format!("Link{index:04}");
        let identity = format!("ix://test/counter/{name}");
        let generated = |suffix: &str| {
            json!({"generated":{"generatorIdentity":format!("{identity}/{suffix}"),
                "generatorVersion":"1.0.0",
                "inputIdentities":[format!("{identity}/{suffix}")]}})
        };
        let mut operation = json!({
            "identity":format!("{identity}/query"),"name":"query",
            "params":[],"pre":[],"post":[],"origin":generated("query"),
            "frame":{"modifies":[],"creates":[],"deletes":[]}
        });
        if index > 0 {
            operation["redefines"] = json!(format!("ix://test/counter/Link{:04}/query", index - 1));
        }
        let supertypes = index
            .checked_sub(1)
            .map(|parent| json!([format!("ix://test/counter/Link{parent:04}")]))
            .unwrap_or_else(|| json!([]));
        types.push(json!({
            "identity":identity,"displayName":name,
            "kind":{"module":"test/counter","name":"object_type"},
            "roles":[],"origin":generated("type"),"constraints":[],"extensions":[],
            "unknownPolicy":"reject","supertypes":supertypes,"fields":[],
            "operations":[operation]
        }));
    }

    serde_json::to_vec(&model).expect("redefinition model serializes")
}

fn compile_request(directory: &Path, links: usize) -> PathBuf {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile values = \"filament.value.complete/v1\";\n\
        profile paths = \"filament.temporal.infinite-trace/v1\";\n\
        model Queue = \"test/counter\";\n\
        temporal Bounded using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
          always holds(q.value <= 2)\n\
        }\n";
    std::fs::write(directory.join("workflow.fsl"), source).expect("program writes");
    std::fs::write(directory.join("model.json"), redefinition_model(links))
        .expect("counter model writes");

    let request = json!({"format":"native-compile/1", "request": {
        "models": [{"format":"semantic-ir/2.0.0", "source": {
            "file":"model.json", "authority":"contracts", "identity":"counter-redefinition",
            "document":"CounterRedefinition", "formal_revision":1
        }}],
        "program": {"source": {"file":"workflow.fsl", "authority":"contracts",
            "identity":"qsl-3644", "document":"RedefinitionMemory", "formal_revision":1}}
    }});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("request serializes"),
    )
    .expect("request writes");
    path
}

fn measure_redefinition(links: usize) {
    let directory = tempfile::tempdir().expect("redefinition workspace");
    let path = compile_request(directory.path(), links);
    let limits = std::collections::BTreeMap::from([(Setting::EmitOutputBytes, 1_u64 << 32)]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let mut stats = PhaseStats::default();
    let mut observer = |event: fsl_package::test_support::EmitProbeEvent<'_>| stats.record(event);
    let mut probe = fsl_package::test_support::EmissionProbe::new(&mut observer);
    let outcome = command::compile_outcome_with_probe(
        &path,
        RunLimits::default(),
        &overrides,
        &mut probe,
    )
    .expect("the redefinition fixture emits under the 4 GiB output bound");
    let output_bytes = outcome.package_bytes().len();
    assert!(output_bytes > 0, "the package has output bytes");
    let peak_rss = peak_rss_kib();
    eprintln!(
        "QSL3644_EMIT_MEASURE links={links} output_bytes={output_bytes} peak_rss_kib={peak_rss:?} longest_phase={:?}",
        stats.longest_phase(),
    );
}

#[trace("TC-3242", "FR-620-AC-15")]
#[test]
fn emit_memory_redefinition_at_100_links() {
    measure_redefinition(100);
}

#[trace("TC-3242", "FR-620-AC-15")]
#[test]
fn emit_memory_redefinition_at_250_links() {
    measure_redefinition(250);
}

#[trace("TC-3242", "FR-620-AC-15")]
#[test]
fn emit_memory_redefinition_at_500_links() {
    measure_redefinition(500);
}

#[trace("TC-3242", "FR-620-AC-15")]
#[test]
fn emit_memory_redefinition_at_1000_links() {
    measure_redefinition(1_000);
}
