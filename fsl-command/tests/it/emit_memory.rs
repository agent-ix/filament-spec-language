// SPDX-License-Identifier: AGPL-3.0-or-later
//! In-process peak-RSS measurements for the TC-3242 redefinition fixture.

use std::{
    collections::BTreeMap,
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
    operand_node_buffer_bytes: u64,
    operand_node_buffer_max: usize,
}

impl PhaseStats {
    fn record(&mut self, event: fsl_package::test_support::EmitProbeEvent<'_>) {
        use fsl_package::test_support::EmitProbeEvent as Event;

        match event {
            Event::PhaseStarted(phase) => self.active.push((phase, Instant::now())),
            Event::PhaseFinished(phase) => {
                if let Some(index) = self.active.iter().rposition(|(active, _)| *active == phase) {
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
            Event::OperandNodeBuffer(bytes) => {
                self.operand_node_buffer_bytes += bytes as u64;
                self.operand_node_buffer_max = self.operand_node_buffer_max.max(bytes);
            }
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

fn find_bytes(haystack: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    haystack
        .get(from..)?
        .windows(needle.len())
        .position(|window| window == needle)
        .map(|offset| from + offset)
}

fn object_end(bytes: &[u8], start: usize) -> usize {
    let mut cursor = start;
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    loop {
        let byte = bytes[cursor];
        if in_string {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                in_string = false;
            }
        } else {
            match byte {
                b'"' => in_string = true,
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        return cursor + 1;
                    }
                }
                _ => {}
            }
        }
        cursor += 1;
    }
}

#[derive(Default)]
struct MemberWireBytes {
    rows: u64,
    type_ref: u64,
    value: u64,
    object_and_separators: u64,
    type_table_entries: u64,
    type_table_bytes: u64,
}

fn member_field_bytes(row: &[u8], marker: &[u8]) -> usize {
    let start = find_bytes(row, marker, 0).expect("member field") + marker.len();
    if marker == b"\"type_ref\":" {
        return row[start..]
            .iter()
            .position(|byte| matches!(byte, b',' | b'}'))
            .expect("type_ref ends")
            + marker.len();
    }
    if marker == b"\"value\":" {
        let mut cursor = start;
        let mut escaped = false;
        while cursor < row.len() {
            let byte = row[cursor];
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' && cursor > start {
                return cursor + 1 - (start - marker.len());
            }
            cursor += 1;
        }
        panic!("member string ends");
    }
    unreachable!("known member field")
}

fn correspondence_member_wire_bytes(bytes: &[u8]) -> MemberWireBytes {
    let marker = b"\"members\":[";
    let form = b"\"semantic_form\":\"model_correspondence\"";
    let graph = find_bytes(bytes, b"\"semantic_graph\":", 0).expect("semantic_graph");
    let form_at = find_bytes(bytes, form, graph).expect("model-correspondence node");
    let mut search = graph;
    let mut marker_start = None;
    while let Some(found) = find_bytes(bytes, marker, search) {
        if found >= form_at {
            break;
        }
        marker_start = Some(found);
        search = found + marker.len();
    }
    let marker_start = marker_start.expect("model-correspondence members");
    let mut cursor = marker_start + marker.len();
    let mut stats = MemberWireBytes::default();
    loop {
        while bytes.get(cursor) == Some(&b',') {
            cursor += 1;
        }
        if bytes.get(cursor) == Some(&b']') {
            break;
        }
        assert_eq!(
            bytes.get(cursor),
            Some(&b'{'),
            "member object starts at {cursor}"
        );
        let end = object_end(bytes, cursor);
        let row = &bytes[cursor..end];
        let type_ref = member_field_bytes(row, b"\"type_ref\":");
        let value = member_field_bytes(row, b"\"value\":");
        stats.rows += 1;
        stats.type_ref += type_ref as u64;
        stats.value += value as u64;
        stats.object_and_separators += (row.len() - type_ref - value) as u64;
        cursor = end;
    }
    let nodes_marker = b"\"nodes\":[";
    let mut node_cursor =
        find_bytes(bytes, nodes_marker, graph).expect("semantic graph nodes") + nodes_marker.len();
    let node_end = loop {
        while bytes.get(node_cursor) == Some(&b',') {
            node_cursor += 1;
        }
        assert_eq!(
            bytes.get(node_cursor),
            Some(&b'{'),
            "node object starts at {node_cursor}"
        );
        let end = object_end(bytes, node_cursor);
        if form_at < end {
            break end;
        }
        node_cursor = end;
    };
    let node = &bytes[node_cursor..node_end];
    let body_marker = b"\"body\":{";
    let body_start =
        find_bytes(node, body_marker, 0).expect("correspondence body") + body_marker.len() - 1;
    let body_end = object_end(node, body_start);
    let body = &node[body_start..body_end];
    let type_table_marker = b"\"literal_types\":[";
    let mut type_cursor = find_bytes(body, type_table_marker, 0).expect("literal type table")
        + type_table_marker.len();
    loop {
        while body.get(type_cursor) == Some(&b',') {
            type_cursor += 1;
        }
        if body.get(type_cursor) == Some(&b']') {
            break;
        }
        assert_eq!(
            body.get(type_cursor),
            Some(&b'{'),
            "type id starts at {type_cursor}"
        );
        let end = object_end(body, type_cursor);
        stats.type_table_entries += 1;
        stats.type_table_bytes += (end - type_cursor) as u64;
        type_cursor = end;
    }
    stats
}

fn node_kind_byte_histogram(bytes: &[u8]) -> BTreeMap<String, u64> {
    let marker = b"\"nodes\":[";
    let graph = find_bytes(bytes, b"\"semantic_graph\":", 0).expect("semantic_graph");
    let mut cursor =
        find_bytes(bytes, marker, graph).expect("semantic_graph nodes array") + marker.len();
    let mut histogram = BTreeMap::new();
    loop {
        while bytes.get(cursor) == Some(&b',') {
            cursor += 1;
        }
        if bytes.get(cursor) == Some(&b']') {
            break;
        }
        assert_eq!(
            bytes.get(cursor),
            Some(&b'{'),
            "node object starts at {cursor}"
        );
        let start = cursor;
        let mut depth = 0usize;
        let mut in_string = false;
        let mut escaped = false;
        loop {
            let byte = bytes[cursor];
            if in_string {
                if escaped {
                    escaped = false;
                } else if byte == b'\\' {
                    escaped = true;
                } else if byte == b'"' {
                    in_string = false;
                }
            } else {
                match byte {
                    b'"' => in_string = true,
                    b'{' => depth += 1,
                    b'}' => {
                        depth -= 1;
                        if depth == 0 {
                            cursor += 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            cursor += 1;
        }
        let node = &bytes[start..cursor];
        let tag_marker = b"\"node_tag\":\"";
        let tag_start = find_bytes(node, tag_marker, 0).expect("node_tag") + tag_marker.len();
        let tag_end = node[tag_start..]
            .iter()
            .position(|byte| *byte == b'"')
            .expect("node_tag ends")
            + tag_start;
        let tag = String::from_utf8(node[tag_start..tag_end].to_vec()).expect("node_tag is UTF-8");
        *histogram.entry(tag).or_insert(0) += node.len() as u64;
    }
    histogram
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

    let request = json!({"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": {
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
    let probe = fsl_package::test_support::EmissionProbe::new(&mut observer);
    let outcome = command::compile(&fsl_command::command::CompileRequest {
        limits: Some(RunLimits::default()),
        overrides,
        probe: Some(&std::cell::RefCell::new(probe)),
        ..fsl_command::command::CompileRequest::new(&path)
    })
    .expect("the redefinition fixture emits under the 4 GiB output bound");
    let output_bytes = outcome.package_bytes().len();
    assert!(
        output_bytes > 0 && output_bytes <= (1 << 30),
        "the emitted package fits the unchanged 1 GiB AC-15 output budget: {output_bytes}"
    );
    assert!(
        stats.operand_node_buffer_bytes
            <= u64::try_from(links)
                .expect("fixture link count fits u64")
                .saturating_mul(700),
        "operand-slot buffers stay bounded by link count: {} bytes for {links} links",
        stats.operand_node_buffer_bytes
    );
    assert!(
        stats.operand_node_buffer_max <= 2 * 1024,
        "no operand-slot buffer exceeds 2 KiB: {} bytes",
        stats.operand_node_buffer_max
    );
    let node_bytes = node_kind_byte_histogram(outcome.package_bytes());
    let correspondence_bytes = correspondence_member_wire_bytes(outcome.package_bytes());
    let peak_rss = peak_rss_kib();
    eprintln!(
        "QSL3644_EMIT_MEASURE links={links} output_bytes={output_bytes} peak_rss_kib={peak_rss:?} node_bytes={node_bytes:?} correspondence={{rows:{},type_table_entries:{},type_table_bytes:{},member_type_ref_bytes:{},member_value_bytes:{},member_object_and_separators:{}}} operand_node_buffers={{total_bytes:{},max_bytes:{}}} longest_phase={:?}",
        correspondence_bytes.rows,
        correspondence_bytes.type_table_entries,
        correspondence_bytes.type_table_bytes,
        correspondence_bytes.type_ref,
        correspondence_bytes.value,
        correspondence_bytes.object_and_separators,
        stats.operand_node_buffer_bytes,
        stats.operand_node_buffer_max,
        stats.longest_phase(),
    );
}

#[trace("TC-3242", "FR-620-AC-15", "FSpec-FR-322-AC-553")]
#[test]
fn emit_memory_redefinition_at_100_links() {
    measure_redefinition(100);
}

#[trace("TC-3242", "FR-620-AC-15", "FSpec-FR-322-AC-553")]
#[test]
fn emit_memory_redefinition_at_250_links() {
    measure_redefinition(250);
}

#[trace("TC-3242", "FR-620-AC-15", "FSpec-FR-322-AC-553")]
#[test]
fn emit_memory_redefinition_at_500_links() {
    measure_redefinition(500);
}

#[trace("TC-3242", "FR-620-AC-15", "FSpec-FR-322-AC-553")]
#[test]
fn emit_memory_redefinition_at_1000_links() {
    measure_redefinition(1_000);
}
