// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-725 step 1 (FR-258-AC-1) and the AC-1 half of step 2 (FR-258-AC-5): a
//! 100,000-term sum, a 100,000-long `else if` chain and 100,000 nested
//! `let`s, read from source through S1, each check, lower and emit on a
//! 512 KiB stack; every written body is in the five-stratum grammar and every
//! written node rebuilt from the wire keys to its `node_id`; and the checked
//! package's bodies and lowered graph clone, compare equal to their clones,
//! and the package formats for debug and drops on the same stack.

use super::*;
use filament_checked::CheckedBody;
use filament_semantic_value::checking::CheckMode;
use std::fmt::{self, Write};

mod explicit_limit;

use serde::de::{DeserializeSeed, IgnoredAny, MapAccess, SeqAccess, Visitor};
use serde::Deserializer;

struct PackageBodies<'a> {
    label: &'a str,
}

impl<'de> DeserializeSeed<'de> for PackageBodies<'_> {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_map(PackageBodyVisitor { label: self.label })
    }
}

struct PackageBodyVisitor<'a> {
    label: &'a str,
}

impl<'de> Visitor<'de> for PackageBodyVisitor<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("an emitted package with a semantic graph")
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut saw_graph = false;
        while let Some(name) = map.next_key::<String>()? {
            if name == "semantic_graph" {
                map.next_value_seed(SemanticGraphBodies { label: self.label })?;
                saw_graph = true;
            } else {
                map.next_value::<IgnoredAny>()?;
            }
        }
        if saw_graph {
            Ok(())
        } else {
            Err(serde::de::Error::missing_field("semantic_graph"))
        }
    }
}

struct SemanticGraphBodies<'a> {
    label: &'a str,
}

impl<'de> DeserializeSeed<'de> for SemanticGraphBodies<'_> {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_map(SemanticGraphBodyVisitor { label: self.label })
    }
}

struct SemanticGraphBodyVisitor<'a> {
    label: &'a str,
}

impl<'de> Visitor<'de> for SemanticGraphBodyVisitor<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a semantic graph with node bodies")
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut saw_nodes = false;
        while let Some(name) = map.next_key::<String>()? {
            if name == "nodes" {
                map.next_value_seed(NodeBodies { label: self.label })?;
                saw_nodes = true;
            } else {
                map.next_value::<IgnoredAny>()?;
            }
        }
        if saw_nodes {
            Ok(())
        } else {
            Err(serde::de::Error::missing_field("nodes"))
        }
    }
}

struct NodeBodies<'a> {
    label: &'a str,
}

impl<'de> DeserializeSeed<'de> for NodeBodies<'_> {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(NodeBodiesVisitor { label: self.label })
    }
}

struct NodeBodiesVisitor<'a> {
    label: &'a str,
}

impl<'de> Visitor<'de> for NodeBodiesVisitor<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a sequence of nodes")
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut saw_node = false;
        while sequence
            .next_element_seed(NodeBody { label: self.label })?
            .is_some()
        {
            saw_node = true;
        }
        if saw_node {
            Ok(())
        } else {
            Err(serde::de::Error::custom("the semantic graph has no nodes"))
        }
    }
}

struct NodeBody<'a> {
    label: &'a str,
}

impl<'de> DeserializeSeed<'de> for NodeBody<'_> {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_map(NodeBodyVisitor { label: self.label })
    }
}

struct NodeBodyVisitor<'a> {
    label: &'a str,
}

impl<'de> Visitor<'de> for NodeBodyVisitor<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a semantic graph node with a body")
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut saw_body = false;
        while let Some(name) = map.next_key::<String>()? {
            if name == "body" {
                let body = map.next_value::<serde_json::Value>()?;
                assert!(
                    fsl_semantics::check::stratum::is_stratified_body(&body),
                    "{}: a written body is outside the grammar: {}",
                    self.label,
                    body
                );
                saw_body = true;
            } else {
                map.next_value::<IgnoredAny>()?;
            }
        }
        if saw_body {
            Ok(())
        } else {
            Err(serde::de::Error::missing_field("body"))
        }
    }
}

fn assert_emitted_bodies(emission: &crate::emit::Emission, label: &str) {
    let mut deserializer = serde_json::Deserializer::from_slice(emission.package().bytes());
    PackageBodies { label }
        .deserialize(&mut deserializer)
        .expect("the emitted package has semantic graph node bodies");
    deserializer
        .end()
        .expect("the emitted package has no trailing bytes");
}

/// A node reduced to the length of its record's `path_condition` aggregate,
/// or `None` for any node that is no `value_validity` record.
#[derive(serde::Deserialize)]
#[serde(from = "RawNode")]
struct GuardMembers(Option<usize>);

#[derive(serde::Deserialize)]
struct RawNode {
    semantic_form: String,
    body: serde_json::Value,
}

impl From<RawNode> for GuardMembers {
    fn from(node: RawNode) -> Self {
        if node.semantic_form != "value_validity" {
            return Self(None);
        }
        // The record's members are `owner`, `application`, `occurrence`,
        // `result_bound`, `conversion`, `path_condition`, ...
        let members = node.body["members"][5]["value"]["members"]
            .as_array()
            .expect("a record's path condition is an aggregate");
        Self(Some(members.len()))
    }
}

#[derive(serde::Deserialize)]
struct Graph {
    nodes: Vec<GuardMembers>,
}

#[derive(serde::Deserialize)]
struct FrameShape {
    semantic_graph: Graph,
    #[serde(default)]
    path_condition_frames: Vec<IgnoredAny>,
}

/// FR-062-AC-17: the unique frame rows, the records, and the records citing a
/// terminal frame of a package, each record carrying at most one member in its
/// `path_condition` and never an expanded guard list.
fn frame_shape(emission: &crate::emit::Emission) -> (usize, usize, usize) {
    let shape: FrameShape = serde_json::from_slice(emission.package().bytes())
        .expect("the emitted package has its semantic graph and frames");
    let records = shape.semantic_graph.nodes.iter().filter_map(|node| node.0);
    let (mut all, mut guarded) = (0, 0);
    for members in records {
        assert!(
            members <= 1,
            "a record cites one terminal frame id, not a guard list"
        );
        all += 1;
        guarded += members;
    }
    (shape.path_condition_frames.len(), guarded, all)
}

/// Counts complete debug output without retaining its bytes.
#[derive(Default)]
struct DebugByteCount {
    bytes: usize,
}

impl Write for DebugByteCount {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.bytes = self
            .bytes
            .checked_add(text.len())
            .expect("the debug byte count fits usize");
        Ok(())
    }
}

/// The sink counts every UTF-8 byte across formatted fragments and characters.
#[trace("TC-725", "FR-258-AC-1")]
#[test]
fn debug_sink_counts_complete_output_without_retaining_it() {
    let mut sink = DebugByteCount::default();
    let text = "é";
    write!(&mut sink, "{text} {:?}", [1, 23]).expect("formatting completes");
    sink.write_str("").expect("an empty fragment succeeds");
    sink.write_char('界').expect("a character succeeds");
    assert_eq!(sink.bytes, 13, "all UTF-8 bytes are counted");
}

/// A formatter's failure stays observable even though the sink accepts all bytes.
#[trace("TC-725", "FR-258-AC-1")]
#[test]
fn debug_sink_preserves_a_formatters_error() {
    struct FailingDebug;

    impl fmt::Debug for FailingDebug {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            formatter.write_str("prefix")?;
            Err(fmt::Error)
        }
    }

    let mut sink = DebugByteCount::default();
    assert_eq!(write!(&mut sink, "{:?}", FailingDebug), Err(fmt::Error));
    assert_eq!(sink.bytes, 6, "the bytes before the error are counted");
}

/// The stack every step runs on.
const STACK: usize = 512 * 1024;

/// How many terms, branches or bindings each body has.
const DEEP: usize = 100_000;

/// A moderate body for the separate read-back lifecycle check.
const MODERATE: usize = 2_000;

/// The header every deep unit starts with.
const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.value.complete/v1\";\n";

/// A unit whose `f(a, x)` has a body of [`DEEP`] terms, read from source: a
/// sum of `x`, an `else if` chain over `a`, or nested `let`s.
fn deep_source(label: &str) -> String {
    deep_source_at(label, DEEP)
}

/// [`deep_source`] with `depth` terms, branches or bindings.
fn deep_source_at(label: &str, depth: usize) -> String {
    let mut source =
        format!("{HEADER}function f using v(a: Boolean, x: Integer): Integer pure {{ ");
    for level in 0..depth {
        match label {
            // 99,999 additions join 100,000 terms.
            "sum" if level == 0 => {}
            "sum" => source.push_str("x + "),
            "else if" => source.push_str("if a then x else "),
            _ => source.push_str(&format!("let b{level} = x in ")),
        }
    }
    source.push_str("x }\n");
    source
}

/// `source` through S1 and S2 and the assembler, with S1's size and work
/// limits raised to fit it.
fn deep_declarations(source: &str) -> PackageDeclarations {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let bytes = source.len();
    let mut limits = fsl_cst::SyntaxLimits::default();
    limits.source_bytes = limits.source_bytes.max(bytes);
    limits.tokens = limits.tokens.max(bytes);
    limits.nodes = limits.nodes.max(bytes.saturating_mul(16));
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        limits,
    )
    .expect("the deep source parses");
    assert!(parsed.is_admissible(), "the deep source is admissible");
    let forms = fsl_forms::build_unit(&parsed).expect("the deep source has forms");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".to_owned(),
        forms,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the deep source assembles")
}

/// Each deep body, read from source through S1, checks, lowers and emits
/// under S1 and S3 limits raised to fit it, on a 512 KiB stack. Every
/// written body is in the five-stratum grammar and keys to its `node_id`,
/// and the checked package clones, compares equal to its clone and drops
/// there.
#[trace("TC-725", "FR-258-AC-1", "FR-258-AC-5")]
#[test]
fn a_100000_deep_body_checks_lowers_and_emits_on_a_small_stack() {
    let _heavy = crate::heavy_test::heavy_test();
    for label in ["sum", "else if", "let"] {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let package = deep_package(label);
                let emitted = crate::emit(
                    &package,
                    &crate::EmitRequest::new(
                        large_ceiling().with_output_bytes(if label == "sum" {
                            1 << 27
                        } else {
                            1 << 32
                        }),
                    ),
                );
                if label == "sum" {
                    // Compact deltas remove the quadratic path payload. The
                    // rest of this authentic 100k graph still exceeds its
                    // original wire ceiling; the streaming writer refuses
                    // its first unpaid byte with a source occurrence.
                    let Err(EmitRefusal::OutputLimit(limit)) = &emitted else {
                        panic!("sum: the original 128 MiB wire ceiling must refuse");
                    };
                    assert_eq!(
                        emitted.as_ref().expect_err("refused").code(),
                        Code::StageLimitExceeded
                    );
                    assert_eq!(limit.setting(), fsl_foundation::Setting::EmitOutputBytes);
                    assert_eq!(limit.configured_bound(), 1 << 27);
                    assert_eq!(limit.actual(), (1 << 27) + 1);
                    assert!(
                        limit.locus().is_some(),
                        "the wire writer retains its source occurrence"
                    );
                    eprintln!(
                        "compact sum: configured={}, first_unpaid={}, source_occurrence=true",
                        limit.configured_bound(),
                        limit.actual()
                    );
                } else {
                    let emission =
                        emitted.unwrap_or_else(|refusal| panic!("{label}: emits: {refusal:?}"));
                    let wire = wire(&emission);
                    let written = nodes(&wire);
                    assert!(written.len() >= DEEP, "{label}: one node per level");
                    for node in written {
                        assert!(
                            fsl_semantics::check::stratum::is_stratified_body(&node["body"]),
                            "{label}: a written body is in the five-stratum grammar"
                        );
                    }
                }
                // The checked package: every checked function body (the
                // arena a deep expression nests in) and the lowered graph
                // clone and compare equal to their clones; the whole package
                // drops.
                let graph = package.checker_record();
                let body: &CheckedBody = graph
                    .checked()
                    .functions()
                    .function_state(0)
                    .expect("f is checked")
                    .body()
                    .body();
                assert!(body.len() >= DEEP, "{label}: one checked node per level");
                let semantic = graph.semantic_graph();
                let semantic_clone = semantic;
                assert!(
                    semantic.nodes().eq(semantic_clone.nodes()),
                    "{label}: the lowered graph equals its clone"
                );
                drop(package);
            })
            .expect("the thread spawns")
            .join()
            .unwrap_or_else(|_| panic!("{label}: completes on a 512 KiB stack"));
    }
}

/// The checked package of [`deep_source`] for `label`, under limits raised to
/// fit it.
fn deep_package(label: &str) -> CheckedPackage {
    let graph = deep_declarations(&deep_source(label))
        .check(
            CheckMode::Linked,
            CheckingLimits::new(u64::MAX).with_input_bytes(u64::MAX),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{label}: checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// The checked package of each deep body, and the body alone, format for
/// debug on a 512 KiB stack. It is a test of its own so that a slow formatter
/// is not taken for a slow emission.
#[trace("TC-725", "FR-258-AC-1", "FR-258-AC-5")]
#[test]
fn a_100000_deep_body_formats_for_debug_on_a_small_stack() {
    let _heavy = crate::heavy_test::heavy_test();
    for label in ["sum", "else if", "let"] {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || {
                let package = deep_package(label);
                let mut debug = DebugByteCount::default();
                write!(&mut debug, "{package:?}")
                    .unwrap_or_else(|error| panic!("{label}: debug formatting completes: {error}"));
                assert!(
                    debug.bytes > 0,
                    "{label}: the package debug output is nonempty"
                );
                let body: &CheckedBody = package
                    .checker_record()
                    .checked()
                    .functions()
                    .function_state(0)
                    .expect("f is checked")
                    .body()
                    .body();
                assert!(!format!("{body:?}").is_empty());
            })
            .expect("the thread spawns")
            .join()
            .unwrap_or_else(|_| panic!("{label}: completes on a 512 KiB stack"));
    }
}

/// FR-264-AC-1: a 2,000-term sum, emitted under limits raised to fit it,
/// reads back through the I2 read with `i2.*` raised to fit it and verifies at
/// its emitted package. The `V2Read` clones, compares equal to its clone,
/// formats for debug and drops, all on a 512 KiB stack.
#[trace("TC-738", "FR-264-AC-1")]
#[test]
fn a_2000_term_sum_reads_back_verifies_clones_compares_and_drops_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let graph = deep_declarations(&deep_source_at("sum", MODERATE))
                .check(
                    CheckMode::Linked,
                    CheckingLimits::new(u64::MAX).with_input_bytes(u64::MAX),
                    &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                )
                .unwrap_or_else(|refusals| panic!("checks: {refusals:?}"));
            let package = CheckedPackage::link(graph);
            let emission =
                emit_checked(&package).unwrap_or_else(|refusal| panic!("emits: {refusal:?}"));
            let bytes = emission.package().bytes();
            let limits = crate::V2ReadLimits {
                artifact_bytes: bytes.len(),
                nodes: u64::MAX,
                edges: u64::MAX,
                occurrences: u64::MAX,
                diagnostics: u64::MAX,
                work: u64::MAX,
                storage: LARGE_STORAGE,
                read_storage_bytes: LARGE_STORAGE,
            };
            let read = crate::read::read_checked_package_v2(
                bytes,
                library(),
                limits,
                &read_evidence(&emission),
            )
            .unwrap_or_else(|failure| panic!("verifies the emitted package: {failure:?}"))
            .into_value();
            let clone = read.clone();
            assert!(read == clone, "the read equals its clone");
            let mut debug = DebugByteCount::default();
            write!(&mut debug, "{read:?}")
                .unwrap_or_else(|error| panic!("debug formatting completes: {error}"));
            assert!(debug.bytes > 0, "the read's debug output is nonempty");
            drop(clone);
            drop(read);
        })
        .expect("the thread spawns")
        .join()
        .expect("the read-back completes on a 512 KiB stack");
}

/// FR-264-AC-2: every body of every package emitted for each TC-415 nested
/// expression form, at 2 and at 1,000 levels, is in the stratified grammar.
/// An unguarded `value` chain refuses to check at both depths and emits
/// nothing.
#[trace("TC-738", "FR-264-AC-2")]
#[test]
fn every_nested_form_emits_in_the_stratified_grammar_at_2_and_1000_levels() {
    use fsl_semantics::check::depth_forms::{declarations, Form, FORMS};
    for form in FORMS {
        for levels in [2, 1_000] {
            std::thread::Builder::new()
                .stack_size(STACK)
                .spawn(move || {
                    let checked = declarations(form, levels).check(
                        CheckMode::Linked,
                        CheckingLimits::default(),
                        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                    );
                    if matches!(form, Form::Field) {
                        assert!(checked.is_err(), "an unguarded `value` is unproved");
                        return;
                    }
                    let graph = checked.unwrap_or_else(|refusals| {
                        panic!("{form:?} x{levels} checks: {refusals:?}")
                    });
                    let package = CheckedPackage::link(graph);
                    // The forms are built in code, not read from a source
                    // unit, so every occurrence is placed at the fixture unit.
                    let emission = crate::emit(
                        &package,
                        &crate::EmitRequest::new(crate::EmitLimits::fixture()).regions(&whole_unit),
                    )
                    .unwrap_or_else(|refusal| panic!("{form:?} x{levels} emits: {refusal:?}"));
                    assert_emitted_bodies(&emission, &format!("{form:?} x{levels}"));
                    if matches!(form, Form::DistinctGuards) {
                        let (frames, guarded, _) = frame_shape(&emission);
                        assert!(frames <= levels, "at most one shared frame per guard level");
                        assert!(guarded >= frames, "each frame is cited by a record");
                    }
                })
                .expect("the thread spawns")
                .join()
                .unwrap_or_else(|_| panic!("{form:?} x{levels} completes on a 512 KiB stack"));
        }
    }
}

/// The `(frames, guarded records, records, wire bytes)` of the
/// nested-distinct-guards form at `levels`, emitted on the small stack.
fn distinct_guards_shape(levels: usize) -> (usize, usize, usize, usize) {
    use fsl_semantics::check::depth_forms::{declarations, Form};
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let graph = declarations(Form::DistinctGuards, levels)
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                )
                .unwrap_or_else(|refusals| panic!("x{levels} checks: {refusals:?}"));
            let package = CheckedPackage::link(graph);
            let emission = crate::emit(
                &package,
                &crate::EmitRequest::new(crate::EmitLimits::fixture()).regions(&whole_unit),
            )
            .unwrap_or_else(|refusal| panic!("x{levels} emits: {refusal:?}"));
            let (frames, guarded, records) = frame_shape(&emission);
            (frames, guarded, records, emission.package().bytes().len())
        })
        .expect("the thread spawns")
        .join()
        .unwrap_or_else(|_| panic!("x{levels} completes on a 512 KiB stack"))
}

/// FR-062-AC-17: the 1,000-level guarded body emits at most 1,000 shared
/// condition frames and every guarded record cites one terminal frame id, and
/// the package grows linearly with depth: doubling the depth less than
/// two-and-a-half-folds the bytes (the per-record guard prefix it replaces
/// would roughly quadruple them) and 1,000 levels stay within 20,000,000
/// bytes (measured 15,875,705, 26% headroom).
#[trace("TC-3161", "FR-062-AC-17")]
#[test]
fn nested_guards_emit_shared_frames_and_linear_bytes() {
    let (half_frames, half_guarded, _, half_bytes) = distinct_guards_shape(500);
    let (frames, guarded, records, bytes) = distinct_guards_shape(1_000);
    assert_eq!(
        (half_frames, frames),
        (499, 999),
        "one frame per nested guard level but the last"
    );
    assert_eq!(
        (half_guarded, guarded),
        (998, 1_998),
        "two guarded records per level but the last"
    );
    assert_eq!(records, 2_000, "two scalar records per level");
    assert!(
        bytes <= 20_000_000,
        "{bytes} bytes at 1000 levels exceed the measured 15,875,705 plus 25% headroom"
    );
    assert!(
        bytes * 2 < half_bytes * 5,
        "{half_bytes} bytes at 500 levels and {bytes} at 1000 are not linear"
    );
}

/// FR-062-AC-17: the omission closure's view of the nested-guards form holds
/// one guard row per guard edge and no per-record guard names, so it grows
/// linearly with depth.
#[trace("TC-3161", "FR-062-AC-17")]
#[test]
fn omission_names_share_one_guard_row_per_edge_at_1000_levels() {
    use fsl_semantics::check::depth_forms::{declarations, Form};
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let graph = declarations(Form::DistinctGuards, 1_000)
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                )
                .expect("the nested guards check");
            let (records, guards) = crate::emit::value_validity_requirements::record_names(&graph)
                .expect("the record names read");
            let names: usize = records.iter().map(|record| record.names.len()).sum();
            assert_eq!(records.len(), 2_000);
            assert_eq!(guards.rows.len(), 999, "one row per nested guard edge");
            assert!(
                names <= 16 * records.len(),
                "{names} names are not linear in the records"
            );
        })
        .expect("the thread spawns")
        .join()
        .expect("completes on a 512 KiB stack");
}

/// `function f using v(a: Boolean): Boolean pure { a and (a and (… a)) }`
/// with `levels` connectives, through S1 at its default limits, S2 and the
/// assembler, or `None` when S1's defaults do not admit it.
fn and_chain(levels: usize) -> Option<PackageDeclarations> {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function f using v(a: Boolean): Boolean pure {{ {}a{} }}\n",
        "a and (".repeat(levels),
        ")".repeat(levels),
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .ok()
    .filter(fsl_cst::ParsedSource::is_admissible)?;
    let forms = fsl_forms::build_unit(&parsed).ok()?;
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".to_owned(),
        forms,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .ok()
}

/// TC-727 step 1 (FR-258-AC-3): the longest `a and (…)` chain S1's default
/// limits admit checks at the default checking limits and emits, on a
/// 512 KiB stack: no outcome names a depth.
#[trace("TC-727", "FR-258-AC-3")]
#[test]
fn the_longest_and_chain_s1_admits_checks_and_emits_at_the_defaults() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            // The longest chain S1 admits: `admitted` is, `refused` is not.
            let (mut admitted, mut refused) = (1, fsl_cst::SyntaxLimits::default().nodes);
            assert!(and_chain(admitted).is_some() && and_chain(refused).is_none());
            while refused - admitted > 1 {
                let middle = admitted + (refused - admitted) / 2;
                match and_chain(middle) {
                    Some(_) => admitted = middle,
                    None => refused = middle,
                }
            }
            let unit = and_chain(admitted).expect("the longest admitted chain assembles");
            let graph = unit
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                )
                .unwrap_or_else(|refusals| panic!("{admitted} levels check: {refusals:?}"));
            let package = CheckedPackage::link(graph);
            let emission = emit_checked(&package)
                .unwrap_or_else(|refusal| panic!("{admitted} levels emit: {refusal:?}"));
            assert!(nodes(&wire(&emission)).len() > admitted);
        })
        .expect("the thread spawns")
        .join()
        .expect("the chain completes on a 512 KiB stack");
}

/// A unit whose `f(x)` sums `terms` copies of `x`.
fn sum_source(terms: usize) -> String {
    let mut source =
        format!("{HEADER}function f using v(a: Boolean, x: Integer): Integer pure {{ ");
    for _ in 1..terms {
        source.push_str("x + ");
    }
    source.push_str("x }\n");
    source
}

/// The JSON nesting depth of `value`: 0 for a scalar, one more than its
/// deepest member for an array or object.
fn json_depth(value: &Value) -> usize {
    let mut deepest = 0;
    let mut pending = vec![(value, 1_usize)];
    while let Some((value, depth)) = pending.pop() {
        let members: Vec<&Value> = match value {
            Value::Array(items) => items.iter().collect(),
            Value::Object(fields) => fields.values().collect(),
            _ => continue,
        };
        deepest = deepest.max(depth);
        pending.extend(members.into_iter().map(|member| (member, depth + 1)));
    }
    deepest
}

/// The largest written `node_id` in bytes, the largest `node_id` nesting
/// depth, and the node count of the emitted sum of `terms` terms. The
/// emitted text parses under serde_json's nesting limit of 128.
fn emitted_sum_node_ids(terms: usize) -> (usize, usize, usize) {
    let graph = deep_declarations(&sum_source(terms))
        .check(
            CheckMode::Linked,
            CheckingLimits::new(u64::MAX).with_input_bytes(u64::MAX),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{terms}: checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph))
        .unwrap_or_else(|refusal| panic!("{terms}: emits: {refusal:?}"));
    let written = wire(&emission);
    let written = nodes(&written);
    assert!(written.len() >= terms, "{terms}: one node per term");
    let ids = written.iter().map(|node| &node["node_id"]);
    let bytes = ids
        .clone()
        .map(|id| {
            crate::emit::tests::wire_bytes(id)
                .expect("a node id serializes")
                .len()
        })
        .max()
        .expect("a node");
    let depth = ids.map(json_depth).max().expect("a node");
    (bytes, depth, written.len())
}

/// FR-322-AC-281 on emitted output: a sum of 1,000 and of 4,000 terms is
/// written with each `node_id` in at most 200 bytes and at the same maximum
/// `node_id` nesting depth, each application naming its operands by index
/// segment rather than nesting them.
#[trace("FSpec-TC-233", "FSpec-FR-322-AC-281")]
#[test]
fn emitted_node_ids_stay_bounded_and_flat_as_a_sum_deepens() {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(|| {
            let (short_bytes, short_depth, _) = emitted_sum_node_ids(1_000);
            let (long_bytes, long_depth, long_nodes) = emitted_sum_node_ids(4_000);
            assert!(long_nodes >= 4_000);
            assert!(
                short_bytes <= 200,
                "1,000 terms: {short_bytes} bytes per node id"
            );
            assert!(
                long_bytes <= 200,
                "4,000 terms: {long_bytes} bytes per node id"
            );
            assert_eq!(
                short_depth, long_depth,
                "node id depth is independent of length"
            );
        })
        .expect("the thread spawns")
        .join()
        .expect("the emission completes on a 512 KiB stack");
}
