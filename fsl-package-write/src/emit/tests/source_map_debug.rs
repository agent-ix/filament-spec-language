// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1358 (QSL-381): a source map read from indexed wire IDs formats for
//! debug in time and output linear in the graph. Independent wire IDs share
//! their resolved operand keys through the authoritative document graph.

use filament_semantic_value::checking::CheckMode;
use std::time::{Duration, Instant};

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::provenance::PackageSourceMap;

use super::*;
use crate::wire_id::WireGraph;
use filament_checked::node::{CheckedBody, NodeKind};
use filament_contract_model::CheckedNodePathSegment;

/// The key of the sum `x + x + ...` of `depth` additions: each key nests the
/// previous, every nested node one shared `Arc`.
fn chain(depth: u64) -> Vec<NodeKey> {
    let mut keys = vec![crate::emit::tests::node_key(
        "pkg",
        vec![PathSegment::Text("x".into())],
        0,
    )];
    for level in 0..depth {
        let next = crate::emit::tests::node_key(
            "pkg",
            vec![
                PathSegment::Text("add".into()),
                PathSegment::Node(keys[keys.len() - 1].clone()),
            ],
            level,
        );
        keys.push(next);
    }
    keys
}

fn map_of(keys: impl IntoIterator<Item = NodeKey>) -> PackageSourceMap {
    let source = fsl_foundation::source::provenance::RawSourceRef::new("a", "unit").unwrap();
    PackageSourceMap::from_entries(keys.into_iter().enumerate().map(|(at, key)| {
        let region = SourceRegion::new(source.clone(), at as u64, at as u64 + 1).unwrap();
        (
            OccurrenceKey::new(key, {
                let (b, s) = crate::emit::tests::execution();
                filament_exact::Origin::construct(
                    {
                        let (b, s) = crate::emit::tests::execution();
                        filament_exact::Role::construct(String::from("expression"), &b, &s)
                            .expect("a role")
                    },
                    0,
                    &b,
                    &s,
                )
                .expect("an origin")
            }),
            vec![region],
        )
    }))
    .unwrap()
}

/// The fastest of three runs of `map`'s debug formatting.
fn debug_time(map: &impl std::fmt::Debug) -> (Duration, usize) {
    let mut best = Duration::MAX;
    let mut bytes = 0;
    for _ in 0..3 {
        let start = Instant::now();
        bytes = format!("{map:?}").len();
        best = best.min(start.elapsed());
    }
    (best, bytes)
}

/// Independently allocated flat IDs resolve through one graph, keeping the
/// same output and formatting time as the original shared chain.
/// Provenance: QSL-1358, QSL-381; component scaling regression.
#[test]
fn a_read_source_map_formats_in_linear_time_though_the_wire_ids_share_nothing() {
    let (bounds, storage) = crate::emit::tests::execution();
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            for depth in [500, 1_000, 2_000] {
                let shared = chain(depth);
                let wire: Vec<CheckedNodeId> = shared
                    .iter()
                    .enumerate()
                    .map(|(at, key)| CheckedNodeId {
                        package: key.package().into(),
                        path: key
                            .view()
                            .path()
                            .map(|segment| match segment {
                                filament_exact::PathSegmentView::Text(text) => {
                                    CheckedNodePathSegment::Name(text.into())
                                }
                                filament_exact::PathSegmentView::Node(_) => {
                                    CheckedNodePathSegment::Index((at - 1) as u64)
                                }
                            })
                            .collect(),
                        ordinal: key.ordinal(),
                    })
                    .collect();
                let graph = WireGraph::new(&wire, &bounds, &storage).unwrap();
                let read: Vec<_> = wire.iter().map(|id| graph.key(id, &bounds, &storage).unwrap()).collect();
                assert_eq!(read, shared, "the read keys are the keys the ids name");
                let (shared_time, shared_bytes) = debug_time(&map_of(shared));
                let (read_time, read_bytes) = debug_time(&map_of(read));
                eprintln!("depth {depth}: shared {shared_time:?}, graph-read {read_time:?}, output {read_bytes} bytes");
                assert_eq!(
                    read_bytes, shared_bytes,
                    "depth {depth}: same complete output"
                );
                assert!(
                    read_time < shared_time * 20 + Duration::from_millis(20),
                    "depth {depth}: graph-read keys {read_time:?} against shared {shared_time:?}"
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Counts complete debug output without retaining its bytes.
struct ByteCount(usize);

impl std::fmt::Write for ByteCount {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        self.0 += text.len();
        Ok(())
    }
}

/// The checked package's debug output (its graph's occurrence map,
/// requirement map, semantic graph and every other node-keyed field) grows
/// linearly with the depth of a sum, not with its square.
#[test]
fn the_checked_package_debug_output_grows_linearly_with_depth() {
    use fsl_semantics::check::depth_forms::{declarations, Form};
    use std::fmt::Write;
    std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let sizes: Vec<usize> = [100, 200, 400]
                .into_iter()
                .map(|levels| {
                    let graph = declarations(Form::Add, levels)
                        .check(
                            CheckMode::Linked,
                            CheckingLimits::default(),
                            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                        )
                        .unwrap_or_else(|refusals| panic!("checks: {refusals:?}"));
                    let package = CheckedPackage::link(graph);
                    let mut count = ByteCount(0);
                    write!(&mut count, "{package:?}").unwrap();
                    count.0
                })
                .collect();
            for pair in sizes.windows(2) {
                assert!(
                    pair[1] < pair[0] * 5 / 2,
                    "each doubling of the depth at most doubles the output: {sizes:?}"
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A real source-backed package, including spans for its later emission.
fn source_package_for_debug(body: &str) -> CheckedPackage {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function f using v(a: Boolean, x: Integer): Integer pure {{ {body} }}\n"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the source parses");
    assert!(parsed.is_admissible(), "the source is admissible");
    let forms = fsl_forms::build_unit(&parsed).unwrap();
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".into(),
        forms,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .unwrap();
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// Each doubling of the depth at most doubles `sizes`, with slack: a
/// quadratic Debug quadruples and fails.
fn assert_linear(what: &str, sizes: &[usize]) {
    for pair in sizes.windows(2) {
        assert!(pair[1] < pair[0] * 5 / 2, "{what} Debug sizes: {sizes:?}");
    }
}

/// The package's Debug is the same text before and after the writer records
/// its emission: writer state is the writer's own (QSL-4432) and never part
/// of the package's output.
fn assert_writer_state_absent(before: &str, after: &str) {
    assert!(
        before == after,
        "package Debug must not show writer state: {} bytes before emission, {} after",
        before.len(),
        after.len()
    );
}

/// Indexed I2 output stays linear before the full FR-264 acceptance case is
/// attempted. The package's own Debug is unchanged by emission, since the
/// retained emission is writer state (QSL-4432); the retained emission is
/// measured at its owner, the writer's `remembered_emission`.
/// Provenance: QSL-1358, QSL-381, QSL-4619; component scaling regression.
#[test]
fn the_indexed_v2_read_debug_output_grows_linearly_with_depth() {
    use std::fmt::Write;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let sizes: Vec<(usize, usize, usize)> = [100, 200, 400]
                .into_iter()
                .map(|levels| {
                    let package = source_package_for_debug(&format!("x{}", " + x".repeat(levels)));
                    let before = format!("{package:?}");
                    let emission = emit_checked(&package).unwrap();
                    let started = Instant::now();
                    let after = format!("{package:?}");
                    let package_time = started.elapsed();
                    assert_writer_state_absent(&before, &after);
                    let retained = crate::remembered_emission(&package)
                        .expect("the writer retains the package's emission");
                    assert_eq!(
                        retained.package().bytes(),
                        emission.package().bytes(),
                        "the writer retains the emission it returned"
                    );
                    let mut retained_bytes = ByteCount(0);
                    let started = Instant::now();
                    write!(&mut retained_bytes, "{retained:?}").unwrap();
                    let retained_time = started.elapsed();
                    let read = crate::read::read_checked_package_v2(
                        emission.package().bytes(),
                        library(),
                        V2ReadLimits::fixture(),
                        &read_evidence(&emission),
                    )
                    .unwrap_or_else(|failure| panic!("admitted: {failure:?}"))
                    .into_value();
                    let mut count = ByteCount(0);
                    let started = Instant::now();
                    write!(&mut count, "{read:?}").unwrap();
                    eprintln!(
                        "depth {levels}: emitted-package Debug {package_time:?}, \
                         retained-emission Debug {retained_time:?}, I2 Debug {:?}",
                        started.elapsed()
                    );
                    (after.len(), retained_bytes.0, count.0)
                })
                .collect();
            eprintln!(
                "Debug bytes at depths 100/200/400 (package, retained emission, I2): {sizes:?}"
            );
            let column = |at: fn(&(usize, usize, usize)) -> usize| -> Vec<usize> {
                sizes.iter().map(at).collect()
            };
            assert_linear("package", &column(|size| size.0));
            assert_linear("retained-emission", &column(|size| size.1));
            assert_linear("indexed I2", &column(|size| size.2));
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Adverse control for the test above: a package Debug that leaks the
/// writer's retained emission, and a Debug that grows quadratically, each
/// fail its assertion.
/// Provenance: QSL-4619.
#[test]
fn the_package_debug_checks_refuse_a_writer_state_leak_and_quadratic_growth() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            /// The package's Debug followed by the writer's retained emission,
            /// as the pre-QSL-4432 `RetainedEmission` field printed it.
            struct Leaking<'a>(&'a CheckedPackage);
            impl std::fmt::Debug for Leaking<'_> {
                fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    write!(f, "{:?}", self.0)?;
                    match crate::remembered_emission(self.0) {
                        Some(emission) => write!(f, " Remembered({emission:?})"),
                        None => write!(f, " Remembered(<none>)"),
                    }
                }
            }
            let package = source_package_for_debug("x + x + x");
            let before = format!("{:?}", Leaking(&package));
            emit_checked(&package).unwrap();
            let after = format!("{:?}", Leaking(&package));
            let leak = std::panic::catch_unwind(|| assert_writer_state_absent(&before, &after));
            assert!(leak.is_err(), "a leaked retained emission must fail");

            let quadratic: Vec<usize> = [100, 200, 400].map(|depth| depth * depth).to_vec();
            let linear: Vec<usize> = [100, 200, 400].map(|depth| 2_000 * depth + 31).to_vec();
            assert_linear("linear", &linear);
            let grows = std::panic::catch_unwind(|| assert_linear("quadratic", &quadratic));
            assert!(grows.is_err(), "a quadratic Debug must fail");
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Canonical NodeKind children remain arena IDs when the checked body is
/// formatted on its own, outside the package's node-table scope.
/// Provenance: QSL-1358, QSL-381; canonical vocabulary integration regression.
#[test]
fn canonical_standalone_checked_body_debug_grows_linearly_with_depth() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            for label in ["sum", "else if", "let"] {
                let mut sizes = Vec::new();
                for depth in [100, 200, 400] {
                    let expression = match label {
                        "sum" => format!("x{}", " + x".repeat(depth)),
                        "else if" => format!("{}x", "if a then x else ".repeat(depth)),
                        _ => format!(
                            "{}x",
                            (0..depth)
                                .map(|at| format!("let b{at} = x in "))
                                .collect::<String>()
                        ),
                    };
                    let package = source_package_for_debug(&expression);
                    let body = package
                        .checked()
                        .functions()
                        .function_state(0)
                        .unwrap()
                        .body()
                        .body();
                    let started = Instant::now();
                    let text = format!("{body:?}");
                    eprintln!(
                        "standalone {label} depth {depth}: {} bytes, {:?}",
                        text.len(),
                        started.elapsed()
                    );
                    assert!(text.starts_with("CheckedBody { nodes: ["));
                    assert!(text.ends_with("] }"));
                    assert_eq!(
                        text.matches("Node { kind: ").count(),
                        body.len(),
                        "{label}: every arena node is complete"
                    );
                    sizes.push(text.len());
                }
                for pair in sizes.windows(2) {
                    assert!(
                        pair[1] < pair[0] * 5 / 2,
                        "{label}: standalone body sizes {sizes:?}"
                    );
                }
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Repeated field reads print the complete canonical declaration identity
/// once per arena field node; the declared key itself has no expression tree.
/// Provenance: QSL-1358, QSL-381; canonical RecordField integration regression.
#[test]
fn canonical_record_field_debug_keeps_complete_keys_as_the_body_grows() {
    use fsl_semantics::check::depth_forms::{name_expr, types};
    let mut sizes = Vec::new();
    for depth in [100, 200, 400] {
        let field = || Expression::field(name_expr("n"), "v");
        let mut expression = field();
        for _ in 0..depth {
            expression = Expression::binary(BinaryOperator::And, field(), expression);
        }
        let span = fsl_foundation::Span { start: 0, end: 0 };
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types();
        declarations.functions = vec![FunctionDeclaration::new(
            "f",
            vec![("n".into(), TypeForm::name("N", span))],
            TypeForm::builtin(BuiltinType::Boolean, span),
            None,
            expression,
        )];
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("checks: {refusals:?}"));
        let body = graph
            .checked()
            .functions()
            .function_state(0)
            .unwrap()
            .body()
            .body();
        let started = Instant::now();
        let text = format!("{body:?}");
        eprintln!(
            "canonical field depth {depth}: {} bytes, {:?}",
            text.len(),
            started.elapsed()
        );
        assert_eq!(text.matches("Node { kind: ").count(), body.len());
        assert_eq!(
            text.matches("RecordField { declaration: ").count(),
            depth + 1,
            "each field node prints its declared identity"
        );
        // Outside the kernel's own tests a key's `Debug` names only its
        // shape, so the complete identity is read through the kernel's
        // bounded debug spelling of each field node's declaration.
        let (bounds, storage) = crate::emit::tests::execution();
        let complete = (0..body.len())
            .filter_map(|index| match body.node(CheckedBody::id_at(index)).kind() {
                NodeKind::Field { field, .. } => Some(field),
                _ => None,
            })
            .filter(|field| {
                field.name() == "v"
                    && field
                        .declaration()
                        .to_debug_text(&bounds, &storage)
                        .expect("the roomy test limits stop nothing")
                        .as_str()
                        == "NodeKey(fixture:[\"N\",]:0)"
            })
            .count();
        assert_eq!(
            complete,
            depth + 1,
            "each field retains its complete declared identity"
        );
        sizes.push(text.len());
    }
    for pair in sizes.windows(2) {
        assert!(
            pair[1] < pair[0] * 5 / 2,
            "canonical field body sizes {sizes:?}"
        );
    }
}
