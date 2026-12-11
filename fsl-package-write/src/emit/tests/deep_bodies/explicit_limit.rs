// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit-limit qualification uses actual source, checked bodies and native I2.

use super::*;
use filament_checked::node::{Arithmetic, NodeKind};
use filament_contract_model::{
    with_native_budget_observer, CheckedBodyLocationOrigin, CheckedKeyOrdinal,
    CheckedPackageReadLimits, CheckedPackageV2, CheckedPackageV2BudgetedReadResult,
    NativeBudgetEvent, NativeBudgetResource, NativeJoinBudget, NativeJoinLocusSource,
    PackageReadStage,
};
use filament_semantic_value::location::ExpressionLocation;
use std::cell::Cell;

const READ_STAGES: [(PackageReadStage, &str); 18] = [
    (PackageReadStage::Envelope, "envelope"),
    (PackageReadStage::Canonical, "canonical"),
    (PackageReadStage::WireDecode, "wire_decode"),
    (PackageReadStage::WireChecks, "wire_checks"),
    (PackageReadStage::NodeIndex, "node_index"),
    (PackageReadStage::Lock, "lock"),
    (PackageReadStage::ModelDocument, "model_document"),
    (PackageReadStage::Graph, "graph"),
    (PackageReadStage::SourceMap, "source_map"),
    (PackageReadStage::Equivalence, "equivalence"),
    (PackageReadStage::Extension, "extension"),
    (PackageReadStage::Capabilities, "capabilities"),
    (PackageReadStage::Diagnostics, "diagnostics"),
    (PackageReadStage::OperationEffects, "operation_effects"),
    (PackageReadStage::OperationBodies, "operation_bodies"),
    (PackageReadStage::CheckedTermData, "checked_term_data"),
    (PackageReadStage::TypeInvariantForms, "type_invariant_forms"),
    (PackageReadStage::Retained, "retained"),
];

thread_local! {
    static READ_STAGE_CHARGES: Cell<[u64; READ_STAGES.len()]> = const { Cell::new([0; READ_STAGES.len()]) };
}

/// The observer records admitted heap-storage requests without allocating.
fn observe_read_storage(event: NativeBudgetEvent) {
    if event.resource != NativeBudgetResource::ReadStorage || !event.admitted {
        return;
    }
    let Some(NativeJoinLocusSource::PackageRead(stage, _)) = event.locus.map(|locus| locus.source)
    else {
        return;
    };
    let index = stage as usize;
    READ_STAGE_CHARGES.with(|charges| {
        let mut current = charges.get();
        current[index] =
            current[index].saturating_add(u64::try_from(event.amount).unwrap_or(u64::MAX));
        charges.set(current);
    });
}

#[derive(Clone, Copy, Debug)]
enum Family {
    Sum,
    Lets,
}

fn source(family: Family, count: usize) -> String {
    let name = if matches!(family, Family::Sum) {
        "d"
    } else {
        "e"
    };
    let mut text = format!("{HEADER}function {name} using v(x: Integer): Integer pure {{ ");
    match family {
        Family::Sum => {
            text.push_str(&"x + ".repeat(count));
            text.push('x');
        }
        Family::Lets => {
            for level in 1..=count {
                let previous = if level == 1 {
                    "x".to_owned()
                } else {
                    format!("b{}", level - 1)
                };
                write!(&mut text, "let b{level} = {previous} + 1 in ").unwrap();
            }
            write!(&mut text, "b{count}").unwrap();
        }
    }
    text.push_str(" }\n");
    text
}

/// Fixed coefficients cover these two closed source families, not arbitrary FSL.
/// Each checked node has at most two children. Every emitted reference is a
/// flat key (fixed namespace/operation, a u64 ordinal, no nested operand key).
/// An 8 KiB allowance per checked/semantic node or operand edge covers 32
/// references of 256 bytes including field punctuation, type and location rows.
/// Authored identifier/source text, including JSON's at-most-sixfold escaping,
/// gets 128 bytes per source byte; fixed library/envelope records get 1 MiB.
/// The reader's fixed decoding/canonical/validation passes get 128 charges per
/// allowed wire byte; typed storage gets 16 bytes per allowed wire byte. The
/// 64 MiB constant covers the operation catalog and fixed setup in both meters.
/// The cursor visits fixed-width terms/references and delta entries; 1024 per
/// shape item covers setup, pending-vector growth, visits and path growth.
/// These coefficients are independent of count/depth and measured output.
#[derive(Debug)]
struct Ceilings {
    bytes: u64,
    read_work: u64,
    storage: u64,
    locations: u64,
    shape: u64,
}

fn ceilings(
    source_bytes: usize,
    body_nodes: usize,
    semantic_nodes: usize,
    edges: usize,
) -> Ceilings {
    let shape = u64::try_from(body_nodes + semantic_nodes + edges).unwrap();
    let bytes = (1 << 20) + 8192 * shape + 128 * u64::try_from(source_bytes).unwrap();
    Ceilings {
        bytes,
        read_work: (64 << 20) + 128 * bytes + 1024 * shape,
        storage: (64 << 20) + 16 * bytes,
        locations: (1 << 20) + 1024 * shape,
        shape,
    }
}

/// The family's source, checked and linked. Source-derived finite S1/S3
/// ceilings are fixed before checking, too.
fn checked_family(family: Family, count: usize) -> (String, CheckedPackage) {
    let text = source(family, count);
    let input = u64::try_from(text.len()).unwrap();
    let graph = deep_declarations(&text)
        .check(
            CheckMode::Linked,
            CheckingLimits::new(input * 64 + 1_000_000)
                .with_input_bytes(input * 64 + 1_000_000)
                .with_work_budget(input * 4096 + 64_000_000),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|errors| panic!("{family:?}: checking failed ({} refusals)", errors.len()));
    (text, CheckedPackage::link(graph))
}

/// Resident and high-water resident set size, printed at a named stage when
/// `QSL_2894_RSS` is set.
fn rss(family: Family, count: usize, stage: &str) {
    if std::env::var_os("QSL_2894_RSS").is_none() {
        return;
    }
    let status = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    let kib = |key: &str| {
        status
            .lines()
            .find_map(|line| line.strip_prefix(key))
            .map_or("?", |rest| rest.trim().trim_end_matches(" kB").trim())
            .to_owned()
    };
    eprintln!(
        "RSS family={family:?} count={count} stage={stage} vm_rss_kb={} vm_hwm_kb={}",
        kib("VmRSS:"),
        kib("VmHWM:")
    );
}

fn qualify(family: Family, count: usize, require_default_denial: bool) {
    let (text, package) = checked_family(family, count);
    let body = package
        .checked()
        .functions()
        .function_state(0)
        .unwrap()
        .body()
        .body();
    let mut pending = vec![body.root()];
    let mut terms = Vec::with_capacity(count);
    let mut edges = 0;
    let mut bindings = 0;
    let mut locals = 0;
    while let Some(node) = pending.pop() {
        let children = node.children();
        edges += children.len();
        match node.kind() {
            NodeKind::Arithmetic(Arithmetic::Add, ..) => terms.push(node),
            NodeKind::Let {
                slot,
                value,
                body: inner,
                ..
            } => {
                bindings += 1;
                assert_eq!(*slot, bindings, "each binding owns its next local slot");
                let value = node.at(*value);
                let NodeKind::Arithmetic(Arithmetic::Add, left, right) = value.kind() else {
                    panic!("let value must increment")
                };
                assert!(
                    matches!(node.at(*left).kind(), NodeKind::Local(previous) if *previous + 1 == *slot)
                );
                assert!(
                    matches!(node.at(*right).kind(), NodeKind::Literal(literal) if matches!(&literal.0, filament_exact::Value::Integer(value) if value == &filament_exact::Integer::from(1_i64)))
                );
                if bindings == count {
                    assert!(
                        matches!(node.at(*inner).kind(), NodeKind::Local(last) if last == slot),
                        "final body reads the last binder"
                    );
                }
            }
            NodeKind::Local(_) => locals += 1,
            NodeKind::Literal(_) => {}
            _ => panic!("{family:?}: unexpected checked node kind"),
        }
        pending.extend(children.into_iter().rev());
    }
    assert_eq!(
        terms.len(),
        count,
        "one checked addition per requested step"
    );
    assert_eq!(
        locals,
        count + 1,
        "all operands and final binder read remain"
    );
    assert_eq!(
        bindings,
        if matches!(family, Family::Lets) {
            count
        } else {
            0
        }
    );
    let limits = ceilings(
        text.len(),
        body.len(),
        package.checker_record().semantic_graph().nodes().count(),
        edges,
    );
    eprintln!(
        "PREDECLARED family={family:?} count={count} source_bytes={} body_nodes={} edges={edges} shape={} bytes={} read_work={} storage={} location_work={}",
        text.len(),
        body.len(),
        limits.shape,
        limits.bytes,
        limits.read_work,
        limits.storage,
        limits.locations
    );
    rss(family, count, "checked");
    let emission = crate::emit(
        &package,
        &crate::EmitRequest::new(crate::EmitLimits::new(limits.bytes)),
    )
    .unwrap_or_else(|failure| panic!("{family:?}: emission failed with code {:?}", failure.code()));
    let actual_bytes = emission.package().bytes().len();
    assert!(u64::try_from(actual_bytes).unwrap() <= limits.bytes);
    eprintln!("EMITTED family={family:?} bytes={actual_bytes}");
    rss(family, count, "emitted");
    if require_default_denial {
        const DEFAULT: u64 = 16_777_216;
        let failure = match crate::emit(
            &package,
            &crate::EmitRequest::new(crate::EmitLimits::new(DEFAULT)),
        ) {
            Err(failure) => failure,
            Ok(_) => panic!("{family:?}: published default unexpectedly emitted"),
        };
        let EmitRefusal::OutputLimit(limit) = failure else {
            panic!("{family:?}: expected OutputLimit")
        };
        assert_eq!(limit.setting(), fsl_foundation::Setting::EmitOutputBytes);
        assert_eq!(limit.configured_bound(), DEFAULT);
        assert_eq!(limit.actual(), u128::from(DEFAULT) + 1);
        eprintln!(
            "DEFAULT_DENIAL family={family:?} configured={DEFAULT} first_unpaid={}",
            limit.actual()
        );
    }
    let mut previous: Option<&ExpressionLocation> = None;
    for term in &terms {
        let location = term.location();
        // Prove the checker's full path by induction over shared persistent
        // ancestors, without expanding all checked paths. The cursor equality
        // after the read compares the entire current path.
        match family {
            Family::Sum => {
                if let Some(previous) = previous {
                    assert!(location.parent().unwrap().shares_chain_with(previous));
                    assert_eq!(location.last_index(), Some(0));
                } else {
                    assert_eq!(location.depth(), 0);
                }
            }
            Family::Lets => {
                let parent = location.parent().unwrap();
                assert_eq!(location.last_index(), Some(0));
                if let Some(previous) = previous {
                    assert_eq!(parent.last_index(), Some(1));
                    assert!(parent
                        .parent()
                        .unwrap()
                        .shares_chain_with(&previous.parent().unwrap()));
                } else {
                    assert_eq!(parent.depth(), 0);
                }
            }
        }
        previous = Some(location);
    }
    // Only the wire bytes and the evidence outlive the checked graph, its
    // terms and the emission, so the strict read below does not stack its
    // working set on them.
    let wire = emission.package().clone();
    let evidence = emission.evidence().clone();
    drop(terms);
    drop(emission);
    drop(package);
    rss(family, count, "released");
    let mut budget = NativeJoinBudget::new(limits.read_work, limits.storage)
        .with_read_storage_limit(limits.storage);
    let read_limits = CheckedPackageReadLimits {
        bytes: limits.bytes,
        nodes: limits.shape * 32 + 4096,
        edges: limits.shape * 64 + 4096,
        occurrences: limits.shape * 64 + 4096,
        diagnostics: limits.shape + 4096,
        work: limits.read_work,
    };
    rss(family, count, "before-read");
    let admitted =
        match CheckedPackageV2::read_with_budget(wire.bytes(), read_limits, &evidence, &mut budget)
        {
            CheckedPackageV2BudgetedReadResult::Admitted(package) => package,
            CheckedPackageV2BudgetedReadResult::Refused(refusal) => panic!(
                "{family:?}: strict read refused code={:?} cause={:?}",
                refusal.code, refusal.cause
            ),
            CheckedPackageV2BudgetedReadResult::Incomplete(failure) => {
                panic!("{family:?}: strict read incomplete {failure:?}")
            }
            CheckedPackageV2BudgetedReadResult::BudgetIncomplete(failure) => {
                panic!("{family:?}: strict read budget {failure:?}")
            }
            CheckedPackageV2BudgetedReadResult::Exhausted(failure) => {
                panic!("{family:?}: strict read exhausted {failure:?}")
            }
            CheckedPackageV2BudgetedReadResult::CatalogUnavailable(_) => {
                panic!("{family:?}: catalog unavailable")
            }
            CheckedPackageV2BudgetedReadResult::HostAllocationFailed(failure) => {
                panic!("{family:?}: host allocation failed {failure:?}")
            }
        };
    let charged = budget.consumed();
    let read_storage = budget.read_storage_consumed();
    assert!(charged.work <= limits.read_work && charged.storage <= limits.storage);
    assert!(read_storage <= limits.storage);
    let rows = &admitted.checked_term_data().unwrap().body_locations;
    assert_eq!(rows.len(), count);
    let entries: usize = rows.iter().map(|row| 1 + row.location.down.len()).sum();
    assert_eq!(
        entries,
        match family {
            Family::Sum => 2 * count - 1,
            Family::Lets => 3 * count - 1,
        }
    );
    let CheckedBodyLocationOrigin::FunctionBody {
        function,
        name,
        index,
    } = &rows[0].location.origin;
    assert_eq!(
        name.as_ref(),
        if matches!(family, Family::Sum) {
            "d"
        } else {
            "e"
        }
    );
    assert_eq!(*index, 0);
    rss(family, count, "read");
    let mut cursor = admitted.body_locations(function, limits.locations).unwrap();
    let mut expected = Vec::with_capacity(count);
    for visit in 0..count {
        match family {
            Family::Sum => {
                if visit > 0 {
                    expected.push(CheckedKeyOrdinal::Safe(0));
                }
            }
            Family::Lets => {
                if visit > 0 {
                    expected.pop();
                    expected.push(CheckedKeyOrdinal::Safe(1));
                }
                expected.push(CheckedKeyOrdinal::Safe(0));
            }
        }
        let view = cursor
            .next_location()
            .unwrap()
            .expect("one lent path per addition");
        assert!(
            view.path == expected,
            "{family:?}: whole checker path differs at visit {visit}"
        );
        assert_eq!(view.row.term_ordinal, 0);
        let (up, down): (u64, &[CheckedKeyOrdinal]) = match (family, visit) {
            (Family::Sum, 0) => (0, &[]),
            (Family::Sum, _) => (0, &[CheckedKeyOrdinal::Safe(0)]),
            (Family::Lets, 0) => (0, &[CheckedKeyOrdinal::Safe(0)]),
            (Family::Lets, _) => (1, &[CheckedKeyOrdinal::Safe(1), CheckedKeyOrdinal::Safe(0)]),
        };
        assert_eq!(view.row.location.up, up);
        assert_eq!(view.row.location.down, down);
    }
    assert!(cursor.next_location().unwrap().is_none());
    let location_work = cursor.work_consumed();
    assert!(location_work <= limits.locations);
    rss(family, count, "walked");
    eprintln!(
        "MEASURED family={family:?} count={count} bytes={actual_bytes} rows={} relative_entries={entries} strict_work={} strict_read_storage={read_storage} logical_storage={} location_work={location_work}",
        rows.len(),
        charged.work,
        charged.storage
    );
}

fn on_small_stack(count: usize, default_denial: bool) {
    // Each thread drops its source, graph, wire and admitted package before the
    // next family begins. There are never two complete deep artifacts resident.
    for family in [Family::Sum, Family::Lets] {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn(move || qualify(family, count, default_denial))
            .unwrap()
            .join()
            .unwrap_or_else(|_| panic!("{family:?}: qualification failed on 512 KiB stack"));
    }
}

#[trace("FR-531-AC-41", "TC-3133", "FSpec-FR-322-AC-510")]
#[test]
fn small_explicit_limit_families_check_actual_paths_and_relative_rows() {
    on_small_stack(8, false);
}

#[trace("FR-531-AC-41", "TC-3133")]
#[test]
fn row_preflight_names_the_first_unpaid_byte_and_legacy_whole_path_refuses() {
    let (_, package) = super::super::package_from_text(
        "function d using v(x: Integer): Integer pure { x + x + x }\n",
    );
    let failure = crate::emit(
        &package,
        &crate::EmitRequest::new(crate::EmitLimits::new(1)),
    )
    .expect_err("a row cannot fit in one byte");
    let EmitRefusal::OutputLimit(limit) = failure else {
        panic!("expected OutputLimit")
    };
    assert_eq!(limit.configured_bound(), 1);
    assert_eq!(
        limit.actual(),
        2,
        "preflight stops at the first unpaid byte"
    );
    let emitted = crate::emit(
        &package,
        &crate::EmitRequest::new(crate::EmitLimits::new(1 << 20)),
    )
    .unwrap();
    let mut wire: Value = serde_json::from_slice(emitted.package().bytes()).unwrap();
    let location = wire["checked_term_data"]["body_locations"][0]["location"]
        .as_object_mut()
        .unwrap();
    location.remove("up");
    location.remove("down");
    location.insert("path".to_owned(), json!([]));
    let bytes = super::super::wire_bytes(&wire).unwrap();
    let result = CheckedPackageV2::read_with_budget(
        &bytes,
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
        &mut NativeJoinBudget::new(100_000_000, 100_000_000).with_read_storage_limit(100_000_000),
    );
    let CheckedPackageV2BudgetedReadResult::Refused(refusal) = result else {
        panic!("legacy whole path must refuse")
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::MalformedWire
    );
    assert_eq!(
        refusal.loci[0].path.as_ref().unwrap().as_str(),
        "/checked_term_data/body_locations/0/location"
    );
}

/// The single explicit large qualification invocation; never select by module.
#[trace("FR-531-AC-41", "TC-3133", "FSpec-FR-322-AC-510")]
#[trace("TC-738", "FR-264-AC-8")]
#[test]
#[ignore = "QSL-2809: make explicit-limit-qualification runs the large 100,000-step wire/native qualification explicitly"]
fn two_100000_step_families_measure_complete_wire_and_native_work() {
    let _heavy = crate::heavy_test::heavy_test();
    on_small_stack(100_000, true);
}

/// Heap bytes per step of one emission of `family` at `count` steps, counted
/// on the emitting thread by the allocation counter: the live peak while
/// emitting, what the returned emission still holds, every byte allocated,
/// and the bytes written.
#[derive(Debug)]
struct EmitHeap {
    peak: u64,
    retained: u64,
    total: u64,
    wire: u64,
}

#[derive(Debug)]
struct ReadHeap {
    peak: u64,
    wire: u64,
    stage_charges: [u64; READ_STAGES.len()],
}

fn emit_heap(family: Family, count: usize) -> EmitHeap {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let (_, package) = checked_family(family, count);
            let mut emission = None;
            let info = allocation_counter::measure(|| {
                emission = Some(
                    crate::emit(
                        &package,
                        &crate::EmitRequest::new(crate::EmitLimits::new(1 << 32)),
                    )
                    .unwrap_or_else(|failure| {
                        panic!("{family:?}: emission failed with code {:?}", failure.code())
                    }),
                );
            });
            let wire = emission.expect("emitted").package().bytes().len();
            let steps = u64::try_from(count).unwrap();
            EmitHeap {
                peak: info.bytes_max / steps,
                retained: u64::try_from(info.bytes_current.max(0)).unwrap() / steps,
                total: info.bytes_total / steps,
                wire: u64::try_from(wire).unwrap() / steps,
            }
        })
        .unwrap()
        .join()
        .unwrap()
}

fn read_heap_while_fsl_objects_are_live(family: Family, count: usize) -> ReadHeap {
    std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let (text, package) = checked_family(family, count);
            let body = package
                .checked()
                .functions()
                .function_state(0)
                .unwrap()
                .body()
                .body();
            let mut pending = vec![body.root()];
            let mut body_nodes = 0;
            let mut edges = 0;
            while let Some(node) = pending.pop() {
                body_nodes += 1;
                let children = node.children();
                edges += children.len();
                pending.extend(children);
            }
            let limits = ceilings(
                text.len(),
                body_nodes,
                package.checker_record().semantic_graph().nodes().count(),
                edges,
            );
            let emission = crate::emit(
                &package,
                &crate::EmitRequest::new(crate::EmitLimits::new(limits.bytes)),
            )
            .unwrap_or_else(|failure| {
                panic!("{family:?}: emission failed with code {:?}", failure.code())
            });
            let wire = emission.package().clone();
            let evidence = emission.evidence().clone();
            let read_limits = CheckedPackageReadLimits {
                bytes: limits.bytes,
                nodes: limits.shape * 32 + 4096,
                edges: limits.shape * 64 + 4096,
                occurrences: limits.shape * 64 + 4096,
                diagnostics: limits.shape + 4096,
                work: limits.read_work,
            };
            let mut budget = NativeJoinBudget::new(limits.read_work, limits.storage)
                .with_read_storage_limit(limits.storage);
            let mut admitted = None;
            READ_STAGE_CHARGES.with(|charges| charges.set([0; READ_STAGES.len()]));
            let measured = allocation_counter::measure(|| {
                std::hint::black_box((&text, &package, &emission, &wire, &evidence));
                admitted = Some(with_native_budget_observer(observe_read_storage, || {
                    match CheckedPackageV2::read_with_budget(
                        wire.bytes(),
                        read_limits,
                        &evidence,
                        &mut budget,
                    ) {
                        CheckedPackageV2BudgetedReadResult::Admitted(package) => package,
                        other => panic!("{family:?}: strict read did not admit: {other:?}"),
                    }
                }));
            });
            let result = admitted.expect("strict read result is captured");
            assert_eq!(
                result.checked_term_data().unwrap().body_locations.len(),
                count,
                "strict read retains one location row per step"
            );
            ReadHeap {
                peak: measured.bytes_max / u64::try_from(count).unwrap(),
                wire: u64::try_from(wire.bytes().len()).unwrap() / u64::try_from(count).unwrap(),
                stage_charges: READ_STAGE_CHARGES.with(Cell::get),
            }
        })
        .unwrap()
        .join()
        .unwrap_or_else(|_| panic!("{family:?}: retained-object read failed"))
}

/// QSL-2894: emitting a deep chain holds a bounded heap per step, allocates
/// a bounded number of bytes per step, and returns an emission (which the
/// package remembers) that holds the bytes and the source map but not the
/// typed nodes. NFR-141-AC-29 fixes the per-step byte budgets below. The
/// allocation counter is thread-local, while native key destruction can be
/// drained by another thread through its shared drop queue. A fresh process
/// keeps concurrent library tests from changing this measurement's ownership.
#[trace("NFR-141-AC-29")]
#[test]
fn deep_chain_emission_heap_and_allocation_per_step_are_bounded() {
    const CHILD: &str = "QSL4145_EMIT_HEAP_CHILD";
    const TEST: &str = "emit::tests::deep_bodies::explicit_limit::deep_chain_emission_heap_and_allocation_per_step_are_bounded";
    const FINISHED: &str = "QSL4145_EMIT_HEAP_CHECKED_ALL_FOUR_ROWS";
    if std::env::var_os(CHILD).is_none() {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", TEST, "--nocapture", "--test-threads=4"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        eprint!("{stderr}");
        assert!(
            output.status.success(),
            "isolated emission heap control failed: {}\n{stdout}\n{stderr}",
            output.status
        );
        assert!(
            stdout.lines().any(|line| line == FINISHED),
            "isolated emission heap control did not check all four rows: {stdout}"
        );
        return;
    }
    // (family, live peak, retained, allocated) in bytes per step.
    for (family, peak, retained, total) in [
        (Family::Sum, 38_600, 7_900, 375_000),
        (Family::Lets, 69_800, 15_900, 640_000),
    ] {
        let single = emit_heap(family, 2_500);
        let double = emit_heap(family, 5_000);
        eprintln!("EMIT_HEAP family={family:?} count=2500 measured={single:?}");
        eprintln!("EMIT_HEAP family={family:?} count=5000 measured={double:?}");
        for measured in [&single, &double] {
            // A counter that saw nothing would pass every ceiling below.
            assert!(
                measured.peak > 0 && measured.total > 0 && measured.wire > 0,
                "{family:?}: the allocation counter observed the emission {measured:?}"
            );
            assert!(measured.peak <= peak, "{family:?}: live peak {measured:?}");
            assert!(
                measured.retained <= retained,
                "{family:?}: retained {measured:?}"
            );
            assert!(
                measured.total <= total,
                "{family:?}: allocated {measured:?}"
            );
            assert!(
                2 * measured.retained <= 5 * measured.wire,
                "{family:?}: the emission holds no more than the bytes and the source map {measured:?}"
            );
        }
        assert!(
            double.total * 10 <= single.total * 11,
            "{family:?}: allocation per step grows with the chain: {single:?} then {double:?}"
        );
    }
    println!("{FINISHED}");
}

#[trace("NFR-141-AC-28")]
#[test]
fn deep_chain_strict_read_heap_per_step_is_bounded_with_fsl_objects_live() {
    let cases = [
        (Family::Sum, 2_500),
        (Family::Sum, 5_000),
        (Family::Lets, 2_500),
        (Family::Lets, 5_000),
    ];
    let measurements = cases.map(|(family, count)| {
        (
            family,
            count,
            read_heap_while_fsl_objects_are_live(family, count),
        )
    });
    for (family, count, measured) in &measurements {
        eprintln!("READ_HEAP family={family:?} count={count} measured={measured:?}");
        for ((_, name), charged) in READ_STAGES.iter().zip(measured.stage_charges) {
            if charged > 0 {
                eprintln!(
                    "  stage={name} charged_per_step={}",
                    charged / u64::try_from(*count).unwrap()
                );
            }
        }
    }
    for (family, _count, measured) in measurements {
        assert!(
            measured.peak > 0 && measured.wire > 0,
            "{family:?}: the allocation counter observed the strict read {measured:?}"
        );
        assert!(
            measured.peak * 2 <= measured.wire * 15,
            "{family:?}: retained-object strict-read peak exceeds 7.5 wire bytes per step: {measured:?}"
        );
    }
}

/// Emitting a deep chain allocates a number of bytes per step that does not
/// grow with the chain: from 5,000 to 10,000 steps it rises by at most 10%,
/// which an index or walk over the nested operand ids that compares them down
/// the shared chain (quadratic in the depth) would exceed.
#[test]
fn deep_chain_emission_allocation_per_step_holds_from_5000_to_10000_steps() {
    for family in [Family::Sum, Family::Lets] {
        let single = emit_heap(family, 5_000);
        let double = emit_heap(family, 10_000);
        assert!(
            double.total * 10 <= single.total * 11,
            "{family:?}: allocation per step grows with the chain: {single:?} then {double:?}"
        );
    }
}
