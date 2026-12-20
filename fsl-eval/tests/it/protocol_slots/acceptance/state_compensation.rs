// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-520: the state and compensation expression slots filament-protocol's
//! compensation engine relied on, evaluated through
//! `CheckedPackageEvaluation::evaluate_protocol_slot` over TC-1070's
//! `Refund` and `Partial` templates.

use super::*;
use crate::support::route;
use crate::RouteCopy as _;

use ix_trace_rs::implements;

#[implements("FR-520-AC-10")]
fn is_workspace_source_file(path: &std::path::Path, workspace_root: &std::path::Path) -> bool {
    path.extension().is_some_and(|ext| ext == "rs")
        && path.strip_prefix(workspace_root).is_ok_and(|relative| {
            relative
                .components()
                .any(|component| component.as_os_str() == "src")
        })
}

/// Whether `text` names the item `ident` itself: an occurrence not joined to a
/// longer identifier, so `PopulationStateView` does not name `StateView`.
fn names_identifier(text: &str, ident: &str) -> bool {
    let is_ident = |c: char| c == '_' || c.is_alphanumeric();
    text.match_indices(ident).any(|(start, _)| {
        let before = text[..start].chars().next_back();
        let after = text[start + ident.len()..].chars().next();
        !before.is_some_and(is_ident) && !after.is_some_and(is_ident)
    })
}

fn run(
    package: &CheckedPackage,
    owner: &str,
    member: &str,
    index: Option<usize>,
    values: Vec<(&str, Value)>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<ProtocolSlotEvaluation, CallFailure> {
    package.evaluate_protocol_slot(
        &slot(package, "Refunds", owner, member, index),
        &supply(package, "Refunds", values, None),
        ctx,
    )
}

fn boolean(result: ProtocolSlotEvaluation) -> bool {
    match completed(result) {
        Value::Boolean(value) => value,
        other => panic!("a relation slot completes with a Boolean: {other:?}"),
    }
}

fn recovery(package: &CheckedPackage, total: i64, target: i64, activated: bool) -> bool {
    boolean(
        run(
            package,
            "Refund",
            "recovery.predicate",
            None,
            vec![
                ("recovered", receipt(package, total)),
                ("target", int(target)),
                ("activated", Value::Boolean(activated)),
            ],
            &mut route::root(&route::bounds()),
        )
        .expect("the recovery slot admits its supply"),
    )
}

fn retry(package: &CheckedPackage, first: i64, second: i64) -> Vec<(&'static str, Value)> {
    vec![
        ("earlier", attempt(package, first)),
        ("later", attempt(package, second)),
        ("target", int(5)),
        ("activated", Value::Boolean(false)),
    ]
}

#[test]
#[trace("FR-520-AC-1", "FR-390-AC-9", "FR-390-AC-10", "TC-1315")]
fn every_outcome_row_has_its_successor_outcome() {
    let package = fixture();
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    for (ready, expected) in [(false, true), (true, false)] {
        let guard = run(
            &package,
            "Refund",
            "trigger.guard",
            None,
            vec![("trigger", flag(&package, ready)), ("target", int(5))],
            &mut meter,
        )
        .expect("the guard admits its supply");
        assert_eq!(boolean(guard), expected, "trigger.guard for ready={ready}");
    }
    for (first, second, expected) in [(0, 1, true), (3, 1, false)] {
        let result = run(
            &package,
            "Refund",
            "retry.relation",
            None,
            retry(&package, first, second),
            &mut meter,
        )
        .expect("the relation admits its supply");
        assert_eq!(boolean(result), expected, "retry.relation {first} {second}");
    }
    assert!(recovery(&package, 5, 5, false), "recovery.predicate true");
    assert!(!recovery(&package, 9, 5, false), "recovery.predicate false");

    let unavailable = run(
        &package,
        "Refund",
        "trigger.guard",
        None,
        Vec::new(),
        &mut meter,
    );
    assert!(
        matches!(unavailable, Err(CallFailure::Admission(_))),
        "a binder the slot reads but the supply omits is refused at admission: {unavailable:?}"
    );

    let halted = package
        .evaluate_protocol_slot(
            &slot(&package, "Refunds", "Refund", "trigger.guard", None),
            &ProtocolSupply {
                binders: vec![
                    (
                        binder(&package, "Refunds", "trigger"),
                        SuppliedValue::Unavailable(CatalogCode::new(
                            "unavailable_observation",
                            "missing-required-artifact",
                        ))
                        .into(),
                    ),
                    (
                        binder(&package, "Refunds", "target"),
                        protocol_value(SuppliedValue::Value(int(5))),
                    ),
                ],
                observation: None,
            },
            &mut meter,
        )
        .expect("an unavailable binder is a slot outcome");
    let ProtocolSlotEvaluation::Unavailable { location, .. } = halted else {
        panic!("an unavailable binder halts the slot: {halted:?}");
    };
    let location = location.expect("an in-process checked read is located");
    assert_eq!(
        format!("{:?}", location.origin),
        "TypeDeclaration { name: \"protocol Refunds compensate Refund trigger-guard 0\" }",
        "the halt names the read inside the trigger guard's own body"
    );

    let wrong_type = run(
        &package,
        "Refund",
        "trigger.guard",
        None,
        vec![("trigger", int(1)), ("target", int(5))],
        &mut route::root(&route::bounds()),
    );
    let again = run(
        &package,
        "Refund",
        "trigger.guard",
        None,
        vec![("trigger", int(1)), ("target", int(5))],
        &mut route::root(&route::bounds()),
    );
    assert!(
        matches!(wrong_type, Err(CallFailure::Admission(_))),
        "{wrong_type:?}"
    );
    assert!(matches!(again, Err(CallFailure::Admission(_))), "{again:?}");

    let cancelled = route::cancelled(filament_exact::CancelCause::Requested);
    let result = run(
        &package,
        "Refund",
        "retry.relation",
        None,
        retry(&package, 0, 1),
        &mut route::root(&cancelled),
    )
    .expect("a stopped slot is an outcome, not an admission failure");
    assert_cancelled(result, filament_exact::CancelCause::Requested);
}

#[test]
#[trace("FR-520-AC-2", "TC-1315")]
fn registration_capture_is_a_pure_function_of_its_supply() {
    let package = fixture();
    let capture = |total: i64| {
        let meter_bounds = route::bounds();
        let mut meter = route::root(&meter_bounds);
        let value = completed(
            run(
                &package,
                "Refund",
                "registration_captures",
                Some(0),
                vec![("forward", receipt(&package, total))],
                &mut meter,
            )
            .expect("the capture admits its supply"),
        );
        (value, meter)
    };
    let (first, first_meter) = capture(10);
    let (second, second_meter) = capture(10);
    assert_value_eq!(first, int(10));
    assert_value_eq!(second, int(10));
    assert_eq!(
        first_meter, second_meter,
        "equal supply gives equal charges"
    );

    // The later calls read the captured 10 even though the record says 12.
    let (recorded, _) = capture(12);
    assert_value_eq!(recorded, int(12));
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let retried = run(
        &package,
        "Refund",
        "retry.relation",
        None,
        vec![
            ("earlier", attempt(&package, 0)),
            ("later", attempt(&package, 1)),
            ("target", first.route_copy()),
            ("activated", Value::Boolean(false)),
        ],
        &mut meter,
    )
    .expect("retry admits the captured value");
    assert!(boolean(retried));
    assert!(recovery(&package, 10, 10, false));
    assert!(!recovery(&package, 12, 10, false));
}

#[test]
#[trace("FR-520-AC-5", "TC-1315")]
fn recovery_requires_the_exact_relation_target_and_achieved_state() {
    let package = fixture();
    assert!(
        recovery(&package, 10, 10, false),
        "the exact triple recovers"
    );
    assert!(
        !recovery(&package, 10, 11, false),
        "a target of 11 does not"
    );
    assert!(
        !recovery(&package, 9, 10, false),
        "another achieved state does not"
    );
    assert!(
        !recovery(&package, 10, 10, true),
        "an activated compensation does not"
    );
    // Another template with the same target and achieved state is its own slot.
    let partial = boolean(
        run(
            &package,
            "Partial",
            "recovery.predicate",
            None,
            vec![
                ("partialRecovered", receipt(&package, 10)),
                ("partialTarget", int(11)),
                ("partialActivated", Value::Boolean(false)),
            ],
            &mut route::root(&route::bounds()),
        )
        .expect("the Partial slot admits its supply"),
    );
    assert!(!partial, "Partial reads its own captured target");
    // An operation record with no matching recovered value is not a success.
    let refused = run(
        &package,
        "Refund",
        "recovery.predicate",
        None,
        vec![("target", int(10))],
        &mut route::root(&route::bounds()),
    );
    assert!(
        matches!(refused, Err(CallFailure::Admission(_))),
        "a call without the achieved state is refused at admission: {refused:?}"
    );
}

#[test]
#[trace("FR-520-AC-6", "TC-1315")]
fn missing_or_unavailable_recovery_evidence_is_never_true() {
    let package = fixture();
    for omitted in ["recovered", "target", "activated"] {
        let values: Vec<(&str, Value)> = [
            ("recovered", receipt(&package, 10)),
            ("target", int(10)),
            ("activated", Value::Boolean(false)),
        ]
        .into_iter()
        .filter(|(name, _)| *name != omitted)
        .collect();
        let result = run(
            &package,
            "Refund",
            "recovery.predicate",
            None,
            values,
            &mut route::root(&route::bounds()),
        );
        assert!(
            matches!(result, Err(CallFailure::Admission(_))),
            "omitting {omitted} is an admission failure: {result:?}"
        );
    }
    let unavailable = package
        .evaluate_protocol_slot(
            &slot(&package, "Refunds", "Refund", "recovery.predicate", None),
            &ProtocolSupply {
                binders: vec![
                    (
                        binder(&package, "Refunds", "recovered"),
                        SuppliedValue::Unavailable(CatalogCode::new(
                            "unavailable_observation",
                            "missing-required-artifact",
                        ))
                        .into(),
                    ),
                    (
                        binder(&package, "Refunds", "target"),
                        protocol_value(SuppliedValue::Value(int(10))),
                    ),
                    (
                        binder(&package, "Refunds", "activated"),
                        protocol_value(SuppliedValue::Value(Value::Boolean(false))),
                    ),
                ],
                observation: None,
            },
            &mut route::root(&route::bounds()),
        )
        .expect("an unavailable binder is a slot outcome");
    assert!(
        matches!(unavailable, ProtocolSlotEvaluation::Unavailable { .. }),
        "{unavailable:?}"
    );
}

#[test]
#[trace("FR-520-AC-7", "FR-390-AC-9", "FR-390-AC-10", "TC-1315")]
fn three_slot_calls_on_one_context_equal_three_on_fresh_contexts() {
    let package = fixture();
    let calls: [fn(
        &CheckedPackage,
        &mut fsl_eval::context::EvalContext<'_>,
    ) -> ProtocolSlotEvaluation; 3] = [
        |package, ctx| {
            run(
                package,
                "Refund",
                "registration_captures",
                Some(0),
                vec![("forward", receipt(package, 5))],
                ctx,
            )
            .expect("capture")
        },
        |package, ctx| {
            run(
                package,
                "Refund",
                "retry.relation",
                None,
                retry(package, 0, 1),
                ctx,
            )
            .expect("retry")
        },
        |package, ctx| {
            run(
                package,
                "Refund",
                "recovery.predicate",
                None,
                vec![
                    ("recovered", receipt(package, 5)),
                    ("target", int(5)),
                    ("activated", Value::Boolean(false)),
                ],
                ctx,
            )
            .expect("recovery")
        },
    ];
    let shared_bounds = route::bounds();
    let mut shared = route::root(&shared_bounds);
    for call in calls {
        let on_shared = completed(call(&package, &mut shared));
        let on_fresh = completed(call(&package, &mut route::root(&route::bounds())));
        assert_value_eq!(on_shared, on_fresh);
    }
}

#[test]
#[trace("FR-520-AC-8", "TC-1315")]
fn the_evaluation_crates_depend_on_no_io_crate() {
    let cargo = std::env::var("CARGO").expect("cargo sets CARGO for tests");
    let output = std::process::Command::new(cargo)
        .args([
            "tree",
            "--locked",
            "--offline",
            "-e",
            "normal",
            "--prefix",
            "none",
            "-p",
            "fsl-eval",
            "-p",
            "fsl-package",
        ])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .expect("cargo tree runs");
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let tree = String::from_utf8(output.stdout).expect("utf-8 tree");
    for name in [
        "tokio", "reqwest", "hyper", "sqlx", "rusqlite", "postgres", "mio", "socket2", "openssl",
        "rustls",
    ] {
        assert!(
            !tree
                .lines()
                .any(|line| line.split(' ').next() == Some(name)),
            "{name} is in the evaluation dependency tree"
        );
    }
}

#[test]
#[trace("FR-520-AC-10", "TC-1315")]
fn the_retired_state_module_and_its_exports_do_not_exist() {
    // Other modules declare their own `evaluate_v2` (temporal result
    // authentication) and `ACCOUNTING_VERSION` (composed binding work); the
    // retired items are the ones of the deleted `state` module.
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .canonicalize()
        .expect("workspace root resolves");
    assert!(!root.join("src/state.rs").exists() && !root.join("src/state").exists());
    let lib = std::fs::read_to_string(root.join("src/lib.rs")).expect("lib.rs reads");
    assert!(
        !lib.contains("mod state;"),
        "the root crate declares no state module"
    );
    let nested_checkout = tempfile::tempdir().expect("checkout path fixture");
    let nested_root = nested_checkout.path().join("src/checkout");
    let nested_test = nested_root.join("tests/it/model.rs");
    std::fs::create_dir_all(nested_test.parent().expect("test parent exists"))
        .expect("fixture directories create");
    std::fs::write(&nested_test, "// test outside crate source\n").expect("fixture source writes");
    assert!(
        nested_test
            .components()
            .any(|component| component.as_os_str() == "src"),
        "the fixture path has an outer src component"
    );
    assert!(
        !is_workspace_source_file(&nested_test, &nested_root),
        "a test path outside the workspace's src directories is not scanned"
    );
    assert!(names_identifier(
        "use crate::state::StateView;",
        "StateView"
    ));
    assert!(names_identifier(
        "fn f(view: StateView<'_>) {}",
        "StateView"
    ));
    assert!(!names_identifier("PopulationStateView<'a>", "StateView"));
    let git_files = std::process::Command::new("git")
        .args(["ls-files", "-z", "--", "*.rs"])
        .current_dir(&root)
        .output()
        .expect("git ls-files runs");
    assert!(
        git_files.status.success(),
        "{}",
        String::from_utf8_lossy(&git_files.stderr)
    );
    let files = String::from_utf8(git_files.stdout).expect("tracked paths are utf-8");
    let mut scanned = 0_usize;
    for relative in files.split('\0').filter(|path| !path.is_empty()) {
        let path = root.join(relative);
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if is_workspace_source_file(&path, &root) && name != "state_compensation.rs" {
            let text = std::fs::read_to_string(&path).expect("source reads");
            scanned += 1;
            for retired in ["StateView", "EvaluationReport"] {
                assert!(
                    !names_identifier(&text, retired),
                    "{} names {retired}",
                    path.display()
                );
            }
            for path_form in ["state::evaluate_v2", "state::ACCOUNTING_VERSION"] {
                assert!(
                    !text.contains(path_form),
                    "{} names {path_form}",
                    path.display()
                );
            }
        }
    }
    assert!(
        scanned > 50,
        "the scan covered the workspace sources: {scanned}"
    );
}

fn doc_blocks(text: &str) -> Vec<(String, String)> {
    let mut blocks = Vec::new();
    let mut open: Option<(String, String)> = None;
    for line in text.lines() {
        let Some(doc) = line.trim_start().strip_prefix("///") else {
            continue;
        };
        let doc = doc.trim();
        match (&mut open, doc.strip_prefix("```")) {
            (None, Some(info)) => open = Some((info.to_owned(), String::new())),
            (Some(_), Some(_)) => blocks.extend(open.take()),
            (Some((_, body)), None) => {
                body.push_str(doc);
                body.push('\n');
            }
            (None, None) => {}
        }
    }
    blocks
}

#[test]
#[trace("FR-520-AC-12", "TC-1315")]
fn no_boolean_coercion_is_pinned_by_compile_fail_doctests_with_a_compiling_control() {
    // Stable rustdoc does not enforce the error code in `compile_fail,EXXXX`, so
    // this test pins that the doctests exist with the intended code and body;
    // the doctests themselves pin only that each coercion fails to compile.
    let path = format!(
        "{}/src/value/expression/protocol_slot.rs",
        env!("CARGO_MANIFEST_DIR")
    );
    let blocks = doc_blocks(&std::fs::read_to_string(&path).expect("protocol_slot.rs reads"));
    for (info, convert, ty) in [
        (
            "compile_fail,E0599",
            "result.as_bool()",
            "fsl_eval::value::ProtocolSlotEvaluation",
        ),
        (
            "compile_fail,E0599",
            "result.as_bool()",
            "filament_eval::Evaluation",
        ),
        (
            "compile_fail,E0277",
            "result.into()",
            "fsl_eval::value::ProtocolSlotEvaluation",
        ),
        (
            "compile_fail,E0277",
            "result.into()",
            "filament_eval::Evaluation",
        ),
    ] {
        assert!(
            blocks.iter().any(|(block, body)| block == info
                && body.contains(convert)
                && body.contains(&format!("result: {ty}"))),
            "no `{info}` doctest for `{convert}` on {ty}"
        );
    }
    assert!(
        blocks.iter().any(|(info, body)| info == "no_run"
            && body.contains("ProtocolSlotEvaluation::Unavailable")
            && body.contains("filament_eval::Evaluation")),
        "the compiling control is missing"
    );
}

#[test]
#[trace("FR-520-AC-13", "TC-1315")]
fn no_evaluation_result_is_coerced_with_unwrap_or_false() {
    let manifest = env!("CARGO_MANIFEST_DIR");
    let mut stack = vec![
        std::path::PathBuf::from(format!("{manifest}/src")),
        std::path::PathBuf::from(format!("{manifest}/../fsl-package/src")),
    ];
    let mut scanned = 0_usize;
    while let Some(dir) = stack.pop() {
        for entry in std::fs::read_dir(&dir).expect("directory reads") {
            let path = entry.expect("entry reads").path();
            if path.is_dir() {
                stack.push(path);
                continue;
            }
            if path.extension().is_none_or(|ext| ext != "rs") {
                continue;
            }
            scanned += 1;
            let text = std::fs::read_to_string(&path).expect("source reads");
            let lines: Vec<&str> = text.lines().collect();
            for (index, line) in lines.iter().enumerate() {
                if !line.contains("unwrap_or(false)") {
                    continue;
                }
                // Other uses (bit-vector and map lookups) are not evaluation
                // results; the few lines before the call are the statement.
                let statement = lines[index.saturating_sub(4)..=index].join("\n");
                for word in [
                    "Evaluation",
                    "evaluate_protocol_slot",
                    "Outcome::Completed",
                    "FamilyOutcome",
                ] {
                    assert!(
                        !statement.contains(word),
                        "{}:{} coerces an evaluation result with unwrap_or(false)",
                        path.display(),
                        index + 1
                    );
                }
            }
        }
    }
    assert!(
        scanned > 20,
        "the scan covered the evaluation crates: {scanned}"
    );
}

/// The emitted compensation node whose `forward_binder` is the parameter the
/// template declared under `forward`: the template's identity read from the
/// graph itself, never from a position in any list.
fn template_node(package: &CheckedPackage, forward: &str) -> NodeKey {
    use fsl_semantics::check::{BindingValue, BodyTerm, LeafTerm, MemberTerm};
    let keys = package.checked().protocol_node_keys("Refunds").unwrap();
    let binder = binder(package, "Refunds", forward);
    let mut owners = keys.compensations().values().filter(|key| {
        let node = package
            .checker_record()
            .semantic_graph()
            .node((*key).clone())
            .unwrap();
        let BodyTerm::Application(application) = node.body() else {
            return false;
        };
        application.arguments.iter().any(|argument| match argument {
            MemberTerm::Binding(binding) if binding.name == "forward_binder" => matches!(
                &binding.value,
                BindingValue::Leaf(LeafTerm::Reference { target })
                    if target.admitted() == Some(&binder)
            ),
            _ => false,
        })
    });
    let owner = owners.next().expect("one template declares this forward");
    assert!(owners.next().is_none(), "exactly one template owns it");
    owner.clone()
}

/// QSL-1705: a compensation node selects its own template's slots even when
/// the declaration order differs from the node-key order. `Refund` is
/// declared first and `Partial` second; each node found by graph identity
/// evaluates only its own template's binders.
#[test]
#[trace("FR-390-AC-1", "TC-1315")]
fn each_compensation_node_selects_its_own_template_slots() {
    let package = fixture();
    let checked = package.checked().protocol("Refunds").unwrap();
    let declared: Vec<&str> = checked
        .obligations()
        .compensations()
        .iter()
        .map(|template| template.name())
        .collect();
    assert_eq!(declared, ["Refund", "Partial"], "source declaration order");
    let refund = template_node(&package, "forward");
    let partial = template_node(&package, "partialForward");
    assert_ne!(refund, partial);
    assert!(
        partial < refund,
        "the fixture's node-key order differs from its declaration order"
    );
    let evaluate = |node: &NodeKey, values: Vec<(&str, Value)>| {
        boolean(
            package
                .evaluate_protocol_slot(
                    &ProtocolSlot {
                        node: node.clone(),
                        member: "recovery.predicate".to_owned(),
                        index: None,
                    },
                    &supply(&package, "Refunds", values, None),
                    &mut route::root(&route::bounds()),
                )
                .expect("a template's own slot admits its own binders"),
        )
    };
    let partial_values = |target| {
        vec![
            ("partialRecovered", receipt(&package, 10)),
            ("partialTarget", int(target)),
            ("partialActivated", Value::Boolean(false)),
        ]
    };
    assert!(evaluate(&partial, partial_values(10)), "Partial recovers");
    assert!(!evaluate(&partial, partial_values(11)), "Partial target 11");
    let refund_values = |target| {
        vec![
            ("recovered", receipt(&package, 10)),
            ("target", int(target)),
            ("activated", Value::Boolean(false)),
        ]
    };
    assert!(evaluate(&refund, refund_values(10)), "Refund recovers");
    assert!(!evaluate(&refund, refund_values(11)), "Refund target 11");
}
