// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9/AC-11 (TC-902), E40: the collection-write walk
//! (`value::expression::collection_write::Walk::occurrences`) takes a
//! source-checked clause nested far past what the recursive walk it replaced
//! survives, on a 512 KiB stack.
//!
//! Public entry: `TimedSystem::steps`, which expands a `reply` step whose
//! postcondition is `self.ts = filter(e0 in filter(e1 in ... pre(self.ts):
//! ...): ...)`, `DEPTH` filters deep. The step evaluates the written
//! collection through `CheckedPackageEvaluation::evaluate_collection_write`
//! with the `Written` record the checker built and the pre- and post-state
//! observations the model admitted. Each filter keeps every element, so the
//! closed-form result is that every clock moves with its element: the slot
//! clocks after the step equal those before it.
//!
//! The depth is 1,000, not 100,000: each filter binds its own slot, so the
//! clause's frame grows with the nesting and the evaluator clones the whole
//! frame for each predicate it evaluates, which makes the walk's work
//! quadratic in the depth outside the walk itself (measured: a step at 1,000
//! levels takes about a minute in a debug build).

use super::*;

/// The levels of the nested filter.
const DEPTH: usize = 1_000;

fn deep_filter() -> String {
    let mut text = String::new();
    for level in 0..DEPTH {
        text.push_str(&format!("filter(e{level} in "));
    }
    text.push_str("pre(self.ts)");
    for level in (0..DEPTH).rev() {
        text.push_str(&format!(": e{level}.n > 0)"));
    }
    text
}

/// The world of `unit_body` over `document`, checked under limits raised to
/// fit a [`DEPTH`]-deep clause, on the calling thread.
fn deep_world(document: Vec<u8>, unit_body: &str, objects: Json, levels: usize) -> World {
    let packages = package_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model M = \"{PACKAGE}\";\n{unit_body}",
    );
    let limits = fsl_cst::Limits {
        source_bytes: unit.len() + 1,
        tokens: 16 * levels + unit.len(),
        nodes: 64 * levels + unit.len(),
        work_units: usize::MAX >> 8,
        ..fsl_cst::Limits::default()
    };
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("test", "stack-safe"),
        "stack-safe.native",
        unit.as_bytes(),
        limits,
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_text(&context, text, limits_for(levels, text))
    })
    .expect("the kept operation clauses parse");
    let checking = CheckingLimits::default()
        .with_nodes(u64::MAX >> 8)
        .with_input_bytes(u64::MAX)
        .with_work_budget(u64::MAX >> 8);
    let graph = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        built,
        models,
        Vec::new(),
    )
    .expect("the unit assembles")
    .with_unwritten_timed_members()
    .check(
        CheckMode::Linked,
        checking,
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current", "model": json!({"identity": PACKAGE}),
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": ident("calls"), "complete": true, "objects": objects}],
    });
    let bytes = document.to_string().into_bytes();
    World {
        package: CheckedPackage::link(graph),
        packages,
        snapshots: BTreeMap::from([(
            fsl_semantics::model::observation::document_reference(&bytes)
                .expect("a document names itself"),
            bytes,
        )]),
        initial: DocumentRef {
            authority: "test".to_owned(),
            identity: "s0".to_owned(),
        },
    }
}

/// Parse limits for a kept operation clause's text, raised to fit it.
fn limits_for(levels: usize, text: &str) -> fsl_cst::Limits {
    fsl_cst::Limits {
        source_bytes: text.len() + 1,
        tokens: 16 * levels + text.len(),
        nodes: 64 * levels + text.len(),
        work_units: usize::MAX >> 8,
        ..fsl_cst::Limits::default()
    }
}

/// FR-356-AC-9, FR-356-AC-11 (E40): a `reply` whose postcondition writes
/// `ts` through a 1,000-deep nest of keep-all filters steps on a 512 KiB
/// stack, and every slot clock moves with its element.
#[trace("FR-356-AC-9", "FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_collection_write_deep() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let objects = json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(
        json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}))}]);
    let body = only(
        &["send", "reply"],
        &format!(
            "post Send using v on M::Call::send {{ self.phase = 1 }}\n\
             post Reply using v on M::Call::reply {{ self.ts = {} }}\n",
            deep_filter()
        ),
    );
    let clocks = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let world = deep_world(timer_sequence_written_by_reply(), &body, objects, DEPTH);
            let held = system(&world);
            let timed = TimedSystem::new(&held, "M").expect("a timed subject");
            let [initial] = &timed.initial()[..] else {
                panic!("one initial state");
            };
            let delayed = timed
                .delay(initial, &exact(3, 1))
                .expect("decided")
                .expect("no invariant bounds the delay");
            let before = slot_clocks(&timed, &delayed);
            let replied = only_step(&timed, &delayed, "reply");
            (before, slot_clocks(&timed, &replied))
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
    assert_eq!(clocks.0.len(), 4, "two slots of two clocks each");
    assert_eq!(clocks.0, clocks.1, "each clock moves with its element");
}

/// The `phase` of every state a `send` steps to from the initial state of
/// the world whose `send` postcondition is `post`, as debug text, sorted
/// and deduplicated.
fn send_phases(post: &str) -> Vec<String> {
    let objects = json!([{"key": "c", "type": ident("Call"),
        "fields": initial_fields(json!({}))}]);
    let body = only(
        &["send"],
        &format!("post Send using v on M::Call::send {{ {post} }}\n"),
    );
    let world = deep_world(rpc_document(true), &body, objects, post.len());
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M").expect("a timed subject");
    let [initial] = &timed.initial()[..] else {
        panic!("one initial state");
    };
    let phase = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("Call/phase"),
    };
    let mut phases: Vec<String> = timed
        .steps(initial)
        .expect("the state steps")
        .into_iter()
        .filter(|(step, _)| step.operation().contains("Call/send\""))
        .filter_map(|(_, post)| {
            post.discrete()
                .state()
                .populations
                .values()
                .find_map(|objects| objects.get("c"))
                .and_then(|object| object.fields.get(&phase))
                .map(|value| format!("{value:?}"))
        })
        .collect();
    phases.sort();
    phases.dedup();
    phases
}

/// FR-356-AC-9, FR-356-AC-11 (E16): a `send` whose postcondition is a
/// conjunct `not (not (... self.phase = 1))` nested 4,000 `not`s deep has its targets
/// read (`post_targets::targets`, through the model's candidate narrowing)
/// on a 512 KiB stack, and steps to the same phases as the one-equation
/// clause.
///
/// The depth is 4,000, not 100,000: the checker reads a clause in quadratic
/// time (a debug-build check of 2,000 conjuncts took 12 s, against 0.07 s for
/// the step after it), so the cost lies in the check and not in the walk
/// under test (`always_defined`, which reads the `not` chain).
#[trace("FR-356-AC-9", "FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_post_targets_deep() {
    const NOTS: usize = 4_000;
    let shallow = send_phases("self.phase = 1");
    assert_eq!(shallow.len(), 1, "one phase: {shallow:?}");
    let mut chain = String::new();
    for _ in 0..NOTS {
        chain.push_str("not (");
    }
    chain.push_str("self.phase = 1");
    chain.push_str(&")".repeat(NOTS));
    let deep = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || send_phases(&chain))
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
    assert_eq!(deep, shallow);
}
