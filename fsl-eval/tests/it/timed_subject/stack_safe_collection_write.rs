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
pub(super) fn deep_world(
    document: Vec<u8>,
    unit_body: &str,
    objects: Json,
    levels: usize,
) -> World {
    let packages = fsl_model_intake::package_input([document.as_slice()], crate::shared_bounds(), &crate::builder()).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model M = \"{PACKAGE}\";\n{unit_body}",
    );
    let limits = fsl_cst::SyntaxLimits {
        source_bytes: unit.len() + 1,
        tokens: 16 * levels + unit.len(),
        nodes: 64 * levels + unit.len(),
        work_units: usize::MAX >> 8,
        ..fsl_cst::SyntaxLimits::default()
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
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the model selection admits")
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &context,
            text,
            limits_for(levels, text),
            &filament_exact::Cancel::new(),
        )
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
        crate::shared_bounds(),
        &crate::builder(),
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
pub(super) fn limits_for(levels: usize, text: &str) -> fsl_cst::SyntaxLimits {
    fsl_cst::SyntaxLimits {
        source_bytes: text.len() + 1,
        tokens: 16 * levels + text.len(),
        nodes: 64 * levels + text.len(),
        work_units: usize::MAX >> 8,
        ..fsl_cst::SyntaxLimits::default()
    }
}

/// FR-356-AC-9, FR-356-AC-11 (E40): a `reply` whose postcondition writes
/// `ts` through a 1,000-deep nest of keep-all filters steps on a 512 KiB
/// stack, and every slot clock moves with its element.
#[trace("TC-902")]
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
            let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
            let [initial] = &timed
                .initial(&crate::ctx())
                .expect("the original timed initial states complete")[..]
            else {
                panic!("one initial state");
            };
            let delayed = timed
                .delay(initial, &exact(3, 1), &mut crate::ctx())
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

/// A pseudo-random choice below `bound`, advancing `state`.
fn pick(state: &mut u64, bound: u64) -> u64 {
    *state = state
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    (*state >> 33) % bound
}

/// A written collection of `levels` nested filters and maps over
/// `pre(self.ts)`, a literal or (rarely) the post-state `self.ts`, so that
/// the walk meets each shape of its record: a carried field, a literal, a
/// filter, a map keeping the element, a map writing a fresh record, and the
/// refusal of a post-state read.
fn generated_write(state: &mut u64, levels: usize) -> String {
    let leaf = match pick(state, 8) {
        0 if levels == 0 => "sequence[M::Timer { x: 2 ms, y: 5 ms, n: 3 }]".to_owned(),
        1 if levels > 0 => "self.ts".to_owned(),
        _ => "pre(self.ts)".to_owned(),
    };
    (0..levels).fold(leaf, |inner, level| match pick(state, 3) {
        0 | 1 => format!("map(e{level} in {inner}: e{level})"),
        _ => format!(
            "filter(e{level} in {inner}: e{level}.n > {})",
            pick(state, 3)
        ),
    })
}

/// FR-356-AC-11 (E40): the iterative `occurrences` walk and the recursive
/// body it replaced, run on generated writes of up to four levels, give
/// the same steps or the same refusal and make the same evaluations in the
/// same order.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn stack_safe_collection_write_matches_recursive() {
    use fsl_eval::value::collection_write_oracle as oracle;

    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let mut state = 7_u64;
    let mut stepped = 0;
    let mut refused = 0;
    let mut evaluations = 0;
    for case in 0..48 {
        let write = generated_write(&mut state, case % 5);
        let world = world_holding(
            timer_sequence_written_by_reply(),
            "",
            &only(
                &["reply"],
                &format!("post Reply using v on M::Call::reply {{ self.ts = {write} }}\n"),
            ),
            json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}),
        );
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the original timed initial states complete")[..]
        else {
            panic!("one initial state");
        };
        let run = || oracle::logged(|| format!("{:?}", timed.steps(initial, &mut crate::ctx())));
        let (walk, walk_log) = run();
        let (recursive, recursive_log) = oracle::recursive(run);
        assert_eq!(walk, recursive, "{write}");
        assert_eq!(walk_log, recursive_log, "{write}");
        evaluations += walk_log.len();
        if walk.starts_with("Err") {
            refused += 1;
        } else {
            stepped += 1;
        }
    }
    assert!(stepped > 10, "{stepped} cases step");
    assert!(refused > 0, "{refused} cases refuse");
    assert!(evaluations > 100, "{evaluations} evaluations compared");
}
