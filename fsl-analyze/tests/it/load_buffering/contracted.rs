// SPDX-License-Identifier: AGPL-3.0-or-later
//! Legacy advice uses operation contracts on both routes. The native history
//! tests separately check attempt predicates and effective post-state writes.

use super::*;
use filament_exact::{EffectiveId, OriginalDeclarationKey, Value, ValueType};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{
    classify_package_accesses, load_buffering_shapes, package_load_buffering_shapes, Capacities,
    ClassificationMode, LoadBufferingShape, PackageProtocolProgram,
};

fn check(name: &str, case: &Case, memory: MemoryModelName, expected: (usize, usize, usize)) {
    let selected = selection(memory);
    let subject = case.subject(&selected);
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("source model");
    let protocol = case.checked().checked().protocol("SB").unwrap();
    let source = case.accesses(&selected);
    let warnings = load_buffering_shapes(
        &model,
        protocol,
        &subject.memory,
        &subject.over,
        &subject.capacities,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("contracted source advice");
    let (count, shared, instances) = expected;
    assert_eq!(warnings.len(), count, "{name}");
    assert_eq!(source.shared().len(), shared, "{name}");
    assert_eq!(
        source
            .attempts()
            .map(|row| row.instances.len())
            .sum::<usize>(),
        instances,
        "{name}"
    );
    // Each positive case has a single Lx/Sy pair, including across a repeat
    // or await. Resolve both identities from the unique named applications.
    if count == 1 {
        let endpoint = |label| {
            let mut matches = source
                .attempts()
                .filter(|row| row.node.rsplit('/').next() == Some(label));
            let row = matches.next().expect("named endpoint");
            assert!(matches.next().is_none());
            let [instance] = row.instances.as_slice() else {
                panic!("one application of {label}")
            };
            instance.transition.clone()
        };
        assert_eq!(
            warnings,
            [LoadBufferingShape {
                load: endpoint("Lx"),
                store: endpoint("Sy")
            }],
            "{name}"
        );
    }
    with_strict_package_input(case, |input| {
        let mut simulation = subject.model.simulation.clone();
        simulation.input = input.input();
        assert!(simulation.source_package().is_none());
        let package_input = input.input();
        let root = crate::route::TestRoot::new();
        let mut ctx = root.exec();
        let program = PackageProtocolProgram::new(&package_input, "SB", &selected, &ctx).unwrap();
        let model = ModelSystem::new(simulation, &mut ctx).unwrap();
        let over_type = program
            .over_type
            .checked_copy(ctx.bounds(), ctx.builder())
            .expect("the fixture type fits");
        let ValueType::Reference(ty) = &over_type
        else {
            panic!("reference over")
        };
        let mut effective_type: Option<EffectiveId> = None;
        for part in ty.owner_chain() {
            let original = OriginalDeclarationKey::construct(
                part.package().to_owned(),
                part.node().to_owned(),
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("the effective type part fits the route");
            effective_type = Some(
                EffectiveId::construct(
                    effective_type.as_ref(),
                    original,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .expect("the effective type fits the route"),
            );
        }
        let ty = effective_type.expect("the reference type has an identity");
        let over = Value::Reference(
            model
                .written_reference(ty, &subject.over, ctx.bounds(), ctx.builder())
                .unwrap()
                .unwrap(),
        );
        let capacities =
            Capacities::admit_input(&package_input, "SB", &subject.capacities).unwrap();
        let package = classify_package_accesses(
            &model,
            &program,
            &subject.over,
            ClassificationMode::Contracted,
            &capacities,
            &mut ctx,
        )
        .unwrap();
        assert_eq!(source.shared(), package.shared(), "{name}");
        assert_eq!(
            source.attempts().count(),
            package.attempts().count(),
            "{name}"
        );
        for row in source.attempts() {
            assert_eq!(package.attempt(&row.node), Some(row), "{name}");
        }
        let package_warnings =
            package_load_buffering_shapes(&model, &program, Some(&over), &capacities, &mut ctx)
                .expect("contracted package advice");
        assert_eq!(warnings, package_warnings, "{name}");
    });
}

#[trace("TC-671", "FR-226-AC-1")]
#[test]
fn contracted_shapes_preserve_memory_selection_paths_and_disabled_writers() {
    let lx = load("Lx", "X", "relaxed");
    let sy = store("Sy", "Y");
    let shape = format!("{lx} {sy}");
    let case = Case::with_three_cells(&unit(&shape));
    check("TC671", &case, Ra, (1, 2, 4));
    check("TC671", &case, Sc, (0, 0, 0));
    check("TC671", &case, Tso, (0, 2, 4));
    let await_body = |after: &str, then: &str| {
        format!(
        "await Wait after {after} using t0 clock \"model-steps\" within [0,1] \
         match event Seen by w as (seen: Boolean) {{ true }}; then sequence T2 {{ {then} }} timeout sequence T3 {{ {sy} }}"
    )
    };
    let fenced = |other: &str| {
        format!(
        "{lx} choice Pick by w visible () {{ case yes when {{ true }} fence F1 ordering acquire; \
         case no when {{ false }} {other} }} {sy}"
    )
    };
    for (name, body, expected) in [
        ("acquire",format!("{} {sy}",load("Lx","X","acquire")), (0,2,4)),
        ("acquire-fence",format!("{lx} fence F ordering acquire; {sy}"), (0,2,4)),
        ("release-fence",format!("{lx} fence F ordering release; {sy}"), (1,2,4)),
        ("same",format!("{lx} {}",store("Sx","X")), (0,1,4)),
        ("local-load",format!("{} {sy}",load("Lz","Z","relaxed")), (0,1,4)),
        ("local-store",format!("{lx} {}",store("Sz","Z")), (0,1,4)),
        ("seq-cst-store",format!("{lx} {} {sy}",attempt("Sz","w","Cell::set","seq_cst","IsZ, StoreOne")), (1,2,5)),
        ("non-atomic", format!("{} {sy}",load("Lx","X","")), (1,2,4)),
        ("all-fenced",fenced("fence F2 ordering acquire;"), (0,2,4)),
        ("one-fenced",fenced("sequence N { }"), (1,2,4)),
        ("repeat-may-skip", format!("{lx} repeat L by w visible () max 2 while {{ false }} {} exhausted sequence O {{ }} {sy}", load("Lq","Y","acquire")), (1,2,5)),
        ("await-branches", format!("{} {}",load("Lw","Z","relaxed"),await_body("Lw",&lx)), (0,2,5)),
        ("await-timeout", format!("{lx} {}",await_body("Lx",&load("Lq2","Y","acquire"))), (1,2,5)),
    ] {
        check(name, &Case::with_three_cells(&unit(&body)), Ra, expected);
    }
    for max in [1, 2] {
        let body = format!("repeat L by w visible () max {max} while {{ true }} sequence B {{ {sy} {lx} }} exhausted sequence O {{ }}");
        check(
            &format!("repeat-{max}"),
            &Case::with_three_cells(&unit(&body)),
            Ra,
            (max - 1, 2, 4),
        );
    }
    let run = format!("parallel Both {{ branch t sequence T {{ {shape} }} branch s sequence S {{ {} }} }} join all [t, s];",attempt("Disabled","w","Cell::set","relaxed","Never, StoreOne"));
    let source = contracts()
        + "pre Never using v on M::Cell::set { false }\n"
        + &protocol("SB", &run)
        + NO_BOTH_ZERO;
    check("Never", &Case::with_three_cells(&source), Ra, (0, 0, 2));
    for admitted in [true, false] {
        check(
            &format!("writer-{admitted}"),
            &writer_case(admitted),
            Ra,
            (1, 2, 4),
        );
    }
}

#[trace("TC-671", "FR-226-AC-1")]
#[test]
fn contracted_shapes_preserve_unsplit_rmw_identities() {
    let lx = load("Lx", "X", "relaxed");
    let sy = store("Sy", "Y");
    acquire_application_cases(|admitted, case, _| {
        check(&format!("F-acquire-{admitted}"), case, Ra, (1, 3, 6))
    });
    for ordering in ["relaxed", "release", "", "acquire", "acq_rel", "seq_cst"] {
        for (tag, body, expected) in [
            (
                "F-S",
                format!("{} {sy}", rmw("F", "X", ordering, "Keep")),
                (0, 2, 5),
            ),
            (
                "L-F-S",
                format!("{lx} {} {sy}", rmw("F", "Z", ordering, "Keep")),
                (1, 3, 6),
            ),
        ] {
            check(
                &format!("{tag}-{ordering}"),
                &Case::with_three_cells(&rmw_unit(&body)),
                Ra,
                expected,
            );
        }
    }
    for (name, body, expected) in [
        (
            "W-S",
            format!("{} {sy}", rmw("W", "X", "relaxed", "Write")),
            (0, 2, 5),
        ),
        (
            "L-W",
            format!("{lx} {}", rmw("W", "Y", "relaxed", "Write")),
            (0, 2, 5),
        ),
        (
            "L-W-S",
            format!("{lx} {} {sy}", rmw("W", "Z", "acquire", "Write")),
            (1, 3, 6),
        ),
        (
            "mixed-S",
            format!("{} {sy}", rmw("R", "X", "relaxed", "Either")),
            (0, 2, 5),
        ),
        (
            "L-mixed-S",
            format!("{lx} {} {sy}", rmw("R", "Z", "acquire", "Either")),
            (1, 3, 6),
        ),
        (
            "F-same",
            format!("{} {}", rmw("F", "X", "relaxed", "Keep"), store("Sx", "X")),
            (0, 1, 5),
        ),
    ] {
        check(
            name,
            &Case::with_three_cells(&rmw_unit(&body)),
            Ra,
            expected,
        );
    }
}

#[trace("TC-671", "FR-226-AC-5")]
#[test]
fn contracted_shapes_preserve_parent_and_sibling_order() {
    let load = |node| attempt(node, "c", "Core::read1", "relaxed", "Read1");
    let store = |node| attempt(node, "w", "Cell::setw", "relaxed", "FlagOne");
    let nested = format!(
        "parallel Inner {{ branch a {} branch b {} }} join all [a, b];",
        store("ChildSy"),
        load("ChildLx")
    );
    check(
        "parent",
        &thread_case(&format!("{} {nested} {}", load("Lx"), store("Sy"))),
        Ra,
        (1, 2, 6),
    );
    check(
        "parent-no-store",
        &thread_case(&format!("{} {nested}", load("Lx"))),
        Ra,
        (0, 2, 5),
    );
    check("siblings", &thread_case(&nested), Ra, (0, 2, 4));
}
