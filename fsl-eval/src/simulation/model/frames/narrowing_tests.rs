// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Directly solved assignments" and FR-851 (TC-2411): over a rover
//! whose `mode` is `Int[0, 3]` (`0` Driving, `1` Degraded, `2` SafeStop,
//! `3` Failsafe), whose `speed` is `Int[0, max]` and whose `lidarOk` and
//! `stopped` are Booleans, a solved and narrowed application generates only
//! the candidates its postcondition admits and keeps the enumeration's
//! successors, findings and exploration. The enumerated reference form of
//! each clause is the same conjunction compared with `true`, which is no
//! equation and no bound, so it is enumerated.

use filament_exact::{FieldValue, Integer, Value};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::trace;
use serde_json::json;
use std::collections::BTreeMap;

use super::{Allowed, FieldTargets};
use crate::simulation::model::domain::Domain;

use super::super::application::{Applications, OperationRef};
use super::super::walk::{rows_of, CandidateCount};
use super::super::{explore_model, ModelSimState, ModelSystem, StepEffect};
use crate::simulation::expansion::ExpansionLimit;
use crate::simulation::explore::{ExplorationLimits, Outcome};
use crate::simulation::runtime_contract::{
    ExpansionEvent, ExpansionScratch, RowUpdate, SuccessorSink,
};
use crate::simulation::sampled::world::{initial, Model, Operation, World, BOOLEAN};
use crate::simulation::TransitionSystem;
use fsl_semantics::model::intake::meaning;

const PACKAGE: &str = "test/rover";

/// A type-wide frame puts ten binary domains on each of two objects.
/// Solving the argument's fields keeps the receiver equations in the
/// defined prefix and the application builds only its one successor.
#[trace("TC-2411", "FR-120-AC-44")]
#[test]
fn qsl5004_two_object_wide_frame_solves_both_objects() {
    const LIMIT: u64 = 2_048;
    const ROUTE_LIMIT: u64 = 64;
    let apply = |system: ModelSystem<'_>, limit| {
        let (applications, used) = apply_pair(&system, limit);
        let successors = applications.map(|applications| {
            assert!(applications.findings.is_empty());
            for applied in &applications.successors {
                let [Value::Reference(argument)] = applied.arguments.as_slice() else {
                    panic!("one object argument");
                };
                assert_eq!(argument.object().as_str(), "target");
                assert_eq!(applied.receiver.object().as_str(), "source");
            }
            keyed_applications(&system, &applications)
        });
        (successors, used)
    };
    let receiver_only = two_object_world(true, PostForm::Direct);
    let (receiver, used) = apply(receiver_only.system(), ROUTE_LIMIT);
    assert_eq!(used, 5);
    assert_eq!(
        receiver
            .as_ref()
            .expect("the receiver-only frame fits")
            .len(),
        1
    );
    assert_eq!(
        receiver_only.with_package_system(|system| apply(system, ROUTE_LIMIT)),
        (receiver.clone(), used)
    );

    let wide = two_object_world(false, PostForm::Direct);
    assert_eq!(apply(wide.system(), ROUTE_LIMIT), (receiver.clone(), 5));
    assert_eq!(
        wide.with_package_system(|system| apply(system, ROUTE_LIMIT)),
        (receiver, 5)
    );

    for post in [PostForm::Hidden, PostForm::Aliased] {
        let world = two_object_world(false, post);
        let system = world.system();
        let (source, used) = apply_pair(&system, LIMIT);
        assert!(
            matches!(&source, Err(stop) if stop.limit() == Some(ExpansionLimit::MaxCandidates))
        );
        assert_eq!(used, LIMIT);
        let (source, used) = apply(system, ROUTE_LIMIT);
        assert!(
            matches!(&source, Err(stop) if stop.limit() == Some(ExpansionLimit::MaxCandidates))
        );
        assert_eq!(used, ROUTE_LIMIT);
        assert_eq!(
            world.with_package_system(|system| apply(system, ROUTE_LIMIT)),
            (source, used)
        );
    }
}

#[trace("FR-120-AC-44", "FR-1097-AC-9")]
#[test]
fn borrowed_wide_frame_solves_both_objects() {
    let fixture = two_object_world(false, PostForm::Direct);
    let check = |mut system: ModelSystem<'_>| {
        system.limits.max_candidates = 8;
        let (candidates, writes) = borrowed_writes(&system, false).unwrap();
        assert_eq!(
            candidates, 4,
            "three disabled bindings and one solved frame"
        );
        assert_eq!(writes.len(), 20);
        for (object, value) in writes {
            let FieldValue::Present(Value::Enum(variant)) = value else {
                panic!("one enumeration value per field");
            };
            let expected = if object == "source" {
                "On"
            } else {
                assert_eq!(object, "target");
                "Off"
            };
            assert_eq!(variant.variant().case(), expected);
        }
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[trace("FR-120-AC-43", "FR-1097-AC-9")]
#[test]
fn borrowed_frame_solves_a_decimal_without_an_enumerator() {
    let model = Model {
        package: PACKAGE,
        object: "Node",
        population: "nodes",
        key: "source",
        integers: Vec::new(),
        fields: vec![("rate", "ix://filament/native/Decimal".to_owned())],
        operations: vec![Operation {
            name: "step",
            parameters: Vec::new(),
            modifies: vec!["rate"],
        }],
        body: "invariant Live using v on M::Node at current { self.rate = self.rate }\n\
               post Step using v on M::Node::step { self.rate = pre(self.rate) + decimal(1, 0) }"
            .to_owned(),
        initial: json!({"rate": {"kind": "decimal", "coefficient": "5", "scale": "0"}}),
    };
    let fixture = World::with_population(&model, &[], |document| {
        document["types"][0]["fields"][0]["decimal"] = json!({"precision": 3, "scale": 2});
    });
    let check = |mut system: ModelSystem<'_>| {
        system.limits.max_candidates = 2;
        let (candidates, writes) = borrowed_writes(&system, false).unwrap();
        assert_eq!(candidates, 1);
        let [(_, FieldValue::Present(Value::Decimal(rate)))] = writes.as_slice() else {
            panic!("one solved decimal assignment");
        };
        assert_eq!(rate.normalized().coefficient(), &Integer::from(6_i64));
        assert_eq!(rate.normalized().scale(), 0);
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

#[trace("FR-120-AC-44", "FR-1070-AC-1", "FR-1097-AC-9")]
#[test]
fn lowered_action_preserves_receiver_only_wide_and_aliased_frames() {
    for receiver_only in [false, true] {
        let fixture = two_object_world(receiver_only, PostForm::Direct);
        let check = |mut system: ModelSystem<'_>| {
            system.limits.max_candidates = 8;
            let (compiled_count, compiled) = borrowed_writes(&system, true).unwrap();
            let (reference_count, reference) = borrowed_writes(&system, false).unwrap();
            assert_eq!(compiled_count, 4);
            assert_eq!(compiled_count, reference_count);
            assert_eq!(format!("{compiled:?}"), format!("{reference:?}"));
            assert_eq!(compiled.len(), if receiver_only { 10 } else { 20 });
        };
        check(fixture.system());
        fixture.with_package_system(check);
    }
    let fixture = two_object_world(false, PostForm::Aliased);
    let check = |mut system: ModelSystem<'_>| {
        system.limits.max_candidates = 64;
        for lowered in [false, true] {
            let failure = borrowed_writes(&system, lowered).unwrap_err();
            assert!(
                matches!(failure, super::super::RowKeyExpansionError::Expansion(
                super::super::RowExpansionFailure::Expansion(stop))
                if stop.limit() == Some(ExpansionLimit::MaxCandidates))
            );
        }
    };
    check(fixture.system());
    fixture.with_package_system(check);
}

fn borrowed_writes(
    system: &ModelSystem<'_>,
    lowered: bool,
) -> Result<(u64, Vec<(String, FieldValue)>), super::super::RowKeyExpansionError> {
    use super::super::RowKeyExpansionError;
    use crate::context::EvalContext;
    use crate::simulation::runtime_contract::ActionKernel;
    use crate::simulation::NativeParentOrdinal;

    #[derive(Default)]
    struct Writes {
        enabled: usize,
        fields: Vec<(String, FieldValue)>,
    }

    impl SuccessorSink for Writes {
        type Error = RowKeyExpansionError;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            ctx: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                    self.enabled += 1;
                    step.visit_effects(|effect| {
                        let RowUpdate::Field { object, value, .. } = effect else {
                            panic!("fixed membership");
                        };
                        self.fields.push((
                            object.object().as_str().to_owned(),
                            match value {
                                FieldValue::Absent => FieldValue::Absent,
                                FieldValue::Null => FieldValue::Null,
                                FieldValue::Present(value) => FieldValue::Present(
                                    value
                                        .checked_copy(ctx.bounds())
                                        .expect("bounded fixture value"),
                                ),
                            },
                        ));
                        Ok(())
                    })?;
                }
                ExpansionEvent::Disabled { .. } => {}
                unexpected => panic!("unexpected borrowed expansion event: {unexpected:?}"),
            }
            Ok(())
        }
    }

    let start = initial(system);
    crate::simulation::test_route::with_ctx(|ctx| {
        let relation = if lowered {
            system.borrowed_relation_with_lowered_actions(&start, "Live", ctx)
        } else {
            system.borrowed_relation(&start, "Live", ctx)
        }
        .expect("relation preparation")
        .expect("general row admission");
        assert!(relation.uses_general_for_test());
        let mut sink = Writes::default();
        let summary = relation.with_admitted_root(&start, ctx, |root, ctx| {
            let row = root.row();
            let context = relation.context(NativeParentOrdinal(0), row)?;
            relation.expand(
                row,
                &context,
                ctx,
                &mut ExpansionScratch::new(&mut []),
                &mut sink,
            )
        })?;
        assert_eq!(sink.enabled, 1);
        assert!(summary.enabled);
        assert!(!summary.finding);
        Ok((summary.candidates, sink.fields))
    })
}

fn apply_pair(
    system: &ModelSystem<'_>,
    limit: u64,
) -> (
    Result<Applications, crate::simulation::expansion::ExpansionFailure>,
    u64,
) {
    let state = initial(system);
    crate::simulation::test_route::with_ctx(|ctx| {
        let rows = rows_of(system, state.state(), ctx).expect("two nodes");
        assert_eq!(rows.len(), 2);
        let node = rows[0].type_id();
        let operation = OperationRef {
            declaring: node.clone(),
            name: "step",
            receiver: node.clone(),
        };
        let mut budget = CandidateCount::new(limit);
        let applications =
            system.apply_operation_matching(&state, &operation, &|_| true, None, &mut budget, ctx);
        (applications, budget.used())
    })
}

#[trace("TC-2411", "FR-851-AC-9")]
#[test]
fn qsl5004_true_right_guard_preserves_bounds_and_undefined_findings() {
    let compare = |left, max, limit, expected_count, findings| {
        let actual = argument_guard_world(left, max, false);
        let reference = argument_guard_world(left, max, true);
        let actual = actual.system();
        let reference = reference.system();
        let (solved, used) = apply_pair(&actual, limit);
        let (enumerated, full) = apply_pair(&reference, u64::MAX);
        let solved = solved.expect("the guarded application fits");
        let enumerated = enumerated.expect("forced enumeration fits the reference limit");
        assert_eq!(used, expected_count);
        assert_eq!(full, 4 + u64::try_from(max).unwrap() + 1);
        assert_eq!(solved.successors.len(), 1);
        assert_eq!(
            keyed_applications(&actual, &solved),
            keyed_applications(&reference, &enumerated)
        );
        assert_eq!(undetermined(&solved).len(), findings);
        assert_eq!(view(&solved).1, view(&enumerated).1);
    };
    compare("target.b = pre(target.b)", 4095, 2_048, 5, 0);
    compare("target.b = pre(target.b) and self.isReady()", 3, 8, 8, 1);
}

fn argument_guard_world(left: &str, max: i64, enumerated: bool) -> World {
    let mut post = format!("(({left}) or pre(self.x) = 0) and self.x <= pre(self.x)");
    if enumerated {
        post = format!("({post}) = true");
    }
    let fields = |source| json!({"source": {"boolean": source}, "b": {"boolean": true}, "x": {"integer": "0"}});
    let model = Model {
        package: PACKAGE,
        object: "Node",
        population: "nodes",
        key: "source",
        integers: vec![("X", 0, max)],
        fields: vec![
            ("source", BOOLEAN.to_owned()),
            ("b", BOOLEAN.to_owned()),
            ("x", format!("ix://{PACKAGE}/X")),
        ],
        operations: vec![
            Operation {
                name: "step",
                parameters: vec![("target", format!("ix://{PACKAGE}/Node"))],
                modifies: vec!["x"],
            },
            Operation {
                name: "isReady",
                parameters: Vec::new(),
                modifies: Vec::new(),
            },
        ],
        body: format!(
            "pre Pair using v on M::Node::step {{ self.source and not target.source }}\n\
             post Step using v on M::Node::step {{ {post} }}\n\
             pre QueryDefined using v on M::Node::isReady {{ self.x != 1 }}\n\
             body Query using v on M::Node::isReady() {{ true }}"
        ),
        initial: fields(true),
    };
    World::with_population(&model, &[("target", fields(false))], |document| {
        let ops = &mut document["types"][1]["operations"];
        let frame = &mut ops[0]["frame"];
        frame["modifies_receiver"] = std::mem::replace(&mut frame["modifies"], json!([]));
        ops[1]["returns"] = json!({"typeRef": BOOLEAN,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}, "nullable": false});
    })
}

#[derive(Clone, Copy)]
enum PostForm {
    Direct,
    Hidden,
    Aliased,
}

fn two_object_world(receiver_only: bool, form: PostForm) -> World {
    const FIELDS: [&str; 10] = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j"];
    let flag = format!("ix://{PACKAGE}/Flag");
    let fields = |role: &str| {
        let value = |case: &str| json!({"variant": {"type": flag, "case": case}});
        let mut fields: serde_json::Map<_, _> = FIELDS
            .iter()
            .map(|field| ((*field).to_owned(), value("Off")))
            .collect();
        fields.insert("role".to_owned(), value(role));
        serde_json::Value::Object(fields)
    };
    let keep = FIELDS.map(|field| format!("target.{field} = pre(target.{field})"));
    let update = FIELDS.map(|field| format!("self.{field} = M::Flag::On"));
    let mut post = [keep, update].concat().join(" and ");
    if matches!(form, PostForm::Hidden) {
        post = format!("({post}) = true");
    }
    // Roles distinguish the only enabled application. With matching roles,
    // the parameter and receiver bind the same object, so the equations
    // target the same frame slots and enumeration must be used.
    let target_role = if matches!(form, PostForm::Aliased) {
        "Off"
    } else {
        "On"
    };
    let model = Model {
        package: PACKAGE,
        object: "Node",
        population: "nodes",
        key: "source",
        integers: Vec::new(),
        fields: FIELDS
            .into_iter()
            .chain(["role"])
            .map(|field| (field, flag.clone()))
            .collect(),
        operations: vec![Operation {
            name: "step",
            parameters: vec![("target", format!("ix://{PACKAGE}/Node"))],
            modifies: FIELDS.to_vec(),
        }],
        body: format!(
            "invariant Live using v on M::Node at current {{ self.role = self.role }}\n\
             pre Pair using v on M::Node::step {{ self.role = M::Flag::Off and target.role = M::Flag::{target_role} }}\n\
             post Step using v on M::Node::step {{ {post} }}"
        ),
        initial: fields("Off"),
    };
    World::with_population(&model, &[("target", fields("On"))], |document| {
        document["constructs"].as_array_mut().unwrap().push(json!({
            "kind": {"module": PACKAGE, "name": "variant_type"}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "enumeration",
                "members": {"variants": "required"}, "meaning": meaning::VARIANT_TYPE}
        }));
        let types = document["types"].as_array_mut().unwrap();
        let origin = types[0]["origin"].clone();
        if receiver_only {
            let frame = &mut types[0]["operations"][0]["frame"];
            frame["modifies_receiver"] = std::mem::replace(&mut frame["modifies"], json!([]));
        }
        let variants = ["Off", "On"].map(|name| {
            json!({
                "identity": model.ident(&format!("variant/Flag-{name}")),
                "name": name,
                "origin": {"source": {
                    "sourceIdentity": model.ident("spec"), "path": "spec.fspec",
                    "startLine": 1, "startColumn": 1
                }}
            })
        });
        types.push(json!({
            "identity": flag, "displayName": "Flag",
            "kind": {"module": PACKAGE, "name": "variant_type"},
            "roles": [], "origin": origin, "constraints": [], "extensions": [],
            "unknownPolicy": "reject",
            "variants": variants
        }));
    })
}

/// A solved integer equation selects its position in a size-ordered domain
/// too large to scan, and an out-of-domain value selects no positions.
#[test]
fn a_solved_size_integer_assignment_uses_its_domain_index() {
    let domain = Domain::SizeInteger { bits: 24 };
    let targets = FieldTargets {
        equations: vec![Some(Value::Integer(Integer::from(1_234_567_i64)))],
        bounds: Vec::new(),
        outside_domain: false,
    };
    let outside = FieldTargets {
        equations: vec![Some(Value::Integer(Integer::from(1_i64 << 24)))],
        bounds: Vec::new(),
        outside_domain: false,
    };
    // Narrowing runs inside an application's walk; any rover state gives one.
    let world = World::new(&rover(
        3,
        &[("brake", brake(3))],
        false,
        fields(1, 3, false),
    ));
    let system = world.system();
    let state = initial(&system);
    let bounds = super::test_context::bounds();
    let mut ctx = super::test_context::root(&bounds);
    let (selected, excluded) = {
        let walk = super::super::walk::walk_of(&system, &state, None, &mut ctx).expect("walks");
        let scope = super::NarrowScope::Walk(&walk);
        (
            Allowed::of_selected(&domain, &targets, &scope)
                .expect("narrowing is within the limits"),
            Allowed::of_selected(&domain, &outside, &scope),
        )
    };
    let Some(Allowed::Listed(positions)) = selected else {
        panic!("an equation selects listed domain positions")
    };
    let [position] = positions.as_slice() else {
        panic!("one in-domain integer has one position: {positions:?}")
    };
    let Ok(Some(Value::Integer(actual))) = domain.nth(*position, &ctx) else {
        panic!("the selected position contains an integer")
    };
    assert_eq!(actual, Integer::from(1_234_567_i64));
    assert!(matches!(
        excluded,
        Ok(Some(Allowed::Listed(positions))) if positions.is_empty()
    ));
}

/// `loseLidar`'s postcondition, with its speed bound `cap`.
fn lose_lidar(cap: u32) -> String {
    format!(
        "self.mode = 1 and not self.lidarOk and self.speed <= {cap} and self.speed <= pre(self.speed)"
    )
}

/// `brake`'s postcondition, with its speed bound `cap`.
fn brake(cap: u32) -> String {
    format!("self.mode = 2 and self.speed <= {cap} and self.speed <= pre(self.speed)")
}

/// The rover with `speed: Int[0, max]`, the clauses `posts` (operation,
/// postcondition), each written as is or, when `enumerated`, as its
/// enumerated reference form, and the initial fields `initial`.
fn rover(
    max: i64,
    posts: &[(&str, String)],
    enumerated: bool,
    initial: serde_json::Value,
) -> Model {
    let ident = |name: &str| format!("ix://{PACKAGE}/{name}");
    let operation = |name: &'static str, modifies: Vec<&'static str>| Operation {
        name,
        parameters: Vec::new(),
        modifies,
    };
    let mut body = String::new();
    for (index, (operation, post)) in posts.iter().enumerate() {
        let post = if enumerated {
            format!("({post}) = true")
        } else {
            post.clone()
        };
        body.push_str(&format!(
            "post P{index} using v on M::Rover::{operation} {{ {post} }}\n"
        ));
    }
    body.push_str(
        "pre Driving using v on M::Rover::loseLidar { self.mode = 0 and self.lidarOk }\n",
    );
    body.push_str("pre Degraded using v on M::Rover::brake { self.mode = 1 }\n");
    body.push_str("pre Braked using v on M::Rover::halt { self.mode = 2 and not self.stopped }\n");
    Model {
        package: PACKAGE,
        object: "Rover",
        population: "rovers",
        key: "r1",
        integers: vec![("Mode", 0, 3), ("Speed", 0, max)],
        fields: vec![
            ("mode", ident("Mode")),
            ("speed", ident("Speed")),
            ("lidarOk", BOOLEAN.to_owned()),
            ("stopped", BOOLEAN.to_owned()),
        ],
        operations: vec![
            operation("loseLidar", vec!["mode", "lidarOk", "speed"]),
            operation("brake", vec!["mode", "speed"]),
            operation("halt", vec!["speed", "stopped"]),
        ],
        body,
        initial,
    }
}

fn fields(mode: u32, speed: u32, lidar: bool) -> serde_json::Value {
    json!({
        "mode": {"integer": mode.to_string()},
        "speed": {"integer": speed.to_string()},
        "lidarOk": {"boolean": lidar},
        "stopped": {"boolean": false},
    })
}

/// The applications of `name` from the initial state, and the candidates it counted.
fn apply(system: &ModelSystem<'_>, name: &str) -> (Applications, u64) {
    let state = initial(system);
    crate::simulation::test_route::with_ctx(|ctx| {
        let [row] = <[_; 1]>::try_from(rows_of(system, state.state(), ctx).expect("rows"))
            .unwrap_or_else(|_| panic!("one rover"));
        let operation = OperationRef {
            declaring: row.type_id().clone(),
            name,
            receiver: row.type_id().clone(),
        };
        let mut budget = CandidateCount::new(u64::MAX);
        let applications = system
            .apply_operation_matching(&state, &operation, &|_| true, None, &mut budget, ctx)
            .expect("applies");
        (applications, budget.used())
    })
}

/// `value` with what it holds: its `Debug` names only its kind. Integers
/// here are native size, so their `Debug` is exact.
fn value_text(value: &Value) -> String {
    match value {
        Value::Boolean(value) => value.to_string(),
        Value::Integer(value) => format!("{value:?}"),
        Value::Option(option) => format!("{:?}", option.payload().map(value_text)),
        Value::Collection(collection) => format!(
            "{:?}",
            collection
                .elements()
                .iter()
                .map(value_text)
                .collect::<Vec<_>>()
        ),
        other => format!("{other:?}"),
    }
}

/// Every object field of `state`.
fn state_text(state: &ModelSimState) -> String {
    let mut text = format!("{:?}", state.anchor());
    for objects in state.state().populations.values() {
        for (id, object) in objects.iter() {
            for (field, value) in &object.fields {
                text.push_str(&format!(" {id}.{field:?}={}", value_text(value)));
            }
        }
    }
    text
}

/// The successors' transitions, arguments and post-states, and the
/// findings.
fn view(applications: &Applications) -> (Vec<String>, String) {
    let successors = applications
        .successors
        .iter()
        .map(|applied| {
            format!(
                "{:?} {:?} {}",
                applied.transition,
                applied.arguments.iter().map(value_text).collect::<Vec<_>>(),
                state_text(&applied.state)
            )
        })
        .collect();
    (successors, format!("{:?}", applications.findings))
}

/// FR-851-AC-1: from a driving rover at speed 800, `loseLidar` solves
/// `mode` and `lidarOk` and narrows `speed` to `[0, 300]`: it charges its
/// one argument vector and 301 candidates, where the enumeration charges
/// 4 * 2 * 2001, and both give the same successors in the same order and
/// the same findings.
#[trace("TC-2411", "FR-851-AC-1")]
#[test]
fn lose_lidar_generates_one_candidate_per_admitted_speed() {
    let posts = [("loseLidar", lose_lidar(300))];
    let narrowed = World::new(&rover(2000, &posts, false, fields(0, 800, true)));
    let enumerated = World::new(&rover(2000, &posts, true, fields(0, 800, true)));
    let (solved, solved_candidates) = apply(&narrowed.system(), "loseLidar");
    let (full, full_candidates) = apply(&enumerated.system(), "loseLidar");
    assert_eq!(solved_candidates, 1 + 301);
    assert_eq!(full_candidates, 1 + 4 * 2 * 2001);
    assert_eq!(solved.successors.len(), 301);
    assert_eq!(view(&solved), view(&full));
}

/// FR-851-AC-1: from a degraded rover at speed 300, `brake` solves `mode`
/// and narrows `speed` to `[0, 100]`: 101 candidates against 4 * 2001.
#[trace("TC-2411", "FR-851-AC-1")]
#[test]
fn brake_generates_one_candidate_per_admitted_speed() {
    let posts = [("brake", brake(100))];
    let narrowed = World::new(&rover(2000, &posts, false, fields(1, 300, false)));
    let enumerated = World::new(&rover(2000, &posts, true, fields(1, 300, false)));
    let (solved, solved_candidates) = apply(&narrowed.system(), "brake");
    let (full, full_candidates) = apply(&enumerated.system(), "brake");
    assert_eq!(solved_candidates, 1 + 101);
    assert_eq!(full_candidates, 1 + 4 * 2001);
    assert_eq!(view(&solved), view(&full));
}

/// FR-851 "Narrowing": a bound below the field's range admits no
/// candidate, so the application charges only its argument vector and has
/// no successor and no finding, as the enumeration has.
#[trace("TC-2411", "FR-851-AC-1")]
#[test]
fn an_empty_interval_generates_nothing() {
    let posts = [("brake", "self.mode = 2 and self.speed < 0".to_owned())];
    let narrowed = World::new(&rover(2000, &posts, false, fields(1, 300, false)));
    let enumerated = World::new(&rover(2000, &posts, true, fields(1, 300, false)));
    let (solved, solved_candidates) = apply(&narrowed.system(), "brake");
    let (full, full_candidates) = apply(&enumerated.system(), "brake");
    assert_eq!(solved_candidates, 1);
    assert_eq!(full_candidates, 1 + 4 * 2001);
    assert!(solved.successors.is_empty());
    assert_eq!(view(&solved), view(&full));
}

/// FR-851-AC-1 (scaled): exploring a rover with `loseLidar`, `brake` and
/// `halt` with narrowing and with forced full enumeration gives equal
/// `Exploration`s: the same state keys in the same order, the same
/// transitions and the same findings.
#[trace("TC-2411", "FR-851-AC-1")]
#[test]
fn narrowing_keeps_the_exploration() {
    let posts = [
        ("loseLidar", lose_lidar(30)),
        ("brake", brake(10)),
        ("halt", "self.speed = 0 and self.stopped".to_owned()),
    ];
    let narrowed = World::new(&rover(80, &posts, false, fields(0, 60, true)));
    let enumerated = World::new(&rover(80, &posts, true, fields(0, 60, true)));
    let explore = |world: &World| {
        crate::simulation::test_route::with_ctx(|ctx| {
            explore_model(
                &world.system(),
                10_000,
                ExplorationLimits::default(),
                || false,
                ctx,
            )
        })
        .expect("bounded")
    };
    let solved = explore(&narrowed);
    let full = explore(&enumerated);
    assert_eq!(solved.outcome, full.outcome);
    assert_eq!(solved.findings.len(), full.findings.len());
    for (actual, expected) in solved.findings.iter().zip(&full.findings) {
        assert_eq!(actual.state, expected.state);
        assert_eq!(actual.depth, expected.depth);
        assert_eq!(
            format!("{:?}", actual.findings),
            format!("{:?}", expected.findings)
        );
    }
    let Outcome::Exhaustive(stats) = &solved.outcome else {
        panic!("the exploration completes: {:?}", solved.outcome);
    };
    assert!(stats.states > 31, "{stats:?}");
}

/// A query of [`cell_with`]: its name, result type reference, precondition
/// and body.
type Query = (&'static str, &'static str, &'static str, &'static str);

/// FR-851-AC-5's `nonZero(): Boolean`: an empty frame, body `true` and
/// precondition `self.a != 0`, so `self.nonZero()` is `Undefined` with
/// reason `precondition-false` on every candidate with `a` 0.
const NON_ZERO: Query = ("nonZero", BOOLEAN, "self.a != 0", "true");

/// `mirror(): A`, whose body `3 - self.a` is defined exactly when its
/// precondition `self.b != 5` holds.
const MIRROR: Query = ("mirror", "ix://test/rover/A", "self.b != 5", "3 - self.a");

/// FR-851-AC-5's `Cell`: `a: Int[0, 3]` and `b: Int[0, 99]`, at `a` 1 and
/// `b` 50, with the query `nonZero()` and the operation `set()`, which
/// modifies both fields and has the clause `post A { post }`, or its
/// enumerated reference form.
fn cell(post: &str, enumerated: bool) -> World {
    cell_with(post, enumerated, 50, &[NON_ZERO])
}

/// The `Cell` at `b` with the queries `queries` and `set()`'s clause
/// `post A { post }`, or its enumerated reference form.
fn cell_with(post: &str, enumerated: bool, b: u32, queries: &[Query]) -> World {
    cell_with_bounds(post, enumerated, 3, 1, b, queries)
}

/// A Cell fixture with a caller-selected A domain and initial values.
fn cell_with_bounds(
    post: &str,
    enumerated: bool,
    max_a: u32,
    a: u32,
    b: u32,
    queries: &[Query],
) -> World {
    cell_with_precondition(post, enumerated, max_a, a, b, queries, None)
}

fn cell_with_precondition(
    post: &str,
    enumerated: bool,
    max_a: u32,
    a: u32,
    b: u32,
    queries: &[Query],
    precondition: Option<&str>,
) -> World {
    let ident = |name: &str| format!("ix://{PACKAGE}/{name}");
    let post = if enumerated {
        format!("({post}) = true")
    } else {
        post.to_owned()
    };
    let operation = |name: &'static str, modifies: Vec<&'static str>| Operation {
        name,
        parameters: Vec::new(),
        modifies,
    };
    let mut operations: Vec<Operation> = queries
        .iter()
        .map(|(name, ..)| operation(name, Vec::new()))
        .collect();
    operations.push(operation("set", vec!["a", "b"]));
    let mut body: String = queries
        .iter()
        .map(|(name, _, pre, value)| {
            format!(
                "pre {name}Pre using v on M::Cell::{name} {{ {pre} }}\n\
                 body {name}Body using v on M::Cell::{name}() {{ {value} }}\n"
            )
        })
        .collect();
    if let Some(precondition) = precondition {
        body.push_str(&format!(
            "pre Range using v on M::Cell::set {{ {precondition} }}\n"
        ));
    }
    body.push_str(&format!("post A using v on M::Cell::set {{ {post} }}\n"));
    let results: Vec<(&str, &str)> = queries
        .iter()
        .map(|(name, result, ..)| (*name, *result))
        .collect();
    World::with_queries(
        &Model {
            package: PACKAGE,
            object: "Cell",
            population: "cells",
            key: "k1",
            integers: vec![("A", 0, i64::from(max_a)), ("B", 0, 99)],
            fields: vec![("a", ident("A")), ("b", ident("B"))],
            operations,
            body,
            initial: json!({"a": {"integer": a.to_string()}, "b": {"integer": b.to_string()}}),
        },
        &results,
    )
}

/// Compare actual canonical successors, transition identities and effects,
/// without depending on the candidate generator's iteration order.
type ApplicationView = BTreeMap<Vec<u8>, (ModelTransition, Option<StepEffect>)>;

fn keyed_applications(system: &ModelSystem<'_>, applications: &Applications) -> ApplicationView {
    let keyed: BTreeMap<_, _> = applications
        .successors
        .iter()
        .map(|applied| {
            let effect = applied
                .state
                .reached_by()
                .expect("a completed assignment records its step effect");
            (
                crate::simulation::test_route::with_ctx(|ctx| {
                    system.state_key(
                        &applied.state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        ctx,
                    )
                })
                .expect("a canonical key")
                .0,
                (applied.transition.clone(), Some(effect.clone())),
            )
        })
        .collect();
    assert_eq!(
        keyed.len(),
        applications.successors.len(),
        "the original fixture has no duplicate state keys"
    );
    keyed
}

fn integer_field(state: &super::super::ModelSimState, name: &str) -> Integer {
    let Value::Integer(value) = crate::simulation::sampled::world::field(state, name) else {
        panic!("{name} is an integer field")
    };
    value
}

#[trace("FR-120-AC-29")]
#[test]
fn direct_swap_reads_both_pre_values_and_observes_the_candidate_budget_boundary() {
    let post = "self.a = pre(self.b) and self.b = pre(self.a)";
    let solved = cell_with_bounds(post, false, 99, 3, 5, &[]);
    let general = cell_with_bounds(post, true, 99, 3, 5, &[]);
    let solved_system = solved.system();
    let general_system = general.system();
    let (fast, fast_candidates) = apply(&solved_system, "set");
    let (full, full_candidates) = apply(&general_system, "set");
    assert_eq!(fast_candidates, 2);
    assert_eq!(full_candidates, 10_001);
    assert_eq!(fast.successors.len(), 1);
    let state = &fast.successors[0].state;
    assert_eq!(integer_field(state, "a"), Integer::from(5_i64));
    assert_eq!(integer_field(state, "b"), Integer::from(3_i64));
    assert_eq!(
        keyed_applications(&solved_system, &fast),
        keyed_applications(&general_system, &full)
    );
    assert!(fast.findings.is_empty());
    assert!(full.findings.is_empty());
    for (budget, completes) in [(1, false), (2, true)] {
        let system = solved.system_within(budget);
        let expansion = crate::simulation::test_route::with_ctx(|ctx| {
            system.successors(&initial(&system), ctx)
        });
        if completes {
            assert_eq!(
                expansion.expect("the exact charge fits").successors.len(),
                1
            );
        } else {
            let stopped = expansion.expect_err("one missing candidate charge must stop");
            assert_eq!(stopped.limit(), Some(ExpansionLimit::MaxCandidates));
            assert_eq!(
                stopped.stop_record().map(|record| record.cause),
                Some(fsl_foundation::stop_record::StopCause::SearchLimit)
            );
            assert_eq!(
                stopped.catalog_code(),
                filament_semantic_value::catalog::CatalogCode::new(
                    "resource_exhausted",
                    "insufficient-next-charge"
                )
            );
        }
    }
}

/// FR-577 permits the explicit precondition to prove the increment's range;
/// the post remains a direct assignment in both generator comparisons.
#[trace("FR-120-AC-30")]
#[test]
fn guarded_partial_assignment_preserves_unsolved_values_effects_and_candidatess() {
    let post = "self.a = pre(self.a) + 1";
    let solved = cell_with_precondition(post, false, 99, 3, 5, &[], Some("self.a <= 98"));
    let general = cell_with_precondition(post, true, 99, 3, 5, &[], Some("self.a <= 98"));
    assert_partial_assignment(solved, general);
}

fn assert_partial_assignment(solved: World, general: World) {
    let solved_system = solved.system();
    let general_system = general.system();
    let (fast, fast_candidates) = apply(&solved_system, "set");
    let (full, full_candidates) = apply(&general_system, "set");
    assert_eq!(fast_candidates, 101);
    assert_eq!(full_candidates, 10_001);
    assert_eq!(fast.successors.len(), 100);
    let mut bs: Vec<_> = fast
        .successors
        .iter()
        .map(|applied| {
            assert_eq!(integer_field(&applied.state, "a"), Integer::from(4_i64));
            let Value::Integer(b) = crate::simulation::sampled::world::field(&applied.state, "b")
            else {
                panic!("b is an integer")
            };
            b
        })
        .collect();
    bs.sort();
    bs.dedup();
    assert_eq!(bs, (0_i64..100).map(Integer::from).collect::<Vec<_>>());
    assert_eq!(
        keyed_applications(&solved_system, &fast),
        keyed_applications(&general_system, &full)
    );
    assert!(fast.findings.is_empty());
    assert!(full.findings.is_empty());
    let system = general.system_within(300);
    assert_eq!(
        crate::simulation::test_route::with_ctx(|ctx| system.successors(&initial(&system), ctx))
            .expect_err("the enumerated form cannot fit300")
            .limit(),
        Some(ExpansionLimit::MaxCandidates)
    );
    let system = solved.system_within(300);
    assert_eq!(
        crate::simulation::test_route::with_ctx(|ctx| system.successors(&initial(&system), ctx))
            .expect("the solved form fits300")
            .successors
            .len(),
        100
    );
}

#[trace("FR-120-AC-30")]
#[test]
fn guarded_assignment_and_reference_preserve_full_canonical_exploration() {
    let post = "self.a = pre(self.a) + 1";
    let solved = cell_with_precondition(post, false, 3, 0, 5, &[], Some("self.a <= 2"));
    let general = cell_with_precondition(post, true, 3, 0, 5, &[], Some("self.a <= 2"));
    assert_increment_exploration(solved, general);
}

fn assert_increment_exploration(solved: World, general: World) {
    let explore = |world: &World| {
        crate::simulation::test_route::with_ctx(|ctx| {
            explore_model(
                &world.system(),
                10_000,
                ExplorationLimits::default(),
                || false,
                ctx,
            )
        })
        .expect("the finite Cell family admits")
    };
    let fast = explore(&solved);
    let full = explore(&general);
    assert_eq!(fast.outcome, full.outcome);
    assert_eq!(fast.findings.len(), full.findings.len());
    for (actual, expected) in fast.findings.iter().zip(&full.findings) {
        assert_eq!(actual.state, expected.state);
        assert_eq!(actual.depth, expected.depth);
        assert_eq!(
            format!("{:?}", actual.findings),
            format!("{:?}", expected.findings)
        );
    }
    let Outcome::Exhaustive(stats) = fast.outcome else {
        panic!("the bounded increment family must finish")
    };
    assert_eq!(stats.states, 301);
    assert_eq!(stats.transitions, 20_100);
    assert_eq!(stats.depth, 3);
    assert!(fast.findings.is_empty());
}

/// The one finding a candidate of `applications` records for the
/// postcondition `A`, with the reason it is undefined.
fn undetermined(applications: &Applications) -> Vec<String> {
    applications
        .findings
        .iter()
        .map(|finding| format!("{finding:?}"))
        .filter(|finding| finding.contains("ContractUndetermined"))
        .collect()
}

/// FR-851-AC-5: a dispatched call as the first conjunct leaves the defined
/// prefix empty, so neither `a` nor `b` is narrowed: `set` generates all 400
/// candidates and charges 401, records one `ContractUndetermined` for `A`
/// (`precondition-false`) on each of the 100 candidates with `a` 0, and
/// keeps the 11 successors with `a` 2 and `b` 0 to 10, exactly as forced
/// full enumeration does. The expansion, which also applies `nonZero`
/// (its argument vector, its one unchanged candidate and its first result
/// pair), charges 404: it completes under 404 and stops naming
/// `MaxCandidates` under 403.
#[trace("TC-2411", "FR-851-AC-5")]
#[test]
fn an_undefined_leading_conjunct_narrows_nothing() {
    let post = "self.nonZero() and self.a = 2 and self.b <= 10";
    let narrowed = cell(post, false);
    let enumerated = cell(post, true);
    let (solved, solved_candidates) = apply(&narrowed.system(), "set");
    let (full, full_candidates) = apply(&enumerated.system(), "set");
    assert_eq!(solved_candidates, 401);
    assert_eq!(full_candidates, 401);
    assert_eq!(solved.successors.len(), 11);
    let findings = undetermined(&solved);
    assert_eq!(findings.len(), 100, "{:?}", solved.findings);
    assert!(
        findings
            .iter()
            .all(|finding| finding.contains("PreconditionFalse")),
        "{findings:?}"
    );
    assert_eq!(view(&solved), view(&full));

    let expand = |world: &World, max: u64| {
        let system = world.system_within(max);
        let state = initial(&system);
        crate::simulation::test_route::with_ctx(|ctx| system.successors(&state, ctx)).map(
            |expansion| {
                let successors: Vec<_> = expansion
                    .successors
                    .iter()
                    .map(|(transition, post)| format!("{transition:?} {}", state_text(post)))
                    .collect();
                format!("{successors:?} {:?}", expansion.findings)
            },
        )
    };
    let complete = expand(&narrowed, 404).expect("the expansion fits 404 candidates");
    assert_eq!(
        Some(complete),
        expand(&enumerated, 1_000_000).ok(),
        "the narrowed expansion is the enumerated one"
    );
    assert_eq!(
        expand(&narrowed, 403).err().map(|stop| stop.limit()),
        Some(Some(ExpansionLimit::MaxCandidates))
    );
}

/// FR-851-AC-5: with the call last, `a` is solved and `b` narrowed to 0 to
/// 10: `set` generates 11 candidates, charges 12 and records no finding, as
/// its forced full enumeration records none, since every candidate with `a`
/// 0 stops at `self.a = 2`.
#[trace("TC-2411", "FR-851-AC-5")]
#[test]
fn an_undefined_trailing_conjunct_keeps_the_prefix_narrowing() {
    let post = "self.a = 2 and self.b <= 10 and self.nonZero()";
    let (solved, solved_candidates) = apply(&cell(post, false).system(), "set");
    let (full, full_candidates) = apply(&cell(post, true).system(), "set");
    assert_eq!(solved_candidates, 12);
    assert_eq!(full_candidates, 401);
    assert_eq!(solved.successors.len(), 11);
    assert!(solved.findings.is_empty(), "{:?}", solved.findings);
    assert_eq!(view(&solved), view(&full));
}

/// FR-120 "Eligible": an equation whose `e` calls a dispatched query on the
/// pre-state is solved when the call is defined. At `a` 1 and `b` 50,
/// `pre(self.mirror())` is 2 and `pre(self.b)` is 50, so `set` generates the
/// one candidate `a` 2, `b` 50 and charges 2, where its enumerated reference
/// form charges 401; both keep that one successor and record no finding.
#[trace("TC-1418", "FR-120-AC-32")]
#[test]
fn an_equation_over_a_defined_pre_state_query_is_solved() {
    let post = "self.a = pre(self.mirror()) and self.b = pre(self.b)";
    let (solved, solved_candidates) = apply(&cell_with(post, false, 50, &[MIRROR]).system(), "set");
    let (full, full_candidates) = apply(&cell_with(post, true, 50, &[MIRROR]).system(), "set");
    assert_eq!(solved_candidates, 2);
    assert_eq!(full_candidates, 401);
    assert_eq!(solved.successors.len(), 1);
    assert!(solved.findings.is_empty(), "{:?}", solved.findings);
    assert_eq!(view(&solved), view(&full));
}

/// FR-120-AC-32: at `b` 5 the query's precondition is false on the
/// pre-state, so `pre(self.mirror())` is `Undefined` (`precondition-false`)
/// and the application is not solved: it gives its enumerated reference
/// form's successors (none), its `ContractUndetermined` finding for `A` on
/// every candidate, and its charge.
#[trace("TC-1418", "FR-120-AC-32")]
#[test]
fn an_equation_over_an_undefined_pre_state_query_is_enumerated() {
    let post = "self.a = pre(self.mirror()) and self.b = pre(self.b)";
    let (unsolved, unsolved_candidates) =
        apply(&cell_with(post, false, 5, &[MIRROR]).system(), "set");
    let (full, full_candidates) = apply(&cell_with(post, true, 5, &[MIRROR]).system(), "set");
    assert_eq!(unsolved_candidates, 401);
    assert_eq!(full_candidates, 401);
    assert!(unsolved.successors.is_empty());
    let findings = undetermined(&unsolved);
    assert_eq!(findings.len(), 400, "{:?}", unsolved.findings);
    assert!(findings
        .iter()
        .all(|finding| finding.contains("PreconditionFalse")));
    assert_eq!(view(&unsolved), view(&full));
}

/// Apply `set` with the clause `post` and its enumerated reference form, at
/// `b`: the candidates each counts, and the narrowed application. Both give
/// the same successors in the same order and the same findings.
fn set_against_enumeration(post: &str, b: u32) -> (u64, Applications) {
    let (solved, solved_candidates) = apply(&cell_with(post, false, b, &[MIRROR]).system(), "set");
    let (full, full_candidates) = apply(&cell_with(post, true, b, &[MIRROR]).system(), "set");
    assert_eq!(full_candidates, 401, "{post}");
    assert_eq!(view(&solved), view(&full), "{post}");
    (solved_candidates, solved)
}

/// FR-851-AC-6: from `a` 1 and `b` 50, a guarded conjunct whose guard selects
/// its other operand is read as that operand's conjuncts, and one whose guard
/// decides it says nothing.
#[trace("TC-2411", "FR-851-AC-6")]
#[test]
fn a_guard_over_the_pre_state_opens_or_skips_its_conjunct() {
    let frame = "(self.a = pre(self.a) and self.b = pre(self.b))";
    let cases = [
        (
            "true and (pre(self.a) = 1 implies (self.a = 2 and self.b = 7)) \
             and (pre(self.a) = 3 implies (self.a = 0 and self.b = 9))"
                .to_owned(),
            2,
            1,
        ),
        (
            format!("(pre(self.a) = 1 implies self.a = 2) and (pre(self.a) = 1 or {frame})"),
            101,
            100,
        ),
        (
            format!("(pre(self.a) = 3 implies self.a = 2) and (pre(self.a) = 3 or {frame})"),
            2,
            1,
        ),
        // The guard written last, in the chain a rule's frame is written as.
        (
            "(self.a = pre(self.a) or pre(self.a) = 3 or pre(self.b) = 9) and self.b = 7"
                .to_owned(),
            2,
            1,
        ),
        (
            "(self.a = pre(self.a) or pre(self.a) = 3 or pre(self.b) = 50) and self.b = 7"
                .to_owned(),
            5,
            4,
        ),
        // A guarded conjunct inside the operand a guard selects.
        (
            "pre(self.a) = 1 implies (self.b = 7 and (pre(self.b) = 50 implies self.a = 3))"
                .to_owned(),
            2,
            1,
        ),
    ];
    for (post, candidates, successors) in cases {
        let (counted, applications) = set_against_enumeration(&post, 50);
        assert_eq!(counted, candidates, "{post}");
        assert_eq!(applications.successors.len(), successors, "{post}");
        assert!(applications.findings.is_empty(), "{post}");
    }
}

/// FR-851-AC-7: a guard with no value, a guard after an operand with no value
/// on some candidate, a guard over the post-state and two read
/// equations for one field each leave the application enumerated.
#[trace("TC-2411", "FR-851-AC-7")]
#[test]
fn a_guard_that_cannot_be_read_once_leaves_the_enumeration() {
    let undefined = "(pre(self.mirror()) = 2 implies self.a = 2) and self.b = 7";
    let (counted, applications) = set_against_enumeration(undefined, 5);
    assert_eq!(counted, 401);
    assert_eq!(undetermined(&applications).len(), 400);

    // The operand before the guard has no value where `b` is 5.
    let undefined_first = "(self.mirror() = 2 or pre(self.a) = 1) and self.b = 7";
    let (counted, applications) = set_against_enumeration(undefined_first, 50);
    assert_eq!(counted, 401);
    assert_eq!(applications.successors.len(), 4);
    assert_eq!(undetermined(&applications).len(), 4);

    for (post, successors) in [
        ("(self.b = 50 implies self.a = 2) and self.a = 2", 100),
        (
            "(pre(self.a) = 1 implies self.a = 2) and (pre(self.b) = 50 implies self.a = 2)",
            100,
        ),
    ] {
        let (counted, applications) = set_against_enumeration(post, 50);
        assert_eq!(counted, 401, "{post}");
        assert_eq!(applications.successors.len(), successors, "{post}");
        assert!(applications.findings.is_empty(), "{post}");
    }
}

/// The rules of an update rollout: the phase and input a rule reads, and what
/// it writes. Phases: 0 waiting, 1 installing, 2 checking, 3 rolling back,
/// 4 updated, 5 rolled back, 6 lost. Images: 0 previous, 1 unknown, 2 target.
const ROLLOUT_RULES: [(u8, u8, &str); 10] = [
    (0, 0, "self.phase = 1 and self.image = 1 and self.failed = pre(self.failed) and self.approved and self.verified"),
    (1, 1, "self.phase = 2 and self.image = 2 and self.failed = pre(self.failed) and KEPT"),
    (1, 2, "self.phase = 3 and self.image = 1 and self.failed and KEPT"),
    (1, 3, "self.phase = 3 and self.image = 1 and self.failed and KEPT"),
    (2, 4, "self.phase = 4 and self.image = pre(self.image) and self.failed = pre(self.failed) and KEPT"),
    (2, 5, "self.phase = 3 and self.image = 1 and self.failed and KEPT"),
    (2, 3, "self.phase = 3 and self.image = 1 and self.failed and KEPT"),
    (3, 1, "self.phase = 5 and self.image = 0 and self.failed = pre(self.failed) and KEPT"),
    (3, 2, "self.phase = 6 and self.image = 1 and self.failed and KEPT"),
    (3, 3, "self.phase = 6 and self.image = 1 and self.failed and KEPT"),
];

/// The rollout model, its one clause written as is or, when `enumerated`, as
/// its enumerated reference form. A `turbine`'s fields have 168 values and
/// `step` has 13 inputs.
fn rollout(enumerated: bool) -> World {
    const NAME: &str = "test/rollout";
    const KEPT: &str = "self.approved = pre(self.approved) and self.verified = pre(self.verified)";
    let ident = |name: &str| format!("ix://{NAME}/{name}");
    let guard = |phase: u8, input: u8| format!("(pre(self.phase) = {phase} and command = {input})");
    let mut post = "true".to_owned();
    for (phase, input, writes) in ROLLOUT_RULES {
        post.push_str(&format!(
            " and ({} implies ({}))",
            guard(phase, input),
            writes.replace("KEPT", KEPT)
        ));
    }
    let guards: Vec<_> = ROLLOUT_RULES
        .iter()
        .map(|(phase, input, _)| guard(*phase, *input))
        .collect();
    post.push_str(&format!(
        " and ({} or (self.phase = pre(self.phase) and self.image = pre(self.image) \
         and self.failed = pre(self.failed) and {KEPT}))",
        guards.join(" or ")
    ));
    if enumerated {
        post = format!("({post}) = true");
    }
    World::new(&Model {
        package: NAME,
        object: "Turbine",
        population: "turbines",
        key: "t1",
        integers: vec![("Phase", 0, 6), ("Image", 0, 2), ("Input", 0, 12)],
        fields: vec![
            ("phase", ident("Phase")),
            ("image", ident("Image")),
            ("failed", BOOLEAN.to_owned()),
            ("approved", BOOLEAN.to_owned()),
            ("verified", BOOLEAN.to_owned()),
        ],
        operations: vec![Operation {
            name: "step",
            parameters: vec![("command", ident("Input"))],
            modifies: vec!["phase", "image", "failed", "approved", "verified"],
        }],
        body: format!("post NextState using v on M::Turbine::step {{ {post} }}\n"),
        initial: json!({
            "phase": {"integer": "0"},
            "image": {"integer": "0"},
            "failed": {"boolean": false},
            "approved": {"boolean": false},
            "verified": {"boolean": false},
        }),
    })
}

/// FR-851-AC-8: a state machine written as guarded rules generates one
/// candidate for each state and input, so an exploration fits a budget of two
/// counts for each of the 13 inputs, and it is the enumeration's.
#[trace("TC-2411", "FR-851-AC-8")]
#[test]
fn a_rule_based_state_machine_generates_one_candidate_for_each_input() {
    let (narrowed, enumerated) = (rollout(false), rollout(true));
    let (solved, solved_candidates) = apply(&narrowed.system(), "step");
    let (full, full_candidates) = apply(&enumerated.system(), "step");
    assert_eq!(solved_candidates, 13 * (1 + 1));
    assert_eq!(full_candidates, 13 * (1 + 168));
    assert_eq!(view(&solved), view(&full));

    let explore = |system: &ModelSystem<'_>| {
        crate::simulation::test_route::with_ctx(|ctx| {
            explore_model(system, 10_000, ExplorationLimits::default(), || false, ctx)
        })
        .expect("the rollout admits")
    };
    let solved = explore(&narrowed.system_within(26));
    let full = explore(&enumerated.system());
    assert_eq!(solved.outcome, full.outcome);
    assert!(solved.findings.is_empty() && full.findings.is_empty());
    let Outcome::Exhaustive(stats) = solved.outcome else {
        panic!("26 counts are enough in every state: {:?}", solved.outcome)
    };
    assert_eq!((stats.states, stats.transitions), (7, 91));
}

/// FR-170-AC-13: the expansion by one transition gives that transition's
/// successors of the full expansion and generates no other candidate.
#[trace("TC-595", "FR-170-AC-13")]
#[test]
fn an_expansion_by_one_transition_generates_only_its_candidates() {
    let world = rollout(false);
    let full = world.system();
    let state = initial(&full);
    let expansion =
        crate::simulation::test_route::with_ctx(|ctx| full.successors(&state, ctx)).expect("full");
    assert_eq!(expansion.successors.len(), 13);

    // Each of the 13 inputs is counted, and one of them is applied.
    let narrow = world.system_within(13 + 1);
    let stopped = crate::simulation::test_route::with_ctx(|ctx| narrow.successors(&state, ctx))
        .expect_err("13 inputs need 26 counts");
    assert_eq!(stopped.limit(), Some(ExpansionLimit::MaxCandidates));
    for (transition, next) in &expansion.successors {
        let by = crate::simulation::test_route::with_ctx(|ctx| {
            narrow.successors_by(&state, transition, ctx)
        })
        .expect("one input fits");
        let [only] = by.as_slice() else {
            panic!("one successor for each input: {}", by.len())
        };
        assert_eq!(state_text(only), state_text(next));
    }
}
