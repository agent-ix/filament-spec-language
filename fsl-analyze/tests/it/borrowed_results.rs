// SPDX-License-Identifier: AGPL-3.0-or-later
//! First satisfying operation results on fixed borrowed rows.

use crate::graph_world::{Field, Model, Operation, World};
use crate::route::TestRoot;
use filament_semantic_value::checking::CheckMode;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink, ValueRef,
};
use fsl_eval::simulation::{
    ExpansionFailure, NativeIrExportError, NativeIrUnsupported, NativeParentOrdinal, NativeRank,
    TransitionSystem,
};
use ix_trace_rs::trace;
use serde_json::json;

fn world(ty: &str, guard: &str, post: &str) -> World {
    typed_world(ty, ty, (0, 2), guard, post, |_| {})
}

fn typed_world(
    hint_ty: &str,
    result_ty: &str,
    range: (i64, i64),
    guard: &str,
    post: &str,
    customize: impl FnOnce(&mut serde_json::Value),
) -> World {
    let model = Model {
        package: "test/borrowed-results",
        alias: "M",
        object: "Cell",
        population: "Cells",
        symmetric: false,
        fields: vec![Field {
            name: "v",
            range: Some(range),
        }],
        operations: vec![Operation {
            name: "pick",
            modifies: &["v"],
        }],
    };
    let mut doc: serde_json::Value = serde_json::from_slice(&model.document()).unwrap();
    let operation = &mut doc["types"][1]["operations"][0];
    let identity = "ix://test/borrowed-results/Cell/pick/hint";
    let one = json!({"lower":1, "upper":1, "ordered":false, "unique":true});
    operation["params"] = json!([{
        "identity": identity, "name":"hint", "typeRef":hint_ty,
        "presence":"required", "nullable":false, "defaultKind":"none", "multiplicity":one,
        "origin":{"generated":{"generatorIdentity":identity,"generatorVersion":"1.0.0","inputIdentities":[identity]}}
    }]);
    operation["returns"] = json!({"typeRef":result_ty, "nullable":false, "multiplicity":one});
    customize(&mut doc);
    World::from_model_document(
        model,
        serde_json::to_vec(&doc).unwrap(),
        "",
        &format!(
            "pre Guard using v on M::Cell::pick {{ {guard} }}\n\
                  post Pick using v on M::Cell::pick {{ {post} }}\n\
                  invariant Safe using v on M::Cell at current {{ self.v <= 2 }}\n"
        ),
        &[&[("x", &[("v", 0)])]],
        CheckMode::Linked,
    )
}

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Answer {
    Boolean(bool),
    Unsigned(u128),
    Signed(Vec<u8>),
    Member(u128),
}

#[derive(Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Edge {
    label: Vec<u8>,
    row: Vec<u8>,
    answer: Answer,
}

struct Capture<'a, 'b> {
    ctx: &'a EvalContext<'b>,
    hint: u128,
    edges: Vec<Edge>,
}

impl SuccessorSink for Capture<'_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        _eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        match event {
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                assert_eq!(step.argument_ranks(), &[NativeRank::Present(self.hint)]);
                assert_eq!(step.arguments().len(), 1);
                let answer = step.result().expect("the operation has a result");
                self.edges.push(Edge {
                    label: step.encode_transition(self.ctx).unwrap().to_vec(),
                    row: step.post_state().bytes().to_vec(),
                    answer: match answer {
                        ValueRef::Bool(value) => Answer::Boolean(value),
                        ValueRef::BoundedInteger { lower, offset } => {
                            let number = lower.to_i128().unwrap() + i128::from(offset);
                            match u128::try_from(number) {
                                Ok(value) => Answer::Unsigned(value),
                                Err(_) => Answer::Signed(number.to_string().into_bytes()),
                            }
                        }
                        ValueRef::Enumeration { family, ordinal } => {
                            let ValueRef::Enumeration { family: hint, .. } = step.arguments()[0]
                            else {
                                panic!("enum result must match the hint family")
                            };
                            assert_eq!(family, hint);
                            Answer::Member(ordinal)
                        }
                        other => panic!("unexpected selected value {other:?}"),
                    },
                });
            }
            ExpansionEvent::Disabled { .. } => {}
            other => panic!("unexpected result event {other:?}"),
        }
        Ok(())
    }
}

fn check(world: &World, hint: u128, answers: [Answer; 2]) {
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let keys = root.exec();
    let system = ModelSystem::new(world.subject(&["x"]).simulation, &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    assert!(matches!(
        system.native_model_ir(&ctx, &mut || Ok::<(), ()>(())),
        Err(NativeIrExportError::Unsupported {
            kind: NativeIrUnsupported::OperationResult,
            ..
        })
    ));
    let relation = system
        .borrowed_relation(&initial, "Safe", &mut ctx)
        .unwrap()
        .expect("borrowed result admission");
    let oracle = system.successors(&initial, &mut ctx).unwrap();
    assert_eq!(oracle.successors.len(), 2);
    let mut expected = Vec::new();
    for (label, child) in oracle.successors {
        let result: serde_json::Value =
            serde_json::from_str(child.reached_by().unwrap().result.as_deref().unwrap()).unwrap();
        let v = world.value(&child, "x", "v");
        let answer = match &answers[usize::try_from(v).unwrap()] {
            Answer::Boolean(value) => {
                assert_eq!(result["value"], *value);
                Answer::Boolean(*value)
            }
            Answer::Unsigned(value) => {
                assert_eq!(result["value"], value.to_string());
                Answer::Unsigned(*value)
            }
            Answer::Signed(bytes) => {
                assert_eq!(result["value"].as_str().unwrap().as_bytes(), bytes);
                Answer::Signed(bytes.clone())
            }
            Answer::Member(rank) => {
                assert_eq!(result["member"], ["Alpha", "Zulu"][*rank as usize]);
                Answer::Member(*rank)
            }
        };
        let post = system.pack_state(&child, &ctx).unwrap().unwrap();
        expected.push(Edge {
            label: system.shared_transition_key(&label).unwrap().to_vec(),
            row: post.with_row_bytes(|bytes| bytes.to_vec()).unwrap(),
            answer,
        });
    }
    relation
        .root()
        .with_row_view(|row| {
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut scratch = ExpansionScratch::new(&mut []);
            let mut actual = Capture {
                ctx: &keys,
                hint,
                edges: Vec::new(),
            };
            relation
                .expand(row, &context, &mut ctx, &mut scratch, &mut actual)
                .unwrap();
            let mut choices = Vec::new();
            relation
                .visit_choices(&context, &mut ctx, |_, choice| {
                    choices.push(choice);
                    Ok(())
                })
                .unwrap();
            assert_eq!(choices.len(), 2);
            let mut selected = Capture {
                ctx: &keys,
                hint,
                edges: Vec::new(),
            };
            for choice in choices {
                relation
                    .execute_choice(choice, &context, &mut ctx, &mut scratch, &mut selected)
                    .unwrap();
            }
            assert_eq!(actual.edges, selected.edges);
            actual.edges.sort();
            expected.sort();
            assert_eq!(actual.edges, expected);
        })
        .unwrap();
}

#[test]
#[trace("FR-1097-AC-9", "FR-226-AC-9", "FSpec-FR-804-AC-7")]
fn boolean_result_is_chosen_once_per_frame() {
    let source = world(
        "ix://filament/native/Boolean",
        "not hint",
        "self.v = 0 or (self.v = 1 and result)",
    );
    check(&source, 0, [Answer::Boolean(false), Answer::Boolean(true)]);
}

#[test]
#[trace("FR-1097-AC-9", "FR-226-AC-9", "FSpec-FR-804-AC-7")]
fn bounded_result_skips_unsatisfied_values_and_rejects_unsatisfied_frames() {
    let source = world(
        "ix://test/borrowed-results/vRange",
        "hint = 1",
        "result > self.v",
    );
    check(&source, 1, [Answer::Unsigned(1), Answer::Unsigned(2)]);
}

#[test]
#[trace("FR-1097-AC-9", "FR-226-AC-9")]
fn late_result_cannot_escape_the_candidate_bound() {
    use fsl_eval::simulation::ExpansionLimit;
    let world = world("ix://filament/native/Boolean", "not hint", "result");
    let mut request = world.subject(&["x"]).simulation;
    // The first frame and its false result fit. The satisfying true result does not.
    request.limits.expansion.max_candidates = 2;
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let keys = root.exec();
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let relation = system
        .borrowed_relation(&initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let expected = Some(ExpansionLimit::MaxCandidates);
    assert_eq!(
        system.successors(&initial, &mut ctx).err().unwrap().limit(),
        expected
    );
    relation
        .root()
        .with_row_view(|row| {
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            let mut scratch = ExpansionScratch::new(&mut []);
            let mut output = Capture {
                ctx: &keys,
                hint: 0,
                edges: Vec::new(),
            };
            let error = relation
                .expand(row, &context, &mut ctx, &mut scratch, &mut output)
                .unwrap_err();
            assert_eq!(error.limit(), expected);
            assert!(output.edges.is_empty());
            let error = relation
                .visit_choices(&context, &mut ctx, |_, _| panic!("late choice"))
                .unwrap_err();
            assert_eq!(error.limit(), expected);
        })
        .unwrap();
}

#[test]
#[trace("FR-1097-AC-9")]
fn failed_guards_count_once_per_binding_without_entering_the_frame() {
    use fsl_eval::simulation::ExpansionLimit;
    let world = world(
        "ix://filament/native/Boolean",
        "hint and not hint",
        "result",
    );
    for limit in [1, 2] {
        let mut request = world.subject(&["x"]).simulation;
        request.limits.expansion.max_candidates = limit;
        let root = TestRoot::new();
        let mut ctx = root.exec();
        let keys = root.exec();
        let system = ModelSystem::new(request, &mut ctx).unwrap();
        let initial = system.initial_states(&ctx).unwrap()[0].clone();
        let relation = system
            .borrowed_relation(&initial, "Safe", &mut ctx)
            .unwrap()
            .unwrap();
        relation
            .root()
            .with_row_view(|row| {
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let mut scratch = ExpansionScratch::new(&mut []);
                let mut output = Capture {
                    ctx: &keys,
                    hint: 0,
                    edges: Vec::new(),
                };
                let expansion = relation.expand(row, &context, &mut ctx, &mut scratch, &mut output);
                let choices =
                    relation.visit_choices(&context, &mut ctx, |_, _| panic!("disabled choice"));
                assert!(output.edges.is_empty());
                if limit == 1 {
                    assert_eq!(
                        expansion.unwrap_err().limit(),
                        Some(ExpansionLimit::MaxCandidates)
                    );
                    assert_eq!(
                        choices.unwrap_err().limit(),
                        Some(ExpansionLimit::MaxCandidates)
                    );
                } else {
                    assert_eq!(expansion.unwrap().candidates, 2);
                    choices.unwrap();
                }
            })
            .unwrap();
    }
}

#[test]
#[trace("FR-1097-AC-9", "FR-226-AC-9", "FSpec-FR-804-AC-7")]
fn signed_result_chooses_the_numeric_minimum_before_zero() {
    let source = typed_world(
        "ix://filament/native/Boolean",
        "ix://test/borrowed-results/vRange",
        (-2, 1),
        "not hint",
        "self.v = 0 or (self.v = 1 and result = 0)",
        |_| {},
    );
    check(
        &source,
        0,
        [Answer::Signed(b"-2".to_vec()), Answer::Unsigned(0)],
    );
}

#[test]
#[trace("FR-1097-AC-9", "FR-226-AC-9", "FSpec-FR-804-AC-7")]
fn enum_result_uses_checked_rank_despite_reversed_document_order() {
    use fsl_semantics::model::intake::meaning;
    let ty = "ix://test/borrowed-results/Mode";
    let source = typed_world(
        ty,
        ty,
        (0, 2),
        "hint = M::Mode::Alpha",
        "self.v = 0 or (self.v = 1 and result != hint)",
        |doc| {
            let kind = json!({"module":"test/borrowed-results", "name":"variant_type"});
            doc["constructs"].as_array_mut().unwrap().push(json!({
                "kind":kind, "moduleVersion":"1.0.0",
                "construct":{"identity":"none","shape":"enumeration","members":{"variants":"required"},
                    "meaning":meaning::VARIANT_TYPE}
            }));
            // Model intake orders names by UTF-8 bytes, independently of this
            // document order. Alpha is rank 0, Zulu rank 1.
            let cases = ["Zulu","Alpha"].map(|name| json!({
                "identity":format!("ix://test/borrowed-results/variant/Mode-{name}"), "name":name,
                "origin":{"source":{"sourceIdentity":"ix://test/borrowed-results/spec",
                    "path":"spec.fspec","startLine":1,"startColumn":1}}
            }));
            doc["types"].as_array_mut().unwrap().push(json!({
                "identity":ty,"displayName":"Mode","kind":kind,"roles":[],"constraints":[],
                "extensions":[],"unknownPolicy":"reject","variants":cases,
                "origin":{"generated":{"generatorIdentity":ty,"generatorVersion":"1.0.0","inputIdentities":[ty]}}
            }));
        },
    );
    check(&source, 0, [Answer::Member(0), Answer::Member(1)]);
}
