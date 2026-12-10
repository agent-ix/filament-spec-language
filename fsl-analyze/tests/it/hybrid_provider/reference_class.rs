// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public reference-provider controls over original checked fixture packages.
//!
//! This child reuses the parent's real S1/S2/S3 fixture pipeline. No checker
//! classifier supplies an expected result or participates in the call under test.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::{Arc, OnceLock};

use filament_exact::{Cancel, CancelCause};
use fsl_hybrid_reference::{ReferenceProvider, MAX_SOLVER_STEPS, MAX_SOLVER_TIME, OPTION_DEFAULTS};
use fsl_replay::{
    ExpressionSite, HybridAnswer, HybridProvider, HybridSolveRequest, HybridVerdict, SolverBudget,
    UnsupportedConstruct,
};
use fsl_semantics::check::{CheckedFunctionRef, ModeIndex, VariableIndex};
use ix_trace_rs::trace;

use super::{class_unit, world_of, World};

/// The original package's wire identities and checked declarations, with only
/// the published provider defaults as the caller's resolved solver budget.
fn solve(world: &World, cancel: &Cancel) -> HybridAnswer {
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the original checked fixture emits");
    let wire = fsl_package::wire_id::WireGraph::read_package_bytes(emission.package().bytes())
        .expect("the emitted original package has wire identities");
    let graph = world.package.checker_record();
    let claim = &graph.hybrid_claims()[0];
    let model = &graph.hybrid_models()[claim.model.get()];
    let request = HybridSolveRequest {
        graph,
        wire: &wire,
        claim,
        model,
        budget: SolverBudget::from_request(None, None)
            .expect("no request overrides")
            .under_caller(Some(MAX_SOLVER_TIME), Some(MAX_SOLVER_STEPS))
            .expect("the published caller bounds"),
        options: OPTION_DEFAULTS
            .into_iter()
            .map(|(name, value)| (name.to_owned(), value.to_owned()))
            .collect::<BTreeMap<_, _>>(),
        deadline_ms: None,
        plan_schedule: None,
    };
    ReferenceProvider.solve(&request, cancel)
}

/// Preserve the existing C1–C6 oracle's Some/None meaning at the public
/// provider boundary. AC14 promises C5/C6 are not unsupported; it does not
/// prescribe their final solver verdict.
fn actual_gap(initial: &str, flow: &str, guard: &str) -> Option<UnsupportedConstruct> {
    let world = world_of(&class_unit(initial, flow, guard));
    match solve(&world, &Cancel::new()).verdict {
        HybridVerdict::Unsupported(construct) => Some(construct),
        _ => None,
    }
}

/// FR-1019-AC-14: the first construct outside the class is found in source
/// order (initial entries first), the outermost of nested constructs is
/// reported, a construct inside an expanded call is reported inside the
/// called function's body, and a rational coefficient and a Boolean `if`
/// stay inside the class.
#[trace("TC-2869", "FR-1019-AC-14")]
#[test]
fn reference_provider_preserves_the_literal_c1_through_c6_class_oracles() {
    let moving = ModeIndex::new(0);
    let v = Some(VariableIndex::new(0));
    // C1: the initial entry's `/`, not the later flow's.
    let c1 = actual_gap("v = 40 / 2 and a = 1", "-a / (1 + v)", "v = 0").expect("C1");
    assert_eq!(c1.form, "division");
    assert_eq!(c1.site, ExpressionSite::Initial { entry: 0 });
    assert_eq!(c1.term.term, vec![0, 1]);
    assert!(c1.term.body.is_empty());
    assert_eq!((c1.mode, c1.variable), (moving, None));
    // C2: the outer `/`, the first node of the pre-order walk.
    let c2 = actual_gap("v = 20 and a = 1", "-a / (1 + v / 2)", "v = 0").expect("C2");
    assert_eq!(c2.form, "division");
    assert_eq!(
        c2.site,
        ExpressionSite::Rate {
            mode: 0,
            variable: 0
        }
    );
    assert!(
        c2.term.term.is_empty() || c2.term.term == [0],
        "the outer quotient, not the inner: {:?}",
        c2.term
    );
    assert_eq!((c2.mode, c2.variable), (moving, v));
    // C3: the numeric `if`.
    let c3 = actual_gap("v = 20 and a = 1", "if v > 1 then -a else 0", "v = 0").expect("C3");
    assert_eq!(c3.form, "conditional");
    assert_eq!(
        c3.site,
        ExpressionSite::Rate {
            mode: 0,
            variable: 0
        }
    );
    assert!(c3.term.term.is_empty(), "{:?}", c3.term);
    assert_eq!((c3.mode, c3.variable), (moving, v));
    // C4: the `/` in `half`'s body, at its own node inside the function.
    let c4 = actual_gap("v = 20 and a = 1", "-a", "half(v, rational(2, 1)) <= 0").expect("C4");
    assert_eq!(c4.form, "division");
    assert_eq!(
        c4.site,
        ExpressionSite::Guard {
            mode: 0,
            transition: 0
        }
    );
    assert_eq!(c4.term.term, vec![0]);
    assert_eq!(c4.term.body.len(), 1, "inside half's body: {:?}", c4.term);
    assert_eq!((c4.mode, c4.variable), (moving, None));
    // C5 and C6 are inside the class.
    assert_eq!(
        actual_gap("v = 20 and a = 1", "-rational(1, 2) * a", "v = 0"),
        None
    );
    assert_eq!(
        actual_gap("v = 20 and a = 1", "-a", "if a > 1 then v = 0 else v <= 0"),
        None
    );
}

/// AC15's source order comes from Early's first flow block, even though Late
/// writes the equations in a different order.
#[trace("TC-2869", "FR-1019-AC-15")]
#[test]
fn reference_provider_uses_the_original_variable_declaration_order_in_both_directions() {
    for (early, variable) in [("v' = 1; a' = 1;", "v"), ("a' = 1; v' = 1;", "a")] {
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile p = \"filament.temporal.infinite-trace/v1\";\n\
             hybrid Order using p {{\n\
               initial {{ mode Early when {{ v = 20 and a = 1 }}; }}\n\
               mode Early invariant {{ v >= 0 }} flow {{ {early} }}\n\
               mode Late invariant {{ v >= 0 }} flow {{ a' = 1 / (1 + a); v' = -a / (1 + v); }}\n\
             }}\n\
             temporal Holds using p over (h: Order) clock \"model-time\"\n\
             on origin {{ always [0, 1] holds(h.v >= 0) }}\n"
        );
        let world = world_of(&text);
        let HybridVerdict::Unsupported(gap) = solve(&world, &Cancel::new()).verdict else {
            panic!("Late's division must be unsupported");
        };
        assert_eq!(gap.form, "division");
        assert_eq!(
            gap.site,
            ExpressionSite::Rate {
                mode: 1,
                variable: 0
            }
        );
        assert_eq!(gap.mode, ModeIndex::new(1));
        assert_eq!(gap.variable, Some(VariableIndex::new(0)));
        assert!(
            gap.term.term.is_empty(),
            "the outer quotient: {:?}",
            gap.term
        );
        assert!(gap.term.body.is_empty());
        assert_eq!(
            world.package.checker_record().hybrid_models()[0].variables[0]
                .name
                .as_str(),
            variable
        );
    }
}

/// FR1019 reads the class after nonrecursive call and let substitution.
/// Unused quotient syntax is visited during call preparation, but does not
/// occur in the resulting Boolean expression. A retained quotient does.
#[trace("FR-1019-AC-14", "FSpec-FR-193-AC-12")]
#[test]
fn reference_provider_substitutes_unused_arguments_and_lets_before_classifying() {
    let ignored_argument =
        format!(
        "{}\nfunction forget using p(unused: Rational[-100, 100; 1, 4]): Boolean pure {{ true }}\n",
        class_unit("v = 20 and a = 1", "-a", "forget(half(v, rational(2, 1))) and v = 0")
    );
    let unused_let = format!(
        "{}\nfunction forget using p(x: Rational[0, 20; 1, 2], d: Rational[2, 2; 1, 1]): Boolean pure {{ let unused = x / d in true }}\n",
        class_unit("v = 20 and a = 1", "-a", "forget(v, rational(2, 1)) and v = 0")
    );
    for text in [&ignored_argument, &unused_let] {
        let world = world_of(text);
        let cancel = Cancel::new();
        let _counting = cancel.count_charges();
        let answer = solve(&world, &cancel);
        assert!(
            !matches!(answer.verdict, HybridVerdict::Unsupported(_)),
            "{answer:?}"
        );
        assert!(
            cancel.charges() > 0,
            "the actual call preparation and reads poll the original handle"
        );
        assert_eq!(cancel.tripped(), None);
    }
    let retained = format!(
        "{}\nfunction retain using p(x: Rational[0, 20; 1, 2], d: Rational[2, 2; 1, 1]): Boolean pure {{ let held = x / d in held <= rational(0, 1) }}\n",
        class_unit("v = 20 and a = 1", "-a", "retain(v, rational(2, 1))")
    );
    let world = world_of(&retained);
    let HybridVerdict::Unsupported(gap) = solve(&world, &Cancel::new()).verdict else {
        panic!("the quotient retained by let substitution is outside the class");
    };
    assert_eq!(gap.form, "division");
    assert_eq!(
        gap.site,
        ExpressionSite::Guard {
            mode: 0,
            transition: 0
        }
    );
    assert!(gap.term.term.is_empty());
    assert_eq!(gap.term.body.len(), 1);
    assert_eq!(gap.term.body[0].0, CheckedFunctionRef::new(1));
    assert_eq!((gap.mode, gap.variable), (ModeIndex::new(0), None));
}

/// The slow/drag declarations are the existing checked replay fixture:
/// a nonrecursive drag body reaches slow's retained recursive call.
#[trace("FR-1019-AC-14", "FSpec-FR-193-AC-12")]
#[test]
fn reference_provider_names_the_recursive_call_in_the_original_drag_body() {
    let text = format!(
        "{}\n\
         function slow using v(s: Rational[-100, 100; 1, 1], n: Int[0, 9]):\
           Rational[-100, 100; 1, 1] pure decreases(n)\
           {{ if n > 0 and s > rational(0, 1) then slow(s, n - 1) else s }}\n\
         function drag using v(s: Rational[-100, 100; 1, 1]): Rational[-100, 100; 1, 1] pure\
           {{ slow(s, if s > rational(0, 1) then 1 else 2) }}\n",
        class_unit("v = 20 and a = 1", "-a", "drag(v) >= 0").replace(
            "profile p =",
            "profile v = \"filament.value.complete/v1\";\nprofile p ="
        )
    );
    let world = world_of(&text);
    let drag = CheckedFunctionRef::new(2);
    let body_call = world
        .package
        .checked()
        .functions()
        .function_state(drag.get())
        .expect("half, slow, drag occur in that source order")
        .body()
        .id()
        .index();
    let HybridVerdict::Unsupported(gap) = solve(&world, &Cancel::new()).verdict else {
        panic!("drag's recursive call must be outside the class");
    };
    assert_eq!(gap.form, "recursive-call");
    assert_eq!(
        gap.site,
        ExpressionSite::Guard {
            mode: 0,
            transition: 0
        }
    );
    assert_eq!(gap.term.term, vec![0]);
    assert_eq!(gap.term.body, vec![(drag, body_call)]);
    assert_eq!((gap.mode, gap.variable), (ModeIndex::new(0), None));
}

/// HybridSolveRequest has no Meter parameter. This public control asserts
/// only the prefix and exact cause of the original cancellation handle.
#[trace("FR-276-AC-7")]
#[test]
fn reference_provider_preserves_the_callers_cancel_prefix_and_actual_cause() {
    let world = world_of(&class_unit(
        "v = 20 and a = 1",
        "-a",
        "half(v, rational(2, 1)) <= 0",
    ));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let polls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&polls);
        let cancel = Cancel::observing(move || {
            if seen.fetch_add(1, Ordering::Relaxed) + 1 == 4 {
                weak.upgrade()
                    .expect("the caller owns the original slot")
                    .get()
                    .expect("the original token is installed")
                    .cancel(cause);
            }
        });
        slot.set(cancel.clone())
            .expect("one original cancellation handle");
        let _counting = cancel.count_charges();
        for _ in 0..3 {
            assert!(!cancel.poll());
        }
        assert_eq!(cancel.charges(), 3);
        let answer = solve(&world, &cancel);
        assert_eq!(
            cancel.charges(),
            4,
            "the provider retains the original counted prefix"
        );
        assert_eq!(polls.load(Ordering::Relaxed), 4);
        assert_eq!(cancel.tripped(), Some(cause));
        assert!(answer.certificate.is_none());
        assert!(
            matches!(answer.verdict, HybridVerdict::Solved(_)),
            "no class or proof artifact may survive cancellation: {answer:?}"
        );
    }
}
