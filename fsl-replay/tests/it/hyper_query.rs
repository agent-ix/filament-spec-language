// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 "Hyper self-composition queries": the scripts and refusals of
//! `encode_hyper_query` over ADR-023 section 8's vault.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::hyper::{CheckedStepMatch, StepLabel, StepMatch};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::smt::{encode_hyper_script, HyperScriptRequest, Measure, MonitorTable, Refusal};
use fsl_replay::{
    encode_hyper_query, HyperProductIdentity, HyperQuery, HyperQueryRequest, SmtEncodingLimits,
    SmtEncodingRefusal, SmtQueryKind,
};
use ix_trace_rs::trace;

use crate::script_search::{assert_unsat, assertions, nonlinear, operands, satisfiable};
use crate::vault_world::{
    bounds, ctx, non_interference, with_body, Build, World, EQUAL_INPUTS, FORALL_EXISTS, LIVENESS,
    MONITORED, SAVES_POWER, SECURE,
};

/// FR-176-AC-4's conjunct, which has no value on a joint step whose `a` step
/// is `step(0)`.
const DIVIDED: &str = "match { a.step.op = b.step.op and \
     a.step.Vault::step.i = b.step.Vault::step.i and \
     (if present(a.step.Vault::step.i) then remainder(value(a.step.Vault::step.i)) else 0) = 0 }";

const KERNEL_REMAINDER: &str = "function remainder using v(x: Integer): Integer pure { 1 mod x }\n";

/// A third conjunct that calls a declared function.
const CALLING: &str = "match { a.step.op = b.step.op and \
     a.step.Vault::step.i = b.step.Vault::step.i and Noop() }";

/// A match conjunct that compares the two traces' symbolic `widen` values.
const SYMBOLIC_INPUTS: &str = "match { a.step.op = b.step.op and \
     a.step.Vault::widen.n = b.step.Vault::widen.n }";

/// The vault, `matched` the `match` of its `NonInterference`.
fn secure(matched: &str) -> World {
    World::build(&["v"], false, &non_interference(matched, ""), &SECURE)
}

fn divided() -> World {
    World::build_with_kernel_function(
        &["v"],
        &non_interference(DIVIDED, ""),
        &SECURE,
        KERNEL_REMAINDER,
    )
}

fn instance(key: &str) -> Vec<(String, String)> {
    vec![("v".to_owned(), key.to_owned())]
}

/// `encode_hyper_query` over `world`'s clause and subject.
fn query(
    world: &World,
    key: &str,
    kind: SmtQueryKind,
    encoding: SmtEncodingLimits,
) -> Result<HyperQuery, SmtEncodingRefusal> {
    let subjects = [world.subject()];
    let instance = instance(key);
    encode_hyper_query(
        HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance: &instance,
            bounds: bounds(),
            encoding,
        },
        kind,
    )
}

/// Encode the S3 source-checked clause before package assembly.
fn source_script(
    world: &World,
    key: &str,
    kind: SmtQueryKind,
    encoding: SmtEncodingLimits,
) -> Result<Vec<u8>, SmtEncodingRefusal> {
    let subjects = [world.subject()];
    let instance = instance(key);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(bounds(), filament_eval::StorageLimits::default());
    encode_hyper_script(HyperScriptRequest {
        clause: &world.unassembled,
        subjects: &subjects,
        instance: &instance,
        ctx: &mut ctx,
        encoding,
        kind,
    })
}

fn script(world: &World, kind: SmtQueryKind) -> String {
    let query = query(world, "v", kind, SmtEncodingLimits::default()).expect("the request encodes");
    String::from_utf8(query.script).expect("a script is UTF-8")
}

/// The golden script `name`, recorded from the encoder of this requirement.
fn golden(name: &str) -> Vec<u8> {
    let path = format!(
        "{}/tests/golden/hyper_monitor/{name}.smt2",
        env!("CARGO_MANIFEST_DIR")
    );
    std::fs::read(&path).unwrap_or_else(|_| panic!("the golden file {path}"))
}

/// FR-315-AC-43: a body that is not `always` over a state predicate is read
/// through a monitor, and its scripts are byte-equal to the golden scripts
/// recorded from the encoder.
#[trace("TC-1264", "FR-315-AC-43")]
#[test]
fn a_monitored_body_gives_the_recorded_golden_scripts() {
    let world = World::build(&["v"], false, &with_body("", "", MONITORED), &SECURE);
    for (name, kind) in [
        ("secure-base-1", SmtQueryKind::InductionBase { depth: 1 }),
        ("secure-step-1", SmtQueryKind::InductionStep { depth: 1 }),
    ] {
        let first = script(&world, kind);
        assert_eq!(first, script(&world, kind), "{name}: byte-equal twice");
        assert_eq!(first.as_bytes(), golden(name).as_slice(), "{name}");
    }
}

// ---------------------------------------------------------------------------
// The script of FR-315-AC-7 and its relatives.
// ---------------------------------------------------------------------------

/// A component's step disjunct between copies of trace variable `t`: `step(i)`
/// sets `l` to `i`, and the stutter keeps both fields.
fn component(t: &str, step: Option<u8>) -> String {
    match step {
        Some(i) => format!("(and (= s1.{t}.v.l {i}) (= s1.{t}.v.h s0.{t}.v.h))"),
        None => format!("(and (= s1.{t}.v.h s0.{t}.v.h) (= s1.{t}.v.l s0.{t}.v.l))"),
    }
}

fn joint(first: Option<u8>, second: Option<u8>) -> String {
    format!("(and {} {})", component("a", first), component("b", second))
}

/// The step assertion's disjuncts: the one assertion that is a disjunction of
/// joint disjuncts.
fn joint_steps(script: &str) -> Vec<String> {
    let steps: Vec<_> = assertions(script)
        .into_iter()
        .filter(|assertion| assertion.starts_with("(or (and (and (= s1.a.v.l"))
        .collect();
    assert_eq!(steps.len(), 1, "one step assertion: {script}");
    operands(&steps[0])
}

/// FR-315-AC-7: the declarations, the two initial-state predicates and the
/// three joint disjuncts `μ_U` keeps; without the `match`, all nine.
#[trace("TC-1120", "FR-315-AC-7")]
#[test]
fn the_base_query_declares_the_copies_and_keeps_the_matched_joint_steps() {
    let world = secure(EQUAL_INPUTS);
    let kind = SmtQueryKind::InductionBase { depth: 1 };
    let text = script(&world, kind);
    assert_eq!(text, script(&world, kind), "byte-equal twice");
    let declared: Vec<&str> = text
        .lines()
        .filter_map(|line| line.strip_prefix("(declare-const "))
        .collect();
    let expected = [
        "s0.a.v.h", "s0.a.v.l", "s0.b.v.h", "s0.b.v.l", "s1.a.v.h", "s1.a.v.l", "s1.b.v.h",
        "s1.b.v.l",
    ];
    assert_eq!(
        declared,
        expected.map(|name| format!("{name} Int)")),
        "{text}"
    );
    let initial = |t: &str| {
        format!(
            "(or (and (= s0.{t}.v.h 0) (= s0.{t}.v.l 0)) (and (= s0.{t}.v.h 1) (= s0.{t}.v.l 0)))"
        )
    };
    let asserted = assertions(&text);
    let first = asserted
        .iter()
        .position(|assertion| *assertion == initial("a"))
        .expect("a's initial-state predicate");
    assert_eq!(asserted[first + 1], initial("b"), "then b's");
    assert_eq!(
        joint_steps(&text),
        [
            joint(Some(0), Some(0)),
            joint(Some(1), Some(1)),
            joint(None, None)
        ]
    );
    assert!(!text.contains("(*") && !text.contains("mod"), "linear");
    assert!(!text.contains("m0"), "no monitor");

    let unmatched = script(&secure(""), kind);
    let all = joint_steps(&unmatched);
    assert_eq!(all.len(), 9);
    assert_eq!(all[0], joint(Some(0), Some(0)));
    assert_eq!(all[8], joint(None, None));
}

/// FR-315-AC-8: the step query asserts no initial-state predicate, the
/// property at position 0, pairwise distinct joint states and the violation
/// at the last position; a fairness set changes nothing.
#[trace("TC-1120", "FR-315-AC-8")]
#[test]
fn the_step_query_asserts_the_property_distinctness_and_the_violation() {
    let world = secure(EQUAL_INPUTS);
    let one = script(&world, SmtQueryKind::InductionStep { depth: 1 });
    let asserted = assertions(&one);
    assert!(
        !asserted
            .iter()
            .any(|a| a.starts_with("(or (and (= s0.a.v.h")),
        "no initial-state predicate: {one}"
    );
    let distinct = "(not (and (= s1.a.v.h s0.a.v.h) (= s1.a.v.l s0.a.v.l) \
         (= s1.b.v.h s0.b.v.h) (= s1.b.v.l s0.b.v.l)))";
    let at = asserted
        .iter()
        .position(|a| a == distinct)
        .expect("positions 0 and 1 are distinct");
    assert_eq!(asserted[at + 1], "(not (not (= s0.a.v.l s0.b.v.l)))");
    assert_eq!(asserted[at + 2], "(not (= s1.a.v.l s1.b.v.l))");

    let two = script(&world, SmtQueryKind::InductionStep { depth: 2 });
    let pairs = assertions(&two)
        .iter()
        .filter(|a| a.starts_with("(not (and (= s"))
        .count();
    assert_eq!(pairs, 3, "positions 0, 1 and 2 are pairwise distinct");

    let fair = World::build(
        &["v"],
        false,
        &non_interference(EQUAL_INPUTS, "fair weak V::Vault::step;"),
        &SECURE,
    );
    for kind in [
        SmtQueryKind::InductionBase { depth: 1 },
        SmtQueryKind::InductionStep { depth: 1 },
    ] {
        assert_eq!(script(&world, kind), script(&fair, kind), "{kind:?}");
    }
}

/// FR-315-AC-9: a tuple on which `μ_U` is undefined stays a joint disjunct,
/// and holding between copies 0 and 1 it is a definedness failure at
/// position 1, so the negated property holds.
#[trace("TC-1120", "FR-315-AC-9")]
#[test]
fn an_undefined_match_is_kept_and_is_a_definedness_failure() {
    let world = divided();
    let text = script(&world, SmtQueryKind::InductionBase { depth: 1 });
    let steps = joint_steps(&text);
    assert_eq!(steps.len(), 3);
    assert_eq!(steps[0], joint(Some(0), Some(0)));
    let negated = assertions(&text).pop().expect("the negated property");
    assert!(
        operands(&negated).contains(&steps[0]),
        "the undefined tuple is a disjunct of the negated property: {negated}"
    );
    assert!(!operands(&negated).contains(&steps[1]), "{negated}");
}

/// An edge whose `match` is undefined is a violation of the step it takes,
/// whatever state it reaches: `step(0)` from a state with `l = 0` returns to
/// that state, and the step query must still admit it. Distinctness of the
/// last joint state covers state violations only.
#[trace("TC-1120", "FR-315-AC-8", "FR-315-AC-9")]
#[test]
fn an_undefined_match_on_a_repeated_state_stays_in_the_step_query() {
    let text = script(&divided(), SmtQueryKind::InductionStep { depth: 1 });
    let pins: String = ["a.v.h", "a.v.l", "b.v.h", "b.v.l"]
        .iter()
        .map(|field| format!("(assert (= s0.{field} 0))\n(assert (= s1.{field} 0))\n"))
        .collect();
    assert!(
        satisfiable(&text.replace("(check-sat)", &format!("{pins}(check-sat)"))),
        "{text}"
    );
}

/// FR-315-AC-11: over the secure vault the base and step queries are
/// unsatisfiable; over a vault whose post clause is `self.l = self.h` the base
/// query is satisfiable.
#[trace("TC-1120", "FR-315-AC-11")]
#[test]
fn the_secure_vault_is_inductive_and_the_leaky_vault_has_a_matched_bad_prefix() {
    let world = secure(EQUAL_INPUTS);
    for kind in [
        SmtQueryKind::InductionBase { depth: 1 },
        SmtQueryKind::InductionStep { depth: 1 },
    ] {
        assert_unsat(&script(&world, kind));
    }
    let leaky = World::build(
        &["v"],
        false,
        &non_interference(EQUAL_INPUTS, ""),
        &Build {
            post: "self.l = self.h",
            ..SECURE
        },
    );
    let base = script(&leaky, SmtQueryKind::InductionBase { depth: 1 });
    assert!(satisfiable(&base));
    // The bad prefix is the one the requirement names: from the initial tuple
    // `((0, 0), (1, 0))` the matched step sets `l` to `h` in each copy, so
    // the copies' `l` differ at position 1; from equal highs they cannot.
    let pinned = |values: &[(&str, u8)]| -> String {
        let pins: String = values
            .iter()
            .map(|(name, value)| format!("(assert (= {name} {value}))\n"))
            .collect();
        base.replace("(check-sat)", &format!("{pins}(check-sat)"))
    };
    assert!(satisfiable(&pinned(&[
        ("s0.a.v.h", 0),
        ("s0.a.v.l", 0),
        ("s0.b.v.h", 1),
        ("s0.b.v.l", 0),
        ("s1.a.v.l", 0),
        ("s1.b.v.l", 1),
    ])));
    assert!(!satisfiable(&pinned(&[("s0.a.v.h", 0), ("s0.b.v.h", 0)])));
}

/// FR-487-AC-7: the step query asserts the property at position 0 as
/// `(= s0.a.v.l s0.b.v.l)` and its violation at position 1 over `s1.a.v.l`
/// and `s1.b.v.l`.
#[trace("TC-1264", "FR-487-AC-7")]
#[test]
fn the_atom_is_read_from_its_checked_condition_in_each_component() {
    let world = secure(EQUAL_INPUTS);
    let text = script(&world, SmtQueryKind::InductionStep { depth: 1 });
    let asserted = assertions(&text);
    assert!(
        asserted.contains(&"(not (not (= s0.a.v.l s0.b.v.l)))".to_owned()),
        "{text}"
    );
    assert!(
        asserted.contains(&"(not (= s1.a.v.l s1.b.v.l))".to_owned()),
        "{text}"
    );
    let base = script(&world, SmtQueryKind::InductionBase { depth: 1 });
    assert_eq!(
        joint_steps(&base),
        [
            joint(Some(0), Some(0)),
            joint(Some(1), Some(1)),
            joint(None, None)
        ]
    );
}

// ---------------------------------------------------------------------------
// Refusals.
// ---------------------------------------------------------------------------

fn refusal_of(world: &World, kind: SmtQueryKind) -> SmtEncodingRefusal {
    query(world, "v", kind, SmtEncodingLimits::default()).expect_err("the request refuses")
}

fn binding(world: &World) -> fsl_eval::hyper::ParameterBinding {
    let system = ModelSystem::new(world.subject().simulation, &mut ctx()).expect("admits");
    let parameter = &world.clause().parameters()[0];
    let instance = system
        .instances(
            &filament_exact::ValueType::Reference(parameter.object().clone()),
            bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("lists")
        .into_iter()
        .next()
        .expect("the universe holds one vault");
    fsl_eval::hyper::ParameterBinding {
        parameter: parameter.name().to_owned(),
        instance,
    }
}

/// The `step(0)` and `step(1)` transitions out of the first initial state.
fn steps(world: &World) -> (ModelTransition, ModelTransition) {
    let system = ModelSystem::new(world.subject().simulation, &mut ctx()).expect("admits");
    let state = system
        .try_initial(&mut ctx())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let mut found = [None, None];
    for (transition, _) in system
        .successors(&state, &mut ctx())
        .expect("expands")
        .successors
    {
        let [argument] = transition.arguments() else {
            continue;
        };
        if argument.contains("\"value\":\"0\"") {
            found[0] = Some(transition);
        } else if argument.contains("\"value\":\"1\"") {
            found[1] = Some(transition);
        }
    }
    let [Some(zero), Some(one)] = found else {
        panic!("step(0) and step(1) are enabled");
    };
    (zero, one)
}

/// FR-315-AC-10: each request is refused with the code and locus given.
#[trace("TC-1120", "FR-315-AC-10")]
#[test]
fn each_refusal_names_its_code_and_construct() {
    let base = SmtQueryKind::InductionBase { depth: 1 };

    let hp3 = World::new(&["v"], false, FORALL_EXISTS);
    assert_eq!(refusal_of(&hp3, base).code(), Some("hyper-form"));

    let liveness = World::new(&["v"], false, LIVENESS);
    assert_eq!(refusal_of(&liveness, base).code(), Some("hyper-body"));

    let world = secure(EQUAL_INPUTS);
    assert_eq!(
        refusal_of(&world, SmtQueryKind::Unrolling { depth: 1 }).code(),
        Some("query-kind")
    );

    let saves = World::new(&["v"], true, SAVES_POWER);
    let subjects = [saves.subject()];
    let both = vec![
        ("d".to_owned(), "v".to_owned()),
        ("e".to_owned(), "v".to_owned()),
    ];
    let refusal = encode_hyper_query(
        HyperQueryRequest {
            clause: saves.clause(),
            subjects: &subjects,
            instance: &both,
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        base,
    )
    .expect_err("one subject for two aliases");
    assert_eq!(refusal.code(), Some("subject-binding"));
    assert!(refusal.to_string().contains("`N`"), "{refusal}");
}

/// FR-315-AC-47: `HyperProductIdentity::of` identifies a request whose
/// `match` calls a declared function, since it evaluates no `μ_U` conjunct.
///
/// The `match-conjunct` refusal at a conjunct the evaluator cannot finish was
/// reached by a work-unit budget that covered the leading conjuncts and no
/// more. The kernel has no work counter, so that refusal is no longer
/// reachable through `encode_hyper_query`; a stop inside a conjunct is covered
/// at the matcher by
/// `a_stop_inside_a_match_conjunct_is_incomplete_never_a_reading`.
#[trace("TC-1120", "FR-315-AC-47")]
#[test]
fn a_calling_conjunct_does_not_stop_the_identity_of_its_request() {
    let calling = secure(CALLING);
    let subjects = [calling.subject()];
    let instance = instance("v");
    HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: calling.clause(),
            subjects: &subjects,
            instance: &instance,
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    )
    .expect("identified");
}

/// FR-487: a stop inside a `match` conjunct (here a cancellation at the first
/// dispatch) is `MatchIncomplete`, carrying the kernel's stop; it is neither a
/// matched joint step nor an unmatched one.
#[trace("TC-1264", "FR-487-AC-8")]
#[test]
fn a_stop_inside_a_match_conjunct_is_incomplete_never_a_reading() {
    let world = secure(CALLING);
    let (zero, _) = steps(&world);
    let labels = [StepLabel::Operation(&zero), StepLabel::Operation(&zero)];
    let stopped = filament_eval::StopAtStep {
        step: std::num::NonZeroU64::MIN,
        cause: filament_exact::CancelCause::Requested,
    };
    let mut stopping = ctx().stopping_at(stopped);
    let evaluator_clause = world.clause();
    let reading = CheckedStepMatch::new(world.package(), evaluator_clause).universal(
        &[binding(&world)],
        &labels,
        &mut stopping,
    );
    assert!(
        matches!(
            &reading,
            Err(incomplete)
                if incomplete.stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "{reading:?}"
    );
}

/// FR-315-AC-48: a body whose divisors are not literals is refused
/// `out-of-fragment` at the atom's site naming the component copy; the
/// scripts of FR-315-AC-7, AC-9 and AC-43 are in the fragment the checker
/// reads.
#[trace("TC-1120", "FR-315-AC-48")]
#[test]
fn a_divisor_outside_the_fragment_is_refused_after_the_match_conjuncts() {
    let body = "always holds(remainder(1 - v.h @ a) = remainder(1 - v.h @ b))";
    let world = World::build_with_kernel_function(
        &["v"],
        &with_body(EQUAL_INPUTS, "", body),
        &SECURE,
        KERNEL_REMAINDER,
    );
    for kind in [
        SmtQueryKind::InductionBase { depth: 1 },
        SmtQueryKind::InductionStep { depth: 1 },
    ] {
        let refusal = refusal_of(&world, kind);
        assert_eq!(refusal.code(), Some("out-of-fragment"), "{refusal}");
        let text = refusal.to_string();
        assert!(text.contains("`hyper 0 holds "), "{text}");
        assert!(
            text.contains("component `a`") || text.contains("component `b`"),
            "{text}"
        );
        assert_eq!(refusal, refusal_of(&world, kind));
    }

    // The scripts of AC-7, AC-9 and AC-43 are linear and the checker reads
    // them to the answers the vault has: the secure vault is unsat, and the
    // base query of the divided `match` is sat by the undefined `step(0)`
    // tuple of AC-9, and the monitored body with an empty `match` pairs
    // steps that differ, so it is sat too.
    for (text, expected) in [
        (
            script(
                &secure(EQUAL_INPUTS),
                SmtQueryKind::InductionBase { depth: 1 },
            ),
            false,
        ),
        (
            script(&divided(), SmtQueryKind::InductionBase { depth: 1 }),
            true,
        ),
        (
            script(
                &World::build(&["v"], false, &with_body("", "", MONITORED), &SECURE),
                SmtQueryKind::InductionBase { depth: 1 },
            ),
            true,
        ),
    ] {
        assert!(!nonlinear(&text), "{text}");
        assert_eq!(satisfiable(&text), expected, "{text}");
    }
    // A divisor that is not a literal is what the detector sees as outside
    // linear arithmetic.
    assert!(nonlinear("(assert (= (mod 1 s0.a.v.h) 1))"));
    assert!(nonlinear("(assert (= (* s0.a.v.h s0.b.v.h) 1))"));
    assert!(!nonlinear("(assert (= (mod s0.a.v.h 2) (* 2 s0.b.v.h)))"));
}

/// FR-315-AC-46/73: the finite package-form `μ_U` evaluations of the nine
/// tuples each read complete, and the request encodes for each kind, depth
/// and instance.
///
/// The universe holds only the instance's vault (`{v}`, or `{w}` for the
/// request at `w`), not FR-315-AC-12's `{v, w}`: with two vaults each
/// component has more disjuncts and the count is not nine. The charge count
/// the AC states (work units and admissions of a `universal` call) is not
/// asserted: the kernel has no work counter.
#[trace("TC-1120", "TC-900", "FR-315-AC-46", "FR-315-AC-73")]
#[test]
fn the_nine_tuples_read_complete_and_the_request_encodes() {
    for key in ["v", "w"] {
        let world = World::build(&[key], false, &non_interference(EQUAL_INPUTS, ""), &SECURE);
        let (zero, one) = steps(&world);
        let labels = [
            StepLabel::Operation(&zero),
            StepLabel::Operation(&one),
            StepLabel::Stutter,
        ];
        let evaluator_clause = world.clause();
        let matcher = CheckedStepMatch::new(world.package(), evaluator_clause);
        let bound = [binding_for(&world, key)];
        let mut read = ctx();
        for first in labels {
            for second in labels {
                matcher
                    .universal(&bound, &[first, second], &mut read)
                    .expect("complete");
            }
        }
        for kind in [
            SmtQueryKind::InductionBase { depth: 1 },
            SmtQueryKind::InductionBase { depth: 3 },
            SmtQueryKind::InductionStep { depth: 1 },
        ] {
            query(&world, key, kind, SmtEncodingLimits::default())
                .unwrap_or_else(|refusal| panic!("{key} {kind:?}: {refusal:?}"));
        }
    }
}

fn binding_for(world: &World, key: &str) -> fsl_eval::hyper::ParameterBinding {
    let bound = binding(world);
    assert_eq!(bound.instance.key, key);
    bound
}

/// FR-315-AC-43: `max_monitor_states` 1 refuses `too-large` naming
/// `monitor-states`.
#[trace("TC-1264", "FR-315-AC-43")]
#[test]
fn a_monitor_over_the_state_limit_is_too_large() {
    let world = World::build(&["v"], false, &with_body("", "", MONITORED), &SECURE);
    let encoding = SmtEncodingLimits {
        max_monitor_states: 1,
        ..SmtEncodingLimits::default()
    };
    let refusal = query(
        &world,
        "v",
        SmtQueryKind::InductionBase { depth: 1 },
        encoding,
    )
    .expect_err("too many monitor states");
    assert!(
        matches!(
            refusal,
            SmtEncodingRefusal::Refused(Refusal::TooLarge {
                measure: Measure::MonitorStates,
                ..
            })
        ),
        "{refusal:?}"
    );
}

/// FR-315-AC-50: the table of the hyper body is the constructor's table of
/// the same formula, with the numbering of the TP-3 item of FR-315-AC-45.
#[trace("TC-1264", "FR-315-AC-50")]
#[test]
fn the_hyper_body_table_is_the_constructors_table() {
    let world = World::build(&["v"], false, &with_body("", "", MONITORED), &SECURE);
    let limits = SmtEncodingLimits::default();
    let evaluator_clause = world.clause();
    let table = MonitorTable::over(
        evaluator_clause.formula(),
        evaluator_clause.profile(),
        limits.max_monitor_atoms,
        limits.max_monitor_states,
    )
    .expect("tabulates");
    assert_eq!(table.atoms().len(), 2);
    assert_eq!((table.states(), table.initial()), (3, 0));
    assert!(table.rejecting().is_some());
    let moves: Vec<(usize, u64, usize)> = table
        .moves()
        .iter()
        .map(|step| (step.from, step.letter, step.to))
        .collect();
    assert_eq!(moves, IMPLIES_ALWAYS_MOVES);
}

/// The numbered moves of `always (A implies always B)` over two atoms.
const IMPLIES_ALWAYS_MOVES: [(usize, u64, usize); 12] = [
    (0, 0, 0),
    (0, 1, 1),
    (0, 2, 0),
    (0, 3, 2),
    (1, 0, 1),
    (1, 1, 1),
    (1, 2, 1),
    (1, 3, 1),
    (2, 0, 1),
    (2, 1, 1),
    (2, 2, 2),
    (2, 3, 2),
];

// ---------------------------------------------------------------------------
// TC-1190: the encoder half of the identity and its four first refusals.
// ---------------------------------------------------------------------------

/// `of` and `encode_hyper_query` over one request.
fn both(
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    subjects: &[fsl_eval::model_subject::ModelSubject<'_>],
    instance: &[(String, String)],
) -> (
    Result<HyperProductIdentity, SmtEncodingRefusal>,
    Result<HyperQuery, SmtEncodingRefusal>,
) {
    let identity = HyperProductIdentity::of(
        &HyperQueryRequest {
            clause,
            subjects,
            instance,
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    );
    let query = encode_hyper_query(
        HyperQueryRequest {
            clause,
            subjects,
            instance,
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        SmtQueryKind::InductionBase { depth: 1 },
    );
    (identity, query)
}

/// FR-315-AC-12: the base and step queries of one request carry equal
/// identities, each equal to `HyperProductIdentity::of`.
#[trace("TC-1190", "FR-315-AC-12")]
#[test]
fn every_query_of_a_request_carries_the_identity_of_the_request() {
    let world = World::build(
        &["v", "w"],
        false,
        &non_interference(EQUAL_INPUTS, ""),
        &SECURE,
    );
    let subjects = [world.subject()];
    let identity = HyperProductIdentity::of(
        &HyperQueryRequest {
            clause: world.clause(),
            subjects: &subjects,
            instance: &instance("v"),
            bounds: bounds(),
            encoding: SmtEncodingLimits::default(),
        },
        &mut ctx(),
    )
    .expect("identified");
    for kind in [
        SmtQueryKind::InductionBase { depth: 1 },
        SmtQueryKind::InductionStep { depth: 1 },
        SmtQueryKind::InductionStep { depth: 2 },
    ] {
        let query = query(&world, "v", kind, SmtEncodingLimits::default()).expect("encodes");
        assert_eq!(query.product, identity, "{kind:?}");
        assert_eq!(query.kind, kind);
    }
}

/// FR-315-AC-13: the requests `of` refuses are refused with the same
/// refusal by `encode_hyper_query`, before any other check.
#[trace("TC-1190", "FR-315-AC-13")]
#[test]
fn the_encoder_refuses_what_the_identity_refuses_in_the_same_words() {
    let plain = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    let subjects = [plain.subject()];
    for (bad, code) in [
        (Vec::new(), "instance-binding"),
        (instance("x"), "instance-binding"),
    ] {
        let (identity, query) = both(plain.clause(), &subjects, &bad);
        let refusal = identity.expect_err("refused");
        assert_eq!(refusal.code(), Some(code));
        assert_eq!(query.expect_err("refused"), refusal);
    }
    let hp3 = World::new(&["v"], false, FORALL_EXISTS);
    let (identity, query) = both(hp3.clause(), &[hp3.subject()], &[]);
    let refusal = identity.expect_err("refused");
    assert_eq!(refusal.code(), Some("hyper-form"));
    assert_eq!(query.expect_err("refused"), refusal);

    let liveness = World::new(&["v"], false, LIVENESS);
    let (identity, query) = both(liveness.clause(), &[liveness.subject()], &[]);
    let refusal = identity.expect_err("refused");
    assert_eq!(refusal.code(), Some("instance-binding"));
    assert_eq!(query.expect_err("refused"), refusal);

    let saves = World::new(&["v"], true, SAVES_POWER);
    let pairs = vec![
        ("d".to_owned(), "v".to_owned()),
        ("e".to_owned(), "v".to_owned()),
    ];
    let elsewhere = World::new(&["v"], true, SAVES_POWER);
    for subjects in [
        vec![saves.subject()],
        vec![saves.subject(), elsewhere.subject()],
    ] {
        let (identity, query) = both(saves.clause(), &subjects, &pairs);
        let refusal = identity.expect_err("refused");
        assert_eq!(refusal.code(), Some("subject-binding"));
        assert_eq!(query.expect_err("refused"), refusal);
    }
}

/// FR-315-AC-49: the clause as S3 checked it names `product-identity` in
/// both calls; the assembled clause is identified.
#[trace("TC-1190", "FR-315-AC-49")]
#[test]
fn an_unassembled_clause_is_refused_by_the_encoder_too() {
    let world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    let (identity, query) = both(&world.unassembled, &[world.subject()], &instance("v"));
    let refusal = identity.expect_err("refused");
    assert_eq!(refusal.code(), Some("product-identity"));
    assert_eq!(query.expect_err("refused"), refusal);
    let (identity, query) = both(world.clause(), &[world.subject()], &instance("v"));
    assert_eq!(
        query.expect("encodes").product,
        identity.expect("identified")
    );
}

/// FR-315-AC-51: a subject FR-120 does not admit is identified, and then
/// refused `subject-binding` at its alias by the encoder, after the four
/// identity checks and before `hyper-body`.
#[trace("TC-1190", "FR-315-AC-51")]
#[test]
fn a_subject_that_fr_120_does_not_admit_is_refused_at_its_alias() {
    let world = secure(EQUAL_INPUTS);
    let (identity, query) = both(
        world.clause(),
        &[world.unadmitted_subject()],
        &instance("v"),
    );
    identity.expect("the identity is returned");
    let refusal = query.expect_err("the subject is not admitted");
    assert_eq!(refusal.code(), Some("subject-binding"));
    assert!(refusal.to_string().contains("`V`"), "{refusal}");

    // Before `hyper-body`: a liveness body over the same subject.
    let liveness = World::build(&["v"], false, LIVENESS, &SECURE);
    let (identity, query) = both(
        liveness.clause(),
        &[liveness.unadmitted_subject()],
        &instance("v"),
    );
    identity.expect("identified");
    assert_eq!(query.expect_err("refused").code(), Some("subject-binding"));
}

/// FR-315-AC-52: a parameter that names an alias the clause does not have is
/// a fault in both calls, not `instance-binding`.
#[trace("TC-1190", "FR-315-AC-52")]
#[test]
fn an_unknown_alias_is_the_same_fault_in_both_calls() {
    let world = secure(EQUAL_INPUTS);
    let altered = crate::altered_clause::with_parameter_alias(world.clause(), "Z");
    let (identity, query) = both(&altered, &[world.subject()], &instance("v"));
    let fault = identity.expect_err("a fault");
    assert!(
        matches!(
            &fault,
            SmtEncodingRefusal::Fault(fault)
                if fault.stage() == "smt-encoding"
                    && fault.invariant() == "a parameter names an alias of the clause"
        ),
        "{fault:?}"
    );
    assert_eq!(query.expect_err("a fault"), fault);
}

/// FR-315-AC-59: a universe key that no initial state admits is not an
/// instance; with an empty `initial` list every universe key is accepted,
/// since the item settles `NoInitialState`.
#[trace("TC-3219", "FR-315-AC-59")]
#[test]
fn a_key_no_initial_state_admits_is_no_instance_binding() {
    let mut world = World::new(&["v"], false, &non_interference(EQUAL_INPUTS, ""));
    world.universe.push("w".to_owned());
    let identify = |world: &World, key: &str| {
        HyperProductIdentity::of(
            &HyperQueryRequest {
                clause: world.clause(),
                subjects: &[world.subject()],
                instance: &instance(key),
                bounds: bounds(),
                encoding: SmtEncodingLimits::default(),
            },
            &mut ctx(),
        )
    };
    identify(&world, "v").expect("`v` is identified");
    let refusal = identify(&world, "w").expect_err("no initial state admits `w`");
    assert_eq!(refusal.code(), Some("instance-binding"), "{refusal}");
    assert!(refusal.to_string().contains("`v`"), "{refusal}");

    let empty = world.without_initial_states();
    identify(&empty, "v").expect("an empty initial list accepts the key");
    identify(&empty, "w").expect("and every other key of the universe");
}

// ---------------------------------------------------------------------------
// `too-large` of the hyper product.
// ---------------------------------------------------------------------------

fn too_large(refusal: &SmtEncodingRefusal) -> (Measure, u64, u64) {
    match refusal {
        SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure,
            value,
            limit,
            ..
        }) => (*measure, *value, *limit),
        other => panic!("expected too-large, got {other:?}"),
    }
}

fn limited(encoding: SmtEncodingLimits, world: &World) -> SmtEncodingRefusal {
    query(
        world,
        "v",
        SmtQueryKind::InductionBase { depth: 1 },
        encoding,
    )
    .expect_err("the limit refuses")
}

/// FR-315-AC-10: `applications` counts the joint disjuncts the match keeps
/// (three of the nine tuples of the vault), not the component applications
/// (two), so `max_applications` 1 refuses on 3; and `constants` and
/// `monitor-atoms` refuse with the values of the product.
#[trace("TC-1120", "FR-315-AC-10")]
#[test]
fn the_hyper_limits_count_the_product() {
    let world = secure(EQUAL_INPUTS);
    let applications = SmtEncodingLimits {
        max_applications: 1,
        ..SmtEncodingLimits::default()
    };
    assert_eq!(
        too_large(&limited(applications, &world)),
        (Measure::Applications, 3, 1)
    );
    // Four fields (`h` and `l`, two copies each) at two positions, per
    // trace variable.
    let constants = SmtEncodingLimits {
        max_constants: 1,
        ..SmtEncodingLimits::default()
    };
    let (measure, value, limit) = too_large(&limited(constants, &world));
    assert_eq!((measure, limit), (Measure::Constants, 1));
    assert_eq!(value % 2, 0, "{value}: one count per trace variable");
    let monitored = World::build(&["v"], false, &with_body("", "", MONITORED), &SECURE);
    let atoms = SmtEncodingLimits {
        max_monitor_atoms: 1,
        ..SmtEncodingLimits::default()
    };
    assert_eq!(
        too_large(&limited(atoms, &monitored)).0,
        Measure::MonitorAtoms
    );
}

/// FR-315-AC-7 over two aliases: `SavesPower` with disjoint universes
/// encodes, each trace variable reading its own alias's subject. Alias `V`'s
/// subject holds the vaults `n` and `v` and alias `N`'s holds `m` and `v`, so
/// the same layout index names different objects in the two components.
#[trace("TC-1120", "FR-315-AC-7")]
#[test]
fn two_aliases_with_disjoint_universes_encode_per_component() {
    let world = World::two_aliases(
        SAVES_POWER,
        &Build {
            reset: true,
            ..SECURE
        },
    );
    let subjects = [world.subject(), world.subject_n()];
    let encode = |instance: &[(String, String)], kind| {
        encode_hyper_query(
            HyperQueryRequest {
                clause: world.clause(),
                subjects: &subjects,
                instance,
                bounds: bounds(),
                encoding: SmtEncodingLimits::default(),
            },
            kind,
        )
    };
    let instance = vec![
        ("d".to_owned(), "v".to_owned()),
        ("e".to_owned(), "m".to_owned()),
    ];
    let script_of = |kind| {
        String::from_utf8(encode(&instance, kind).expect("two aliases encode").script)
            .expect("a script is UTF-8")
    };

    // Per-component layouts: each variable declares its own subject's objects.
    let base = script_of(SmtQueryKind::InductionBase { depth: 1 });
    let declared: Vec<&str> = base
        .lines()
        .filter_map(|line| line.strip_prefix("(declare-const "))
        .filter_map(|rest| rest.strip_suffix(" Int)"))
        .collect();
    let expected: Vec<String> = [0, 1]
        .into_iter()
        .flat_map(|position| {
            [("s", ["n", "v"]), ("n", ["m", "v"])]
                .into_iter()
                .flat_map(move |(t, objects)| {
                    objects.into_iter().flat_map(move |object| {
                        ["h", "l"].map(|field| format!("s{position}.{t}.{object}.{field}"))
                    })
                })
        })
        .collect();
    assert_eq!(declared, expected);

    // Slot binding: `d` is `v` read in `s`'s copy, `e` is `m` read in `n`'s.
    assert!(
        assertions(&base)
            .iter()
            .any(|text| text == "(or (not (= s0.s.v.l s0.n.m.l)) (not (= s1.s.v.l s1.n.m.l)))"),
        "{base}"
    );
    let step = script_of(SmtQueryKind::InductionStep { depth: 1 });
    for text in [
        "(not (not (= s0.s.v.l s0.n.m.l)))",
        "(not (= s1.s.v.l s1.n.m.l))",
    ] {
        assert!(
            assertions(&step).iter().any(|found| found == text),
            "{step}"
        );
    }
    for text in [&base, &step] {
        assert!(
            !text.contains("s0.s.m.") && !text.contains("s0.n.n."),
            "{text}"
        );
    }

    // Alias mapping: each joint disjunct holds a disjunct of `s` over `s`'s
    // constants and then one of `n` over `n`'s.
    let steps: Vec<_> = assertions(&base)
        .into_iter()
        .filter(|text| text.starts_with("(or (and (and (= s1.s."))
        .collect();
    assert_eq!(steps.len(), 1, "{base}");
    let disjuncts = operands(&steps[0]);
    assert!(!disjuncts.is_empty());
    for disjunct in disjuncts {
        let parts = operands(&disjunct);
        let [first, second] = &parts[..] else {
            panic!("two components: {disjunct}");
        };
        assert!(
            first.contains("s1.s.") && !first.contains("s1.n.") && !first.contains("s0.n."),
            "{first}"
        );
        assert!(
            second.contains("s1.n.") && !second.contains("s1.s.") && !second.contains("s0.s."),
            "{second}"
        );
    }

    // The parameter's universe is its own alias's: `n` is a vault of alias
    // `V`'s subject, not of `N`'s.
    let wrong = vec![
        ("d".to_owned(), "v".to_owned()),
        ("e".to_owned(), "n".to_owned()),
    ];
    let refusal = encode(&wrong, SmtQueryKind::InductionBase { depth: 1 })
        .expect_err("`n` is not in alias N's universe");
    assert_eq!(refusal.code(), Some("instance-binding"));
    assert!(refusal.to_string().contains("`e`"), "{refusal}");
}

/// FR-315-AC-63/69/73: a symbolic large-range operation parameter is a typed
/// query value, the source-checked `μ_U` compares that same value, and the
/// accepted joint product stays within the twelve retained disjuncts.
#[trace("TC-900", "FR-315-AC-63", "FR-315-AC-69", "FR-315-AC-73")]
#[test]
fn a_hyper_query_lowers_symbolic_parameter_match_values() {
    let source_world = World::build(
        &["v"],
        false,
        &non_interference(SYMBOLIC_INPUTS, ""),
        &Build {
            wide: true,
            ..SECURE
        },
    );
    let package_world = World::build(
        &["v"],
        false,
        &non_interference("", ""),
        &Build {
            wide: true,
            ..SECURE
        },
    );
    let source_script = source_script(
        &source_world,
        "v",
        SmtQueryKind::InductionBase { depth: 2 },
        SmtEncodingLimits::default(),
    )
    .expect("a translated large-range source μ_U parameter is symbolic");
    let source_text = String::from_utf8(source_script).expect("SMT-LIB is UTF-8");
    assert!(
        source_text.starts_with("(set-logic LIA)\n"),
        "{source_text}"
    );
    assert!(
        source_text.contains("(declare-const s0.a.a0.o1.p0 Int)"),
        "{source_text}"
    );
    assert!(
        source_text.contains("(declare-const s0.b.a0.o1.p0 Int)"),
        "{source_text}"
    );
    assert!(
        source_text.contains("(declare-const s1.a.a0.o1.p0 Int)"),
        "the second joint step has its own symbolic tuple: {source_text}"
    );
    assert!(
        source_text.contains("(declare-const s1.b.a0.o1.p0 Int)"),
        "the second joint step has its own symbolic tuple: {source_text}"
    );
    assert!(
        source_text.contains("(declare-const f0.a.a0.o1.p0 Int)")
            && source_text.contains("(declare-const f1.a.a0.o1.p0 Int)")
            && source_text.contains("(declare-const f2.a.a0.o1.p0 Int)"),
        "partiality has an independent tuple at each state copy: {source_text}"
    );
    assert!(
        source_text.contains("(<= 0 f2.a.a0.o1.p0)")
            && source_text.contains("(<= f2.a.a0.o1.p0 70000)"),
        "the final-state witness has its own type range: {source_text}"
    );
    assert!(
        source_text.contains("(<= 0 s0.a.a0.o1.p0)"),
        "{source_text}"
    );
    assert!(
        source_text.contains("(<= s0.a.a0.o1.p0 70000)"),
        "{source_text}"
    );
    assert!(
        source_text.contains("(<= 0 s1.a.a0.o1.p0)")
            && source_text.contains("(<= s1.a.a0.o1.p0 70000)"),
        "the second joint step's μ_U reads the step-one tuple: {source_text}"
    );
    assert!(
        source_text.contains("(= s1.a.a0.o1.p0 s1.b.a0.o1.p0)"),
        "the second joint step's match compares its two step-one parameters: {source_text}"
    );
    assert!(!source_text.contains("parameter-domain"), "{source_text}");
    let encoded = query(
        &package_world,
        "v",
        SmtQueryKind::InductionBase { depth: 1 },
        SmtEncodingLimits::default(),
    )
    .expect("a large-range translated parameter is a package-query symbol");
    let text = String::from_utf8(encoded.script).expect("SMT-LIB is UTF-8");
    assert!(text.contains("(declare-const s0.a.a0.o1.p0 Int)"), "{text}");
    assert!(text.contains("(<= 0 s0.a.a0.o1.p0)"), "{text}");
    assert!(text.contains("(<= s0.a.a0.o1.p0 70000)"), "{text}");
    assert!(!text.contains("parameter-domain"), "{text}");
    assert!(
        source_world.clause().mu_universal().is_empty()
            && !source_world
                .clause()
                .package_steps()
                .mu_universal()
                .is_empty(),
        "this public query carries only the package NodeKey μ_U predicate"
    );
    let package_refusal = query(
        &source_world,
        "v",
        SmtQueryKind::InductionBase { depth: 1 },
        SmtEncodingLimits::default(),
    )
    .expect_err("a package NodeKey predicate cannot be lowered for a symbolic tuple");
    assert!(
        matches!(
            &package_refusal,
            SmtEncodingRefusal::Refused(Refusal::OutOfFragment {
                form: "a package hyper match with a symbolic parameter",
                ..
            })
        ),
        "{package_refusal:?}"
    );
}
