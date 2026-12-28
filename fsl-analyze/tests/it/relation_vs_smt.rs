// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2238: shared concrete tuples agree between EN-1 and FR-315's SMT form.

use std::collections::BTreeSet;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

use filament_eval::FamilyOutcome;
use filament_exact::{Outcome, SemanticStop, Stop, Undefined, Value};
use fsl_analyze::model_check::{
    check_model_relation, ModelRelationCheckRequest, ModelRelationOutcome,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, PopulationUniverse};
use fsl_eval::smt::{encode_exact_relation_tuple, ExactRelationTupleQueries, SmtEncodingLimits};
use fsl_replay::ModelCheckLimits;
use fsl_replay_base::test_support::{fixture_integer_value, fixture_object_reference};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::trace;

use crate::counter::UNLIMITED;
use crate::hyper_world::{self, Vault};
use crate::relation_claims_support as relation_claims;

#[trace("TC-604", "FR-179-AC-2")]
#[test]
fn explicit_relation_refutation_matches_the_smt_query_for_its_tuple() {
    let declaration = "relation SameInput using v over \
        (x: V::Vault::step, y: V::Vault::step) { x.i = y.i }";
    let (package, (relation, _), document) =
        relation_claims::package_and_relation(Vault::Secure, declaration);
    let documents = [document.as_slice()];
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &filament_exact::Cancel::new());
    let mut ctx = root.exec();
    let packages = fsl_model_intake::package_input(documents, ctx.bounds(), ctx.builder())
        .expect("the package input admits");
    let mut snapshots = DocumentProvision::default();
    let initial = vec![
        hyper_world::snapshot(&mut snapshots, "zero", &[("v", (0, 0))], None, None),
        hyper_world::snapshot(&mut snapshots, "one", &[("v", (1, 0))], None, None),
    ];
    let subject = ModelSubject {
        simulation: ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
            packages: &packages,
            snapshots: &snapshots,
            initial,
            universes: vec![PopulationUniverse {
                population: hyper_world::key("vaults"),
                keys: vec!["v".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: fsl_semantics::model::observation::ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },

                emit: fsl_package::EmitLimits::fixture(),
            },
        },
        proof_bounds: Vec::new(),
    };
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: vec![ModelSubject {
                simulation: subject.simulation.clone(),
                proof_bounds: Vec::new(),
            }],
            limits: ModelCheckLimits::default(),
            max_depth: None,
        },
        &mut ctx,
    )
    .expect("the explicit relation is admitted");
    let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
        panic!("the relation finds unequal inputs: {outcome:?}");
    };

    let mut arguments = Vec::new();
    let (_, receiver_type) = &relation.parameters()[0];
    let filament_exact::ValueType::Reference(receiver_type) = receiver_type else {
        panic!("the relation's receiver parameter is a reference");
    };
    let receiver = fixture_object_reference(
        crate::fixture_ids::universe_id("relation-smt"),
        receiver_type.clone(),
        "v",
    );
    for (trace, execution) in counterexample.traces.iter().zip(relation.executions()) {
        let variable = execution.alias();
        let Some(fsl_replay::HyperStep::Model(step)) = trace.steps.last() else {
            panic!("each relation trace ends with a transition");
        };
        arguments.push(Value::Reference(receiver.clone()));
        let (_, argument_type) = &relation.parameters()[arguments.len()];
        let value: serde_json::Value = serde_json::from_str(&step.transition.arguments()[0])
            .expect("the canonical integer argument parses");
        let integer = value["value"]
            .as_str()
            .expect("integer wire value is a decimal string")
            .parse::<i64>()
            .expect("fixture integer fits i64");
        let argument = Value::Integer(fixture_integer_value(i128::from(integer)));
        assert!(argument_type
            .admits(&argument, ctx.bounds(), ctx.builder())
            .expect("the fixture argument fits"));
        arguments.push(argument);
        assert!(trace.variable == *variable);
    }
    let query = fsl_eval::smt::encode_relation_tuple(&relation, &subject, &arguments, &mut ctx)
        .expect("the relation tuple is in the FR-315 encoding fragment");
    let query = String::from_utf8(query).expect("the SMT query is UTF-8");
    assert!(
        query.contains("(assert (not (= 0 1)))"),
        "the false tuple has a satisfiable refutation query: {query}"
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NativeResult {
    Holds,
    False,
    DivisionByZero,
    RationalOutOfDomain,
    InexactDecimal,
    DecimalOutOfDomain,
}

impl NativeResult {
    fn solver_pair(self) -> [&'static str; 2] {
        match self {
            Self::Holds => ["unsat", "unsat"],
            Self::False => ["unsat", "sat"],
            Self::DivisionByZero
            | Self::RationalOutOfDomain
            | Self::InexactDecimal
            | Self::DecimalOutOfDomain => ["sat", "unsat"],
        }
    }
}

fn declaration(body: &str) -> String {
    format!("relation Exact using v over (x: V::Vault::step, y: V::Vault::step) {{ {body} }}")
}

fn bound_arguments(
    relation: &filament_checked::model::hyper::CheckedModelRelation,
    left: Value,
    right: Value,
) -> [Value; 4] {
    let filament_exact::ValueType::Reference(receiver_type) = &relation.parameters()[0].1 else {
        panic!("the relation's receiver parameter is a reference");
    };
    let receiver = fixture_object_reference(
        crate::fixture_ids::universe_id("relation-smt"),
        receiver_type.clone(),
        "v",
    );
    [
        Value::Reference(receiver.clone()),
        left,
        Value::Reference(receiver),
        right,
    ]
}

fn integer_arguments(
    relation: &filament_checked::model::hyper::CheckedModelRelation,
) -> [Value; 4] {
    bound_arguments(
        relation,
        Value::Integer(fixture_integer_value(0_i128)),
        Value::Integer(fixture_integer_value(1_i128)),
    )
}

fn copy_arguments(arguments: &[Value], ctx: &fsl_eval::context::EvalContext<'_>) -> Vec<Value> {
    arguments
        .iter()
        .map(|value| {
            value
                .checked_copy(ctx.bounds(), ctx.builder())
                .expect("fixture arguments fit the shared test budget")
        })
        .collect()
}

fn assert_native(
    package: &fsl_package::CheckedPackage,
    relation: &filament_checked::model::hyper::CheckedModelRelation,
    arguments: Vec<Value>,
    expected: NativeResult,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) {
    assert_eq!(run_native(package, relation, arguments, ctx), Ok(expected));
}

#[derive(Debug, PartialEq, Eq)]
enum NativeFailure {
    Dispatch(String),
    Resource(Stop),
    Unexpected(String),
}

fn run_native(
    package: &fsl_package::CheckedPackage,
    relation: &filament_checked::model::hyper::CheckedModelRelation,
    arguments: Vec<Value>,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<NativeResult, NativeFailure> {
    let environment = ObjectEnvironment::default();
    let native = fsl_eval::value::evaluate_model_relation(
        package,
        relation,
        arguments,
        &[&environment; 2],
        &[&environment; 2],
        ctx,
    )
    .map_err(|failure| NativeFailure::Dispatch(format!("{failure:?}")))?;
    use filament_exact::Refusal;
    let actual = match native.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))) => NativeResult::Holds,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => NativeResult::False,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::DivisionByZero,
        )))) => NativeResult::DivisionByZero,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::RationalOutOfDomain { .. },
        )))) => NativeResult::RationalOutOfDomain,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::InexactDecimal { .. },
        )))) => NativeResult::InexactDecimal,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::DecimalOutOfDomain { .. },
        )))) => NativeResult::DecimalOutOfDomain,
        FamilyOutcome::Evaluated(Outcome::Stopped(
            stop @ (Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_)),
        )) => return Err(NativeFailure::Resource(stop)),
        other => return Err(NativeFailure::Unexpected(format!("{other:?}"))),
    };
    Ok(actual)
}

#[derive(Debug, thiserror::Error)]
enum ProbeFailure {
    #[error("{0}")]
    Process(String),
    #[error("{0}")]
    Decode(String),
}

#[derive(Debug, thiserror::Error)]
#[error("{member} probe lacks {boundary}; emitted bytes: {bytes:?}")]
struct FramingFailure {
    member: &'static str,
    boundary: &'static str,
    bytes: Vec<u8>,
}

fn run_cvc5(executable: &Path, query: &[u8]) -> Result<String, ProbeFailure> {
    let mut process = Command::new(executable)
        .args(["--lang=smt2", "--tlimit-per=10000"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|failure| ProbeFailure::Process(format!("cvc5 launch failed: {failure}")))?;
    let send = process.stdin.take().expect("cvc5 stdin").write_all(query);
    let output = process
        .wait_with_output()
        .map_err(|failure| ProbeFailure::Process(format!("cvc5 collection failed: {failure}")))?;
    if !output.status.success() || send.is_err() {
        return Err(ProbeFailure::Process(format!(
            "cvc5 process outcome {} with input {send:?}: stdout {:?}, stderr {:?}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )));
    }
    String::from_utf8(output.stdout)
        .map(|status| status.trim().to_owned())
        .map_err(|failure| {
            ProbeFailure::Decode(format!("invalid UTF-8 solver response: {failure:?}"))
        })
}

type SolverProbes = [Result<String, ProbeFailure>; 2];

#[derive(Debug, Eq, PartialEq)]
enum Comparison {
    Agreement,
    Incomplete,
    FailedEvidence,
    Mismatch,
}

fn compare_tuple(
    native: &Result<NativeResult, NativeFailure>,
    probes: Option<&SolverProbes>,
) -> Comparison {
    if matches!(
        native,
        Err(NativeFailure::Dispatch(_) | NativeFailure::Unexpected(_))
    ) {
        return Comparison::FailedEvidence;
    }
    let Some([undefined, false_value]) = probes else {
        return Comparison::Incomplete;
    };
    if [undefined, false_value]
        .iter()
        .any(|probe| match probe.as_deref() {
            Ok(status) => !matches!(status, "sat" | "unsat" | "unknown"),
            Err(ProbeFailure::Decode(_)) => true,
            Err(ProbeFailure::Process(_)) => false,
        })
    {
        return Comparison::FailedEvidence;
    }
    match (undefined.as_deref(), false_value.as_deref()) {
        (Ok("sat"), Ok("sat")) => Comparison::FailedEvidence,
        (Ok("sat"), Ok("unsat")) if matches!(native, Err(NativeFailure::Resource(_))) => {
            Comparison::Incomplete
        }
        (Ok(undefined @ ("sat" | "unsat")), Ok(false_value @ ("sat" | "unsat"))) => match native {
            Ok(value) if [undefined, false_value] == value.solver_pair() => Comparison::Agreement,
            _ => Comparison::Mismatch,
        },
        (Ok("unknown"), Ok("sat" | "unsat" | "unknown"))
        | (Ok("sat" | "unsat"), Ok("unknown"))
        | (Err(ProbeFailure::Process(_)), _)
        | (_, Err(ProbeFailure::Process(_))) => Comparison::Incomplete,
        _ => Comparison::FailedEvidence,
    }
}

fn compare_evidence(
    native: &Result<NativeResult, NativeFailure>,
    probes: &Result<Option<SolverProbes>, FramingFailure>,
) -> Comparison {
    match probes {
        Ok(probes) => compare_tuple(native, probes.as_ref()),
        Err(_) => Comparison::FailedEvidence,
    }
}

#[trace("TC-900", "FSpec-FR-837-AC-3")]
#[test]
fn exact_tuple_qualification_distinguishes_missing_and_failed_evidence() {
    let declared = ["holds", "refutes"];
    assert_eq!(account_members(declared, ["refutes", "holds"]), Ok(()));
    assert_eq!(
        account_members(declared, ["holds"]),
        Err(r#"missing members: ["refutes"]; unexpected members: []"#.to_owned())
    );
    assert_eq!(
        account_members(declared, ["holds", "changed"]),
        Err(r#"missing members: ["refutes"]; unexpected members: ["changed"]"#.to_owned())
    );
    assert_eq!(
        account_members(declared, ["holds", "holds"]),
        Err("duplicate member: holds".to_owned())
    );
    assert_eq!(
        account_members(["holds", "holds"], ["holds"]),
        Err("duplicate member: holds".to_owned())
    );

    let holds = Ok(NativeResult::Holds);
    assert_eq!(compare_tuple(&holds, None), Comparison::Incomplete);
    let pair =
        |undefined: &str, false_value: &str| [Ok(undefined.to_owned()), Ok(false_value.to_owned())];
    assert_eq!(
        compare_tuple(&holds, Some(&pair("unsat", "unknown"))),
        Comparison::Incomplete
    );
    assert_eq!(
        compare_tuple(
            &holds,
            Some(&[
                Ok("unsat".to_owned()),
                Err(ProbeFailure::Process("deadline".to_owned()))
            ])
        ),
        Comparison::Incomplete
    );
    assert_eq!(
        compare_tuple(&holds, Some(&pair("unsat", "invalid"))),
        Comparison::FailedEvidence
    );
    assert_eq!(
        compare_tuple(
            &holds,
            Some(&[
                Err(ProbeFailure::Process("deadline".to_owned())),
                Err(ProbeFailure::Decode("invalid UTF-8".to_owned()))
            ])
        ),
        Comparison::FailedEvidence
    );
    assert_eq!(
        compare_tuple(&holds, Some(&pair("sat", "sat"))),
        Comparison::FailedEvidence
    );
    let stopped = Err(NativeFailure::Resource(Stop::ValueLimit {
        limit: filament_exact::LimitKind::IntegerBits,
        bound: 4,
        needed: filament_exact::Needed::Exact(5),
    }));
    assert_eq!(
        compare_tuple(&stopped, Some(&pair("sat", "unsat"))),
        Comparison::Incomplete
    );
    for decisive in [pair("unsat", "unsat"), pair("unsat", "sat")] {
        assert_eq!(
            compare_tuple(&stopped, Some(&decisive)),
            Comparison::Mismatch
        );
    }
    let dispatch = Err(NativeFailure::Dispatch(
        "invalid relation dispatch".to_owned(),
    ));
    assert_eq!(
        compare_tuple(&dispatch, Some(&pair("sat", "unsat"))),
        Comparison::FailedEvidence
    );
    assert_eq!(compare_tuple(&dispatch, None), Comparison::FailedEvidence);

    let well_formed = b"(set-logic QF_NRA)\n(check-sat)\n".as_slice();
    for (scripts, member, boundary, bytes) in [
        (
            [b"(check-sat)\n".as_slice(), well_formed],
            "undefined",
            "the canonical logic header",
            b"(check-sat)\n".as_slice(),
        ),
        (
            [well_formed, b"(set-logic QF_NRA)\n".as_slice()],
            "false",
            "the closing check-sat command",
            b"(set-logic QF_NRA)\n".as_slice(),
        ),
    ] {
        let evidence = run_tuple_probes(scripts, None);
        assert_eq!(
            compare_evidence(&holds, &evidence),
            Comparison::FailedEvidence
        );
        let failure = evidence.expect_err("retain malformed framing");
        assert_eq!(failure.member, member);
        assert_eq!(failure.boundary, boundary);
        assert_eq!(failure.bytes, bytes);
    }
}

fn member_keys<'a>(keys: impl IntoIterator<Item = &'a str>) -> Result<BTreeSet<&'a str>, String> {
    let mut unique = BTreeSet::new();
    for key in keys {
        if !unique.insert(key) {
            return Err(format!("duplicate member: {key}"));
        }
    }
    Ok(unique)
}

fn account_members<'a>(
    declared: impl IntoIterator<Item = &'a str>,
    observed: impl IntoIterator<Item = &'a str>,
) -> Result<(), String> {
    let declared = member_keys(declared)?;
    let observed = member_keys(observed)?;
    if declared != observed {
        return Err(format!(
            "missing members: {:?}; unexpected members: {:?}",
            declared.difference(&observed).collect::<Vec<_>>(),
            observed.difference(&declared).collect::<Vec<_>>()
        ));
    }
    Ok(())
}

fn assert_probes(queries: &ExactRelationTupleQueries, expected: NativeResult) {
    let executable = std::env::var_os("FILAMENT_CVC5_BIN");
    let probes = run_tuple_probes(
        [queries.undefined(), queries.false_value()],
        executable.as_deref().map(Path::new),
    )
    .expect("canonical tuple scripts");
    if let Some(probes) = probes {
        let actual = probes.map(|probe| probe.expect("live solver outcome"));
        assert_eq!(actual, expected.solver_pair());
    } else {
        eprintln!("cvc5 not configured; the SMT probes were not run");
    }
}

fn run_tuple_probes(
    probes: [&[u8]; 2],
    executable: Option<&Path>,
) -> Result<Option<SolverProbes>, FramingFailure> {
    for (member, probe) in ["undefined", "false"].into_iter().zip(probes) {
        let boundary = if !probe.starts_with(b"(set-logic QF_NRA)\n") {
            "the canonical logic header"
        } else if !probe.ends_with(b"(check-sat)\n") {
            "the closing check-sat command"
        } else {
            continue;
        };
        return Err(FramingFailure {
            member,
            boundary,
            bytes: probe.to_vec(),
        });
    }
    Ok(executable.map(|path| probes.map(|probe| run_cvc5(path, probe))))
}

#[trace("TC-900", "FR-315-AC-65", "FSpec-FR-837-AC-2")]
#[test]
fn exact_tuple_numeric_operations_and_native_stop_boundaries() {
    use NativeResult::*;
    let cases = [
        ("integer promotion", "let q: Rational[-4, 4; 1, 4] = 1 / (1 + y.i) in q = rational(1, 2)", Holds),
        ("Rational addition", "let q: Rational[-4, 4; 1, 4] = rational(1, 2) in q + q = rational(1, 1)", Holds),
        ("Rational subtraction", "let q: Rational[-4, 4; 1, 4] = rational(1, 2) in q - q = rational(0, 1)", Holds),
        ("Rational multiplication", "let q: Rational[-4, 4; 1, 4] = rational(1, 2) in q * q = rational(1, 4)", Holds),
        ("Rational division", "let q: Rational[-4, 4; 1, 4] = rational(1, 2) in q / q = rational(1, 1)", Holds),
        ("Rational negation and order", "let q: Rational[-4, 4; 1, 4] = rational(1, 2) in -q < q", Holds),
        ("Decimal addition", "let d: Decimal[-30, 30; 0, 2; exact] = decimal(50, 2) in d + d = decimal(1, 0)", Holds),
        ("Decimal subtraction", "let d: Decimal[-30, 30; 0, 2; exact] = decimal(50, 2) in d - d = decimal(0, 2)", Holds),
        ("Decimal multiplication", "let d: Decimal[-30, 30; 0, 2; exact] = decimal(5, 1) in d * d = decimal(25, 2)", Holds),
        ("Decimal division", "let d: Decimal[-30, 30; 0, 2; exact] = decimal(5, 1) in d / d = decimal(1, 0)", Holds),
        ("Decimal negation and order", "let d: Decimal[-30, 30; 0, 2; exact] = decimal(5, 1) in -d < d", Holds),
        ("typed false", "let a: Rational[1, 1; 1, 3] = rational(1, 2) in a = rational(1, 3)", False),
        ("guarded if", "if x.i = 0 then true else (let q: Rational[-2, 2; 1, 2] = 1 / x.i in q = rational(1, 1))", Holds),
        ("guarded or", "x.i = 0 or (let q: Rational[-2, 2; 1, 2] = 1 / x.i in q = rational(1, 1))", Holds),
        ("guarded and", "x.i != 0 and (let q: Rational[-2, 2; 1, 2] = 1 / x.i in q = rational(1, 1))", False),
        ("guarded implies", "x.i != 0 implies (let q: Rational[-2, 2; 1, 2] = 1 / x.i in q = rational(1, 1))", Holds),
        ("reached division by zero", "let q: Rational[-2, 2; 1, 2] = 1 / x.i in q = rational(1, 1)", DivisionByZero),
        ("canonical Rational out of domain", "let q: Rational[1, 2; 2, 2] = (1 + x.i) / (1 + x.i) in q = rational(1, 2)", RationalOutOfDomain),
        ("inexact Decimal", "let one: Decimal[0, 20; 0, 2; exact] = decimal(1, 0) in one / decimal(3, 0) = one", InexactDecimal),
        ("Decimal out of domain", "let d: Decimal[0, 20; 1, 2; exact] = decimal(15, 1) in d + d = d", DecimalOutOfDomain),
    ];
    let cancel = filament_exact::Cancel::new();
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &cancel);
    let executable = std::env::var_os("FILAMENT_CVC5_BIN");
    let mut observations = Vec::new();
    for (case, body, expected) in cases {
        eprintln!("exact numeric parity case {case}: {body}");
        let (package, (relation, _), _) =
            relation_claims::package_and_relation(Vault::Secure, &declaration(body));
        let mut ctx = root.exec();
        let arguments = integer_arguments(&relation);
        let queries = encode_exact_relation_tuple(
            &package,
            &relation,
            &arguments,
            &SmtEncodingLimits::default(),
            &ctx,
        );
        let native = run_native(&package, &relation, arguments.into(), &mut ctx);
        let probes = queries.map(|queries| {
            run_tuple_probes(
                [queries.undefined(), queries.false_value()],
                executable.as_deref().map(Path::new),
            )
        });
        observations.push((case, expected, native, probes));
    }
    account_members(
        cases.iter().map(|(case, _, _)| *case),
        observations.iter().map(|(case, _, _, _)| *case),
    )
    .expect("one observation for each declared tuple");
    let failures: Vec<_> = observations
        .iter()
        .filter(|(case, expected, native, probes)| {
            let disposition = match probes {
                Ok(probes) => compare_evidence(native, probes),
                Err(_) => Comparison::FailedEvidence,
            };
            eprintln!("{case}: {disposition:?}; native {native:?}; SMT {probes:?}");
            native.as_ref() != Ok(expected)
                || if executable.is_some() {
                    disposition != Comparison::Agreement
                } else {
                    disposition != Comparison::Incomplete
                }
        })
        .collect();
    assert!(
        failures.is_empty(),
        "exact tuple evidence failures: {failures:#?}"
    );
    if executable.is_none() {
        eprintln!("cvc5 not configured; exact tuple parity remains incomplete");
    }
}

#[trace("TC-900", "FR-315-AC-64", "FR-315-AC-65", "FSpec-FR-837-AC-1")]
#[test]
fn exact_tuple_recursive_shape_matrix_matches_native_positive_and_complementary_claims() {
    // The source rows share the existing concrete-tuple route and native
    // evaluator. Each positive row is paired with its complement so a
    // shape-specific equality route cannot silently return one fixed result.
    let cases = [
        (
            "record holds",
            "record Rec { n: Int[0, 9]; }\n",
            "let r: Rec = Rec { n: 3 } in r.n = 3",
            NativeResult::Holds,
        ),
        (
            "record complement",
            "record Rec { n: Int[0, 9]; }\n",
            "let r: Rec = Rec { n: 3 } in r.n != 3",
            NativeResult::False,
        ),
        (
            "tuple holds",
            "tuple Pair(Int[0, 9], Int[0, 9]);\n",
            "let p: Pair = Pair(3, 4) in p[0] = 3",
            NativeResult::Holds,
        ),
        (
            "tuple complement",
            "tuple Pair(Int[0, 9], Int[0, 9]);\n",
            "let p: Pair = Pair(3, 4) in p[1] != 4",
            NativeResult::False,
        ),
        (
            "union holds",
            "union Choice { Empty, Circle(Int[0, 9]) }\n",
            "let c: Choice = Choice::Circle(3) in c = Choice::Circle(3)",
            NativeResult::Holds,
        ),
        (
            "union complement",
            "union Choice { Empty, Circle(Int[0, 9]) }\n",
            "let c: Choice = Choice::Circle(3) in c = Choice::Empty",
            NativeResult::False,
        ),
        (
            "sequence holds",
            "",
            "let s: Sequence<Int[0, 9]>[0, 3] = sequence[1, 2] in s = sequence[1, 2]",
            NativeResult::Holds,
        ),
        (
            "sequence complement",
            "",
            "let s: Sequence<Int[0, 9]>[0, 3] = sequence[1, 2] in s = sequence[2, 1]",
            NativeResult::False,
        ),
        (
            "empty sequence",
            "",
            "let s: Sequence<Int[0, 9]>[0, 3] = sequence[] in s = sequence[]",
            NativeResult::Holds,
        ),
        (
            "full sequence prefix",
            "",
            "let s: Sequence<Int[0, 9]>[0, 3] = sequence[1, 2, 3] in s = sequence[1, 2, 3]",
            NativeResult::Holds,
        ),
        (
            "set duplicate members coalesce",
            "",
            "let s: Set<Int[0, 9]>[0, 2] = set[1, 1] in s = set[1]",
            NativeResult::Holds,
        ),
        (
            "set complement",
            "",
            "let s: Set<Int[0, 9]>[0, 2] = set[1, 2] in s = set[1]",
            NativeResult::False,
        ),
        (
            "ordered-set duplicate members coalesce",
            "",
            "let s: OrderedSet<Int[0, 9]>[0, 2] = orderedSet[1, 1] in s = orderedSet[1]",
            NativeResult::Holds,
        ),
        (
            "bag holds",
            "",
            "let b: Bag<Int[0, 9]>[0, 3] = bag[1, 2] in b = bag[2, 1]",
            NativeResult::Holds,
        ),
        (
            "bag complement",
            "",
            "let b: Bag<Int[0, 9]>[0, 3] = bag[1, 2, 2] in b = bag[2, 1]",
            NativeResult::False,
        ),
        (
            "map entries match by key independent of source order",
            "",
            "let m: Map<Int[0, 3], Int[0, 20]>[0, 2] = map[1 -> 10, 2 -> 20] in m = map[2 -> 20, 1 -> 10]",
            NativeResult::Holds,
        ),
        (
            "map value complement",
            "",
            "let m: Map<Int[0, 3], Int[0, 20]>[0, 2] = map[1 -> 10, 2 -> 20] in m = map[1 -> 10, 2 -> 19]",
            NativeResult::False,
        ),
        (
            "Unicode scalar text holds",
            "",
            "let t: Text[0, 2; unicode-scalars] = Text(\"x\") in t = Text(\"x\")",
            NativeResult::Holds,
        ),
        (
            "Unicode scalar text complement",
            "",
            "let t: Text[0, 2; unicode-scalars] = Text(\"x\") in t = Text(\"y\")",
            NativeResult::False,
        ),
        (
            "binary UTF-8 text holds",
            "",
            "let t: Text[0, 2; binary-utf8] = Text(\"é\") in t = Text(\"é\")",
            NativeResult::Holds,
        ),
        (
            "binary UTF-8 text complement",
            "",
            "let t: Text[0, 2; binary-utf8] = Text(\"é\") in t = Text(\"e\")",
            NativeResult::False,
        ),
        (
            "NFC text normalizes concrete terms",
            "",
            "let t: Text[0, 2; nfc] = Text(\"é\") in t = Text(\"é\")",
            NativeResult::Holds,
        ),
        (
            "NFC text complement",
            "",
            "let t: Text[0, 2; nfc] = Text(\"é\") in t = Text(\"a\")",
            NativeResult::False,
        ),
        (
            "NFD text normalizes concrete terms",
            "",
            "let t: Text[0, 2; nfd] = Text(\"é\") in t = Text(\"é\")",
            NativeResult::Holds,
        ),
        (
            "NFD text complement",
            "",
            "let t: Text[0, 2; nfd] = Text(\"é\") in t = Text(\"a\")",
            NativeResult::False,
        ),
        (
            "NFKC text normalizes compatibility scalar",
            "",
            "let t: Text[0, 2; nfkc] = Text(\"①\") in t = Text(\"1\")",
            NativeResult::Holds,
        ),
        (
            "NFKC text complement",
            "",
            "let t: Text[0, 2; nfkc] = Text(\"①\") in t = Text(\"2\")",
            NativeResult::False,
        ),
        (
            "NFKD text normalizes compatibility scalar",
            "",
            "let t: Text[0, 2; nfkd] = Text(\"①\") in t = Text(\"1\")",
            NativeResult::Holds,
        ),
        (
            "NFKD text complement",
            "",
            "let t: Text[0, 2; nfkd] = Text(\"①\") in t = Text(\"2\")",
            NativeResult::False,
        ),
    ];
    let cancel = filament_exact::Cancel::new();
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &cancel);
    let executable = std::env::var_os("FILAMENT_CVC5_BIN");
    let mut observed = Vec::new();
    for (case, declarations, body, expected) in cases {
        let source = format!(
            "{declarations}relation Exact using v over \
             (x: V::Vault::step, y: V::Vault::step) {{ {body} }}"
        );
        let (package, (relation, _), _) =
            relation_claims::package_and_relation(Vault::Secure, &source);
        let mut ctx = root.exec();
        let arguments = integer_arguments(&relation);
        let native = run_native(
            &package,
            &relation,
            copy_arguments(&arguments, &ctx),
            &mut ctx,
        );
        let queries = encode_exact_relation_tuple(
            &package,
            &relation,
            &arguments,
            &SmtEncodingLimits::default(),
            &ctx,
        );
        let probes = queries.as_ref().map(|queries| {
            run_tuple_probes(
                [queries.undefined(), queries.false_value()],
                executable.as_deref().map(Path::new),
            )
        });
        observed.push((case, expected, native, probes));
    }
    account_members(
        cases.iter().map(|(case, _, _, _)| *case),
        observed.iter().map(|(case, _, _, _)| *case),
    )
    .expect("each declared recursive shape and complement has one observation");
    let failures = observed
        .iter()
        .filter(|(_, expected, native, probes)| {
            let replayed = native.as_ref() == Ok(expected);
            let matched = probes.as_ref().is_ok_and(|probes| {
                probes.as_ref().is_ok_and(|probes| match probes {
                    Some(probes) => match native {
                        Ok(value) => probes
                            .iter()
                            .map(Result::as_deref)
                            .collect::<Result<Vec<_>, _>>()
                            .is_ok_and(|statuses| statuses == value.solver_pair()),
                        Err(_) => false,
                    },
                    None => true,
                })
            });
            !replayed || !matched
        })
        .collect::<Vec<_>>();
    assert!(
        failures.is_empty(),
        "recursive-shape parity failures: {failures:#?}"
    );

    // X9: deliberately weaken the emitted record equality law. The native
    // predicate is true, while the mutated false-value query must become SAT.
    if let Some(executable) = executable.as_deref().map(Path::new) {
        let (package, (relation, _), _) = relation_claims::package_and_relation(
            Vault::Secure,
            "record Rec { n: Int[0, 9]; }\nrelation Exact using v over \
             (x: V::Vault::step, y: V::Vault::step) { \
             let r: Rec = Rec { n: 3 } in r.n = 3 }",
        );
        let mut ctx = root.exec();
        let arguments = integer_arguments(&relation);
        let queries = encode_exact_relation_tuple(
            &package,
            &relation,
            &arguments,
            &SmtEncodingLimits::default(),
            &ctx,
        )
        .expect("the exact record law encodes");
        assert_native(
            &package,
            &relation,
            copy_arguments(&arguments, &ctx),
            NativeResult::Holds,
            &mut ctx,
        );
        let canonical = std::str::from_utf8(queries.false_value()).expect("SMT-LIB UTF-8");
        assert!(
            canonical.contains("(= 3 3)"),
            "record equality law: {canonical}"
        );
        let mutated = canonical.replacen("(= 3 3)", "false", 1);
        let output = run_cvc5(executable, mutated.as_bytes())
            .expect("cvc5 accepts the intentionally mutated exact query");
        assert_eq!(
            output, "sat",
            "weakening the emitted structural law must expose a countermodel: {}",
            output
        );
    }

    let (duplicate_map, (relation, _), _) = relation_claims::package_and_relation(
        Vault::Secure,
        "relation Exact using v over (x: V::Vault::step, y: V::Vault::step) { \
         let m: Map<Int[0, 3], Int[0, 20]>[0, 2] = map[1 -> 10, 1 -> 20] in m = m }",
    );
    let mut ctx = root.exec();
    let arguments = integer_arguments(&relation);
    let native = run_native(
        &duplicate_map,
        &relation,
        copy_arguments(&arguments, &ctx),
        &mut ctx,
    );
    assert!(matches!(
        native,
        Err(NativeFailure::Unexpected(message)) if message.contains("DuplicateMapKeyRefusal")
    ));
    assert!(matches!(
        encode_exact_relation_tuple(
            &duplicate_map,
            &relation,
            &arguments,
            &SmtEncodingLimits::default(),
            &ctx,
        ),
        Err(fsl_eval::smt::SmtEncodingRefusal::Refused(
            fsl_eval::smt::Refusal::OutOfFragment {
                form: "map keys are not statically distinct under native key equality",
                ..
            }
        ))
    ));
}

#[trace("TC-900", "FR-315-AC-66", "FSpec-FR-837-AC-1")]
#[test]
fn exact_tuple_request_wide_limits_and_canonical_members() {
    use fsl_eval::smt::{Measure, Refusal, SmtEncodingRefusal};

    let body = "let q: Rational[1, 2; 1, 2] = 2 / (1 + y.i) in \
                let d: Decimal[-2, 2; 0, 1; exact] = decimal(1, 1) in \
                q = rational(1, 1) and d + d = decimal(2, 1)";
    let (package, (relation, _), _) =
        relation_claims::package_and_relation(Vault::Secure, &declaration(body));
    let cancel = filament_exact::Cancel::new();
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &cancel);
    let mut ctx = root.exec();
    let encode = |max_candidates| {
        encode_exact_relation_tuple(
            &package,
            &relation,
            &integer_arguments(&relation),
            &SmtEncodingLimits {
                max_candidates,
                ..SmtEncodingLimits::default()
            },
            &ctx,
        )
    };
    // Four Rational pairs and ten Decimal pairs, counted before filtering.
    let exact = encode(14).expect("both queries fit the exact combined allowance");
    assert_eq!(
        exact,
        encode(20).expect("roomier allowance admits the same bytes")
    );
    assert!(matches!(
        encode(13),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Candidates,
            value: 14,
            limit: 13,
            setting: "smt_encoding.max_candidates"
        }))
    ));
    let script = String::from_utf8(exact.undefined().to_vec()).expect("SMT-LIB is UTF-8");
    assert!(
        script.contains("(or (= v0 1.0) (= v0 (/ 1.0 2.0)) (= v0 2.0))"),
        "{script}"
    );
    assert_eq!(script.matches("(= v1 0.0)").count(), 1, "{script}");
    assert!(
        script.contains(concat!(
            "(define-fun d1 () Bool (or (= v1 (- 2.0)) (= v1 (- 1.0)) (= v1 0.0) ",
            "(= v1 1.0) (= v1 2.0) (= v1 (/ (- 1.0) 5.0)) (= v1 (/ (- 1.0) 10.0)) ",
            "(= v1 (/ 1.0 10.0)) (= v1 (/ 1.0 5.0))))\n",
        )),
        "{script}"
    );

    let longest = u64::try_from(exact.undefined().len().max(exact.false_value().len()))
        .expect("fixture byte length fits");
    let caps = |max_constants, max_script_bytes| {
        encode_exact_relation_tuple(
            &package,
            &relation,
            &integer_arguments(&relation),
            &SmtEncodingLimits {
                max_constants,
                max_script_bytes,
                ..SmtEncodingLimits::default()
            },
            &ctx,
        )
    };
    assert_eq!(
        caps(4, longest).expect("both scripts including closing commands fit exactly"),
        exact
    );
    assert!(matches!(
        caps(3, longest),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Constants,
            value: 4,
            limit: 3,
            ..
        }))
    ));
    assert!(
        matches!(caps(4, longest - 1), Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
        measure: Measure::ScriptBytes, value, limit, ..
    })) if value == longest && limit == longest - 1)
    );
    let native = run_native(
        &package,
        &relation,
        integer_arguments(&relation).into(),
        &mut ctx,
    );
    assert_eq!(native, Ok(NativeResult::Holds));
    assert_probes(&exact, NativeResult::Holds);

    if let Some(executable) = std::env::var_os("FILAMENT_CVC5_BIN") {
        let query = std::str::from_utf8(exact.false_value()).expect("SMT-LIB is UTF-8");
        let position = query
            .rfind("(= v0 1.0)")
            .expect("the claim compares q to 1");
        let mut claim_mutant = query.to_owned();
        claim_mutant.replace_range(position..position + "(= v0 1.0)".len(), "(= v0 2.0)");
        let probes = [
            run_cvc5(Path::new(&executable), exact.undefined()),
            run_cvc5(Path::new(&executable), claim_mutant.as_bytes()),
        ];
        assert_eq!(probes[1].as_deref().ok(), Some("sat"), "{probes:?}");
        assert_eq!(compare_tuple(&native, Some(&probes)), Comparison::Mismatch);
    }
}

#[trace("TC-900", "FR-315-AC-65")]
#[test]
fn exact_tuple_compares_admitted_decimal_binders_at_different_scales() {
    use filament_exact::{Decimal, Integer};
    use serde_json::json;

    let mut document: serde_json::Value =
        serde_json::from_slice(&hyper_world::document(false, false)).expect("vault model JSON");
    let parameter = &mut document["types"][1]["operations"][0]["params"][0];
    parameter["typeRef"] = json!("ix://filament/native/Decimal");
    parameter["decimal"] = json!({"precision": 2, "scale": 2});
    let (package, (relation, _), _) = relation_claims::package_and_relation_with_document(
        serde_json::to_vec(&document).expect("Decimal parameter model JSON"),
        Vault::Custom("post Step using v on V::Vault::step { self.l = 0 }\n"),
        &declaration("x.i = y.i"),
    );
    let cancel = filament_exact::Cancel::new();
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &cancel);
    let mut ctx = root.exec();
    let arguments = |ctx: &fsl_eval::context::EvalContext<'_>| {
        let decimal = |coefficient, scale| {
            let value = Decimal::from_coefficient(
                Integer::from(coefficient),
                scale,
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("concrete Decimal argument");
            assert_eq!(value.representation().scale(), scale);
            Value::Decimal(value)
        };
        bound_arguments(&relation, decimal(5_i64, 1), decimal(50_i64, 2))
    };
    let queries = encode_exact_relation_tuple(
        &package,
        &relation,
        &arguments(&ctx),
        &SmtEncodingLimits::default(),
        &ctx,
    )
    .expect("both original Decimal arguments admit");
    let native = arguments(&ctx);
    assert_native(
        &package,
        &relation,
        native.into(),
        NativeResult::Holds,
        &mut ctx,
    );
    assert_probes(&queries, NativeResult::Holds);
}

#[trace("TC-900", "FR-315-AC-64")]
#[test]
fn exact_tuple_accepts_receivers_from_inherited_operation_transitions() {
    use fsl_eval::simulation::model::ModelSystem;
    use serde_json::json;

    let mut document: serde_json::Value =
        serde_json::from_slice(&hyper_world::document(false, false)).expect("vault model JSON");
    let child = hyper_world::ident("SpecialVault");
    document["types"].as_array_mut().expect("object types").push(json!({
        "identity": child, "displayName": "SpecialVault",
        "kind": {"module": hyper_world::PACKAGE, "name": "object_type"},
        "origin": {"generated": {"generatorIdentity": child, "generatorVersion": "1.0.0", "inputIdentities": [child]}},
        "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "supertypes": [hyper_world::ident("Vault")], "fields": [], "operations": [], "relationships": []
    }));
    let (package, (relation, _), document) = relation_claims::package_and_relation_with_document(
        serde_json::to_vec(&document).expect("emit inherited fixture"),
        Vault::Secure,
        &declaration("let z: Rational[1, 1; 1, 2] = 1 / (1 + x.i) in z = rational(1, 1)"),
    );
    let cancel = filament_exact::Cancel::new();
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &cancel);
    let mut ctx = root.exec();
    let packages =
        fsl_model_intake::package_input([document.as_slice()], ctx.bounds(), ctx.builder())
            .expect("inherited package input");
    let mut snapshots = DocumentProvision::default();
    let snapshot = crate::shared_world::write_snapshot(
        &mut snapshots,
        "inherited",
        hyper_world::PACKAGE,
        vec![json!({
            "population": hyper_world::ident("vaults"), "complete": true,
            "objects": [{"key":"v", "type": child, "fields": {"h": {"integer":"0"}, "l": {"integer":"0"}}}]
        })],
    );
    let outcome = check_model_relation(
        ModelRelationCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            relation: &relation,
            package: &package,
            subjects: relation_claims::subjects(&package, &packages, &snapshots, &[snapshot]),
            limits: ModelCheckLimits::default(),
            max_depth: None,
        },
        &mut ctx,
    )
    .expect("accept an actual inherited operation over the vault population");
    let ModelRelationOutcome::Refuted { counterexample, .. } = outcome else {
        panic!("a checked false tuple over inherited operations: {outcome:?}");
    };
    let mut arguments = Vec::new();
    for trace in &counterexample.traces {
        let Some(fsl_replay::HyperStep::Model(step)) = trace.steps.last() else {
            panic!("a trace ends with its inherited step");
        };
        let receiver =
            ModelSystem::transition_receiver(&step.transition, ctx.bounds(), ctx.builder())
                .expect("native receiver admits")
                .expect("native transition records its receiver");
        let filament_exact::ValueType::Reference(declared) =
            &relation.parameters()[arguments.len()].1
        else {
            panic!("expected a receiver binder");
        };
        assert_ne!(
            receiver.object_type(),
            declared,
            "the witness keeps its most-specific type"
        );
        arguments.push(Value::Reference(receiver));
        let wire: serde_json::Value =
            serde_json::from_str(&step.transition.arguments()[0]).expect("native argument JSON");
        let integer = wire["value"]
            .as_str()
            .expect("integer text")
            .parse::<i128>()
            .expect("fixture integer fits");
        arguments.push(Value::Integer(fixture_integer_value(integer)));
    }
    let pair = encode_exact_relation_tuple(
        &package,
        &relation,
        &arguments,
        &SmtEncodingLimits::default(),
        &ctx,
    )
    .expect("subtype receiver conforms to its declaring binder");
    assert_native(
        &package,
        &relation,
        arguments,
        NativeResult::False,
        &mut ctx,
    );
    assert_probes(&pair, NativeResult::False);
}

fn rational_model_document() -> Vec<u8> {
    let mut doc: serde_json::Value =
        serde_json::from_slice(&hyper_world::document(false, false)).expect("vault model JSON");
    let identity = hyper_world::ident("Ratio");
    let origin = serde_json::json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity]}});
    let constraint = |keyword, value| {
        serde_json::json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": identity,
            "diagnosticCode": format!("rational.{keyword}"), "origin": origin,
        })
    };
    doc["types"][1]["fields"][0]["typeRef"] = serde_json::json!(identity);
    doc["types"][1]["operations"][0]["params"][0]["typeRef"] = serde_json::json!(identity);
    doc["types"].as_array_mut().expect("type array").push(serde_json::json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": hyper_world::PACKAGE, "name": "value_type"}, "roles": [],
        "origin": origin, "extensions": [], "unknownPolicy": "reject", "scalar": "rational",
        "constraints": [constraint("minNumerator", -2), constraint("maxNumerator", 2), constraint("minDenominator", 1), constraint("maxDenominator", 2)],
    }));
    serde_json::to_vec(&doc).expect("emit Rational model fixture")
}

#[trace("TC-900", "FR-315-AC-64", "FSpec-FR-837-AC-5")]
#[test]
fn exact_tuple_ignores_unread_rational_fields_preserving_production_refusal() {
    use fsl_eval::smt::{encode_smt_query, Refusal, SmtEncodingRefusal, SmtItem, SmtQueryKind};
    use fsl_replay_base::test_support::fixture_rational;
    use serde_json::json;

    let document = rational_model_document();
    let vault = || Vault::Custom("post Step using v on V::Vault::step { self.l = 0 }\n");
    let body = "let total: Rational[-2, 2; 1, 2] = x.i + y.i in total = rational(1, 1)";
    let (package, (relation, _), document) = relation_claims::package_and_relation_with_document(
        document.clone(),
        vault(),
        &declaration(body),
    );
    let input = || {
        bound_arguments(
            &relation,
            Value::Rational(fixture_rational(1, 2)),
            Value::Rational(fixture_rational(1, 2)),
        )
    };
    let cancel = filament_exact::Cancel::new();
    let root = crate::route::TestRoot::with_limits(UNLIMITED, &cancel);
    let mut ctx = root.exec();
    let limits = SmtEncodingLimits::default();
    let pair = encode_exact_relation_tuple(&package, &relation, &input(), &limits, &ctx)
        .expect("the exact tuple has no state reads");
    assert_native(
        &package,
        &relation,
        input().into(),
        NativeResult::Holds,
        &mut ctx,
    );
    assert_probes(&pair, NativeResult::Holds);

    let packages =
        fsl_model_intake::package_input([document.as_slice()], ctx.bounds(), ctx.builder())
            .expect("Rational model package");
    let mut snapshots = DocumentProvision::default();
    let snapshot = crate::shared_world::write_snapshot(
        &mut snapshots,
        "exact",
        hyper_world::PACKAGE,
        vec![json!({
            "population": hyper_world::ident("vaults"), "complete": true,
            "objects": [{"key": "v", "type": hyper_world::ident("Vault"), "fields": {
                "h": {"kind": "rational", "numerator": "1", "denominator": "2"}, "l": {"integer": "0"}
            }}]
        })],
    );
    let subjects = relation_claims::subjects(&package, &packages, &snapshots, &[snapshot]);
    assert!(
        matches!(encode_smt_query(&subjects[0], SmtItem::DeadlockFreedom, SmtQueryKind::Unrolling { depth: 1 }, &limits, &mut ctx), Err(SmtEncodingRefusal::Refused(Refusal::FieldSort { field, sort: "a Rational", .. })) if field == "h")
    );

    let (different, (state_relation, _), _) = relation_claims::package_and_relation_with_document(
        document,
        vault(),
        &declaration("x.self.h = y.self.h"),
    );
    assert!(matches!(
        encode_exact_relation_tuple(&different, &relation, &input(), &limits, &ctx),
        Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment {
            form: "relation outside the selected checked package",
            ..
        }))
    ));
    let read_arguments = bound_arguments(
        &state_relation,
        Value::Rational(fixture_rational(1, 2)),
        Value::Rational(fixture_rational(1, 2)),
    );
    assert!(matches!(
        encode_exact_relation_tuple(&different, &state_relation, &read_arguments, &limits, &ctx),
        Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment {
            form: "model-state read in an exact numeric tuple",
            ..
        }))
    ));

    let body = "let d: Decimal[0, 10; 0, 1; nearest-even] = decimal(1, 1) in d + d = d";
    let (rounded, (rounded_relation, _), _) =
        relation_claims::package_and_relation(Vault::Secure, &declaration(body));
    assert!(matches!(
        encode_exact_relation_tuple(
            &rounded,
            &rounded_relation,
            &integer_arguments(&rounded_relation),
            &limits,
            &ctx
        ),
        Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment {
            form: "decimal arithmetic with non-exact rounding",
            ..
        }))
    ));
}
