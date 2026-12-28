// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-315 (TC-900): `encode_smt_query`, the canonical SMT-LIB 2 encoding of a
//! model subject's transition relation and of a temporal item's proof
//! queries, over the `Counter` and `Slot` subjects.

use crate::support::{UnitSource, World};
use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::CheckedTemporalClause;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, PopulationUniverse};
use fsl_eval::smt::{
    encode_smt_query, Measure, MonitorTable, Refusal, SmtEncodingLimits, SmtEncodingRefusal,
    SmtItem, SmtQueryKind,
};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::observation::ObservationLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

const PACKAGE: &str = "test/smt";
const INFINITE: &str = "filament.temporal.infinite-trace/v1";
const BOUNDED: &str = "filament.temporal.event-position.false-extension/v1";

fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn wire_type(identity: &str, kind: &str, extra: Json) -> Json {
    let mut node = json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": kind}, "roles": [],
        "origin": origin(identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
    });
    for (name, value) in extra.as_object().expect("extra members") {
        node[name] = value.clone();
    }
    node
}

/// `Level`: `Int[0, 3]`.
fn level() -> Json {
    let identity = ident("Level");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0"), constraint("max", "3")]}),
    )
}

fn field(object: &str, name: &str, type_ref: &str, presence: &str) -> Json {
    let identity = ident(&format!("{object}/{name}"));
    json!({
        "identity": identity, "name": name, "typeRef": type_ref, "presence": presence,
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": origin(&identity),
    })
}

fn operation(object: &str, name: &str, modifies: &[&str]) -> Json {
    operation_with(object, name, &[], None, modifies, false)
}

/// An operation with `params` (name, type), an optional `result` type and a
/// frame that modifies `modifies` and, when `creates`, creates its object.
fn operation_with(
    object: &str,
    name: &str,
    params: &[(&str, String)],
    result: Option<String>,
    modifies: &[&str],
    creates: bool,
) -> Json {
    let identity = ident(&format!("{object}/{name}"));
    let params: Vec<Json> = params
        .iter()
        .map(|(parameter, type_ref)| {
            let parameter_identity = format!("{identity}/{parameter}");
            json!({
                "identity": parameter_identity, "name": parameter, "typeRef": type_ref,
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": origin(&parameter_identity),
            })
        })
        .collect();
    let mut node = json!({
        "identity": identity, "name": name, "params": params, "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {"modifies": modifies.iter()
            .map(|field| ident(&format!("{object}/{field}"))).collect::<Vec<_>>(),
            "creates": if creates { vec![ident(object)] } else { Vec::new() },
            "deletes": []},
    });
    if let Some(type_ref) = result {
        node["returns"] = json!({"typeRef": type_ref, "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}});
    }
    node
}

/// The domain package: one object type `object` with `fields` and
/// `operations`, and the population `objects` of it.
fn document(object: &str, fields: Vec<Json>, operations: Vec<Json>) -> Vec<u8> {
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    let object_identity = ident(object);
    let population = ident("objects");
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            level(),
            wire_type(&object_identity, "object_type", json!({
                "supertypes": [], "fields": fields, "operations": operations,
                "relationships": [],
            })),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [object_identity], "extent": "closed", "origin": origin(&population),
        }],
    })
    .to_string()
    .into_bytes()
}

/// A [`World`] with its clauses and the keys of the start objects, the
/// universe of the default query.
struct SmtQuery {
    world: World,
    keys: Vec<String>,
    clauses: Vec<CheckedTemporalClause>,
}

impl std::ops::Deref for SmtQuery {
    type Target = World;

    fn deref(&self) -> &World {
        &self.world
    }
}

/// The unit selecting `document` as `M` with `contracts` and, under the
/// profile `profile`, the clauses `formulas` over `variable: M::object`,
/// from one initial snapshot of `start`, each `(key, fields)`.
fn world(
    (object, variable): (&str, &str),
    document: &[u8],
    contracts: &str,
    profile: &str,
    formulas: &[&str],
    start: &[(&str, Json)],
) -> SmtQuery {
    world_with_activation(
        (object, variable),
        document,
        contracts,
        profile,
        "on origin",
        formulas,
        start,
    )
}

fn world_with_activation(
    (object, variable): (&str, &str),
    document: &[u8],
    contracts: &str,
    profile: &str,
    activation: &str,
    formulas: &[&str],
    start: &[(&str, Json)],
) -> SmtQuery {
    world_with_edited_graph(
        (object, variable),
        document,
        contracts,
        profile,
        (activation, |_| {}),
        formulas,
        start,
    )
}

/// As [`world_with_activation`], with the checked graph passed to `edit`
/// before it is linked: a package built by hand from the unit's.
fn world_with_edited_graph(
    (object, variable): (&str, &str),
    document: &[u8],
    contracts: &str,
    profile: &str,
    (activation, edit): (&str, fn(&mut SourceCheckedGraph)),
    formulas: &[&str],
    start: &[(&str, Json)],
) -> SmtQuery {
    let packages =
        fsl_model_intake::package_input([document], crate::shared_bounds(), &crate::builder())
            .unwrap();
    let clauses: String = formulas
        .iter()
        .enumerate()
        .map(|(index, formula)| {
            format!(
                "temporal C{index} using t over ({variable}: M::{object}) clock \"model-steps\" {activation} {{ {formula} }}\n"
            )
        })
        .collect();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{profile}\";\n\
         model M = \"{PACKAGE}\";\n\
         function Noop using v(): Boolean pure {{ true }}\n{contracts}{clauses}",
    );
    let mut graph = World::check_unit(
        &unit,
        &UnitSource {
            authority: "agent-ix",
            identity: "smt",
            path: "smt.native",
        },
        &packages,
        CheckMode::Linked,
        false,
    )
    .unwrap_or_else(|refusals| panic!("{unit}: the unit checks: {refusals:?}"));
    edit(&mut graph);
    let clauses: Vec<CheckedTemporalClause> = graph
        .checked()
        .temporal_clauses()
        .iter()
        .map(|node| crate::clause_copy(node.clause()))
        .collect();
    assert_eq!(clauses.len(), formulas.len(), "{unit}");

    let objects: Vec<Json> = start
        .iter()
        .map(|(key, fields)| json!({"key": key, "type": ident(object), "fields": fields}))
        .collect();
    SmtQuery {
        keys: start.iter().map(|(key, _)| (*key).to_owned()).collect(),
        clauses,
        world: World::of_graph(graph, packages, PACKAGE, &ident("objects"), json!(objects)),
    }
}

impl SmtQuery {
    fn subject(&self, keys: &[&str]) -> ModelSubject<'_> {
        ModelSubject {
            simulation: ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
                packages: &self.packages,
                snapshots: &self.snapshots,
                initial: vec![self.initial.clone()],
                universes: vec![PopulationUniverse {
                    population: DeclarationKey {
                        package: PACKAGE.to_owned(),
                        node: ident("objects"),
                    },
                    keys: keys.iter().map(|key| (*key).to_owned()).collect(),
                }],
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            proof_bounds: Vec::new(),
        }
    }

    fn query(&self, clause: usize, kind: SmtQueryKind) -> Result<String, SmtEncodingRefusal> {
        self.query_with_limits(clause, kind, &SmtEncodingLimits::default())
    }

    fn query_with_limits(
        &self,
        clause: usize,
        kind: SmtQueryKind,
        limits: &SmtEncodingLimits,
    ) -> Result<String, SmtEncodingRefusal> {
        let keys: Vec<&str> = self.keys.iter().map(String::as_str).collect();
        encode_smt_query(
            &self.subject(&keys),
            SmtItem::Clause(&self.clauses[clause]),
            kind,
            limits,
            &mut crate::ctx(),
        )
        .map(|script| String::from_utf8(script).expect("a script is UTF-8"))
    }

    fn without_initial_state(&self, keys: &[&str]) -> ModelSubject<'_> {
        let mut subject = self.subject(keys);
        subject.simulation.initial.clear();
        subject
    }

    fn deadlock(&self, kind: SmtQueryKind) -> Result<String, SmtEncodingRefusal> {
        let keys: Vec<&str> = self.keys.iter().map(String::as_str).collect();
        encode_smt_query(
            &self.subject(&keys),
            SmtItem::DeadlockFreedom,
            kind,
            &SmtEncodingLimits::default(),
            &mut crate::ctx(),
        )
        .map(|script| String::from_utf8(script).expect("a script is UTF-8"))
    }

    fn query_with(
        &self,
        keys: &[&str],
        clause: usize,
        kind: SmtQueryKind,
    ) -> Result<String, SmtEncodingRefusal> {
        encode_smt_query(
            &self.subject(keys),
            SmtItem::Clause(&self.clauses[clause]),
            kind,
            &SmtEncodingLimits::default(),
            &mut crate::ctx(),
        )
        .map(|script| String::from_utf8(script).expect("a script is UTF-8"))
    }
}

/// FR-315-AC-44: temporal query encoding reads caller-supplied limits,
/// including zero, exact and one-short boundaries.
#[trace("TC-1250", "FR-315-AC-40", "FR-315-AC-44")]
#[test]
fn encoding_limits_apply_at_zero_exact_and_one_short_values() {
    let world = counter(BOUNDED, &["always[0,3] holds(c.value <= 3)"]);
    let kind = SmtQueryKind::Unrolling { depth: 3 };
    let default = world.query(0, kind).expect("default limits encode");
    let mut limits = SmtEncodingLimits {
        max_constants: 8,
        ..SmtEncodingLimits::default()
    };
    assert_eq!(
        world.query_with_limits(0, kind, &limits),
        Ok(default.clone())
    );

    limits.max_applications = 1;
    assert_eq!(
        world.query_with_limits(0, kind, &limits),
        Ok(default.clone())
    );
    limits.max_applications = 0;
    assert!(matches!(
        world.query_with_limits(0, kind, &limits),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Applications,
            value: 1,
            limit: 0,
            setting: "smt_encoding.max_applications",
        }))
    ));

    limits.max_applications = 1 << 16;
    limits.max_candidates = 4;
    assert_eq!(
        world.query_with_limits(0, kind, &limits),
        Ok(default.clone())
    );
    limits.max_candidates = 3;
    assert!(matches!(
        world.query_with_limits(0, kind, &limits),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Candidates,
            value: 4,
            limit: 3,
            setting: "smt_encoding.max_candidates",
        }))
    ));

    for max_constants in [7, 0] {
        limits.max_constants = max_constants;
        assert!(matches!(
            world.query_with_limits(0, kind, &limits),
            Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
                measure: Measure::Constants,
                value: 8,
                limit,
                setting: "smt_encoding.max_constants",
            })) if limit == max_constants
        ));
    }

    let script_bytes = u64::try_from(default.len()).expect("script length fits u64");
    limits = SmtEncodingLimits {
        max_script_bytes: 1,
        ..SmtEncodingLimits::default()
    };
    assert!(matches!(
        world.query_with_limits(0, kind, &limits),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::ScriptBytes,
            value,
            limit: 1,
            setting: "smt_encoding.max_script_bytes",
        })) if value > 1
    ));
    assert_eq!(
        world.query_with_limits(0, kind, &limits),
        world.query_with_limits(0, kind, &limits),
        "the one-byte refusal is deterministic"
    );
    limits.max_script_bytes = script_bytes;
    assert_eq!(
        world.query_with_limits(0, kind, &limits),
        Ok(default.clone())
    );
    limits.max_script_bytes -= 1;
    assert!(matches!(
        world.query_with_limits(0, kind, &limits),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::ScriptBytes,
            limit,
            ..
        })) if limit == script_bytes - 1
    ));
}

/// FR-315-AC-44: monitor atom and state caps are supplied by the same request.
#[trace("TC-1250", "FR-315-AC-40", "FR-315-AC-44")]
#[test]
fn monitor_encoding_limits_accept_exact_and_reject_zero_or_one_short() {
    let world = counter(
        INFINITE,
        &["always (holds(c.value = 3) implies always holds(c.value = 3))"],
    );
    let kind = SmtQueryKind::Unrolling { depth: 1 };
    let default = world.query(0, kind).expect("default monitor limits encode");
    let mut limits = SmtEncodingLimits {
        max_monitor_atoms: 2,
        ..SmtEncodingLimits::default()
    };
    assert_eq!(
        world.query_with_limits(0, kind, &limits),
        Ok(default.clone())
    );
    for max_monitor_atoms in [1, 0] {
        limits.max_monitor_atoms = max_monitor_atoms;
        assert!(matches!(
            world.query_with_limits(0, kind, &limits),
            Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
                measure: Measure::MonitorAtoms,
                value: 2,
                limit,
                setting: "smt_encoding.max_monitor_atoms",
            })) if limit == max_monitor_atoms
        ));
    }

    let exact_states = 3;
    limits.max_monitor_atoms = 2;
    limits.max_monitor_states = exact_states;
    assert_eq!(
        world.query_with_limits(0, kind, &limits),
        Ok(default.clone())
    );
    limits.max_monitor_states = exact_states - 1;
    assert!(matches!(
        world.query_with_limits(0, kind, &limits),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::MonitorStates,
            limit,
            setting: "smt_encoding.max_monitor_states",
            ..
        })) if limit == exact_states - 1
    ));
    limits.max_monitor_states = 1;
    let too_small = world.query_with_limits(0, kind, &limits);
    assert!(matches!(
        &too_small,
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::MonitorStates,
            value,
            limit: 1,
            setting: "smt_encoding.max_monitor_states",
        })) if *value > 1
    ));
    assert_eq!(
        too_small,
        world.query_with_limits(0, kind, &limits),
        "the one-state refusal is deterministic"
    );
}

#[test]
fn monitor_alphabet_width_overflow_is_a_typed_size_refusal() {
    let atoms = (0..63)
        .map(|value| format!("holds(c.value <= {value})"))
        .collect::<Vec<_>>();
    let body = format!("always ({})", atoms.join(" and "));
    let formulas = [body.as_str()];
    let world = world_with_activation(
        ("Counter", "c"),
        &document(
            "Counter",
            vec![field("Counter", "value", &ident("Level"), "required")],
            vec![operation("Counter", "inc", &["value"])],
        ),
        COUNTER_CONTRACT,
        INFINITE,
        "on each (q: M::Counter) when (c.value >= 0)",
        &formulas,
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let limits = SmtEncodingLimits {
        max_monitor_atoms: 64,
        ..SmtEncodingLimits::default()
    };

    assert!(matches!(
        world.query_with_limits(0, SmtQueryKind::Unrolling { depth: 1 }, &limits),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::MonitorAtoms,
            value: 64,
            limit: 63,
            setting: "smt_encoding.max_monitor_atoms",
        }))
    ));
}

/// `Counter`: `value: Int[0, 3]`, operation `inc` modifying it, guarded by
/// `value < 3`.
const COUNTER_CONTRACT: &str = "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
     post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";

fn counter(profile: &str, formulas: &[&str]) -> SmtQuery {
    counter_with(COUNTER_CONTRACT, profile, formulas)
}

#[trace("FR-315-AC-67", "FR-315-AC-68")]
#[test]
fn exact_model_preserves_decimal_payloads_through_a_native_step() {
    use filament_exact::{Integer, Rational};
    use fsl_eval::model_subject::AtomStop;
    use fsl_eval::simulation::model::ClauseOutcome;
    use fsl_eval::smt::{
        encode_exact_model_candidate, ExactModelFailure, ExactModelFamily, ExactModelValue,
    };
    use fsl_semantics::model::observation::document_reference;

    let mut rate = field(
        "Counter",
        "rate",
        "ix://filament/native/Decimal",
        "required",
    );
    rate["decimal"] = json!({"precision": 3, "scale": 2});
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required"), rate],
        vec![operation("Counter", "inc", &["value"])],
    );
    let mut world = world(
        ("Counter", "c"),
        &document,
        COUNTER_CONTRACT,
        BOUNDED,
        &[
            "always[0,1] holds(c.rate = c.rate and c.value = 0)",
            "always[0,2] holds(c.rate = c.rate and c.value = 0)",
            "always[0,1] holds(if c.value = 0 then false else (let d: Decimal[0, 20; 0, 2; exact] = decimal(1,0) in d / decimal(3,0) = d))",
            "always[0,1] holds(if c.value = 0 then true else (let d: Decimal[0, 20; 0, 2; exact] = decimal(1,0) in d / decimal(3,0) = d))",
            "always[0,4] holds(c.rate = c.rate and c.value <= 3)",
        ],
        &[(
            "c",
            json!({"value": {"integer": "0"}, "rate": {"kind": "decimal", "coefficient": "15", "scale": "1"}}),
        )],
    );
    let mut second: Json =
        serde_json::from_slice(&world.snapshots[&world.initial]).expect("a fixture snapshot");
    second["identity"]["identity"] = json!("s1");
    second["populations"][0]["objects"][0]["fields"]["rate"] =
        json!({"kind": "decimal", "coefficient": "150", "scale": "2"});
    let second = serde_json::to_vec(&second).expect("a second fixture snapshot");
    let second_ref = document_reference(&second).expect("second snapshot identity");
    world.world.snapshots.insert(second_ref.clone(), second);
    let mut subject = world.subject(&["c"]);
    subject.simulation.initial.push(second_ref);
    let encode = |clause: usize, limits: &SmtEncodingLimits| {
        encode_exact_model_candidate(
            &subject,
            &world.clauses[clause],
            1,
            limits,
            &mut crate::ctx(),
        )
    };
    let query = encode(0, &SmtEncodingLimits::default()).expect("the exact candidate encodes");
    assert_eq!(
        query.first_exact_field(ExactModelFamily::Decimal),
        Some(("c", "rate"))
    );
    assert!(query
        .first_exact_predicate_node(ExactModelFamily::Decimal)
        .is_some());
    assert_eq!(query.first_exact_field(ExactModelFamily::Rational), None);
    assert_eq!(
        query.first_exact_predicate_node(ExactModelFamily::Rational),
        None
    );
    let script = std::str::from_utf8(query.bytes()).expect("SMT-LIB UTF-8");
    assert!(script.starts_with("(set-logic QF_NIRA)\n"));
    assert!(script.contains("(declare-const s0.c.value Int)\n"));
    assert!(script.contains("(declare-const s0.c.rate Real)\n"));
    assert!(script.contains("(= s0.c.rate.repr 0)") && script.contains("(= s0.c.rate.repr 1)"));
    assert!(script.contains("(= s1.c.rate.repr s0.c.rate.repr)"));
    let bytes = u64::try_from(query.bytes().len()).expect("fixture SMT-LIB length fits u64");
    let exact_fit = SmtEncodingLimits {
        max_constants: 8,
        max_script_bytes: bytes,
        ..Default::default()
    };
    assert_eq!(
        encode(0, &exact_fit).expect("exact-fit limits").bytes(),
        query.bytes()
    );
    assert!(matches!(
        encode(
            0,
            &SmtEncodingLimits {
                max_script_bytes: bytes - 1,
                ..exact_fit
            }
        ),
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::ScriptBytes,
            ..
        }))
    ));
    assert!(matches!(
        world.query(0, SmtQueryKind::Unrolling { depth: 1 }),
        Err(SmtEncodingRefusal::Refused(Refusal::FieldSort { .. }))
    ));

    let real = || {
        let ctx = crate::ctx();
        Rational::from_parts(
            &Integer::from(3_i64),
            &Integer::from(2_i64),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("the exact decimal magnitude")
    };
    let integer = |value| ExactModelValue::Int(Integer::from(value));
    let mut model = BTreeMap::from([
        ("h0", ExactModelValue::Bool(false)),
        ("h1", ExactModelValue::Bool(false)),
        ("s0.c.value", integer(0_i64)),
        ("s1.c.value", integer(1_i64)),
        ("s0.c.rate", ExactModelValue::Real(real())),
        ("s1.c.rate", ExactModelValue::Real(real())),
        ("s0.c.rate.repr", integer(0_i64)),
        ("s1.c.rate.repr", integer(0_i64)),
    ]);
    let prefix = query
        .recover(|name| model.get(name), &mut crate::ctx())
        .expect("the decoded trace agrees with native execution")
        .expect("the real increment violates the item");
    assert_eq!(prefix.initial_state, 0);
    assert_eq!(prefix.steps.len(), 1);
    assert!(prefix.undefined.is_none());
    let short = encode(1, &SmtEncodingLimits::default()).expect("the shorter unrolling encodes");
    assert!(short
        .recover(|name| model.get(name), &mut crate::ctx())
        .expect("short native trace")
        .is_none());
    let earlier =
        encode(2, &SmtEncodingLimits::default()).expect("the earlier rejection fixture encodes");
    let recovered = earlier
        .recover(|name| model.get(name), &mut crate::ctx())
        .expect("an earlier rejection precedes the later native refusal")
        .expect("a formula candidate through the cover");
    assert_eq!(recovered.steps.len(), 1);
    assert!(recovered.undefined.is_none());
    let refused =
        encode(3, &SmtEncodingLimits::default()).expect("the Decimal refusal fixture encodes");
    assert!(matches!(
        refused.recover(|name| model.get(name), &mut crate::ctx()),
        Err(ExactModelFailure::Atom { position: 1, cause: AtomStop::Refused(outcome) })
            if matches!(*outcome, ClauseOutcome::KernelRefused(filament_exact::Refusal::InexactDecimal { .. }))
    ));
    model.insert("s1.c.rate.repr", integer(1_i64));
    assert!(matches!(
        query.recover(|name| model.get(name), &mut crate::ctx()),
        Err(ExactModelFailure::Model { position: 1 })
    ));

    let terminal = encode_exact_model_candidate(
        &subject,
        &world.clauses[4],
        4,
        &SmtEncodingLimits::default(),
        &mut crate::ctx(),
    )
    .expect("terminal false-extension fixture encodes");
    let mut model: BTreeMap<_, _> = (0_i64..=3)
        .flat_map(|position| {
            [
                (format!("h{position}"), ExactModelValue::Bool(false)),
                (format!("s{position}.c.value"), integer(position)),
                (format!("s{position}.c.rate"), ExactModelValue::Real(real())),
                (format!("s{position}.c.rate.repr"), integer(0_i64)),
            ]
        })
        .collect();
    model.insert("h4".to_owned(), ExactModelValue::Bool(true));
    let recovered = terminal
        .recover(|name| model.get(name), &mut crate::ctx())
        .expect("the end flag agrees with native terminality")
        .expect("the false end letter refutes always");
    assert_eq!(recovered.steps.len(), 3);
    assert!(recovered.undefined.is_none());
}

#[trace("FR-315-AC-67", "FR-315-AC-68")]
#[test]
fn unvisited_helper_preserves_the_legacy_query_and_exact_predicate_footprint() {
    use fsl_eval::smt::{encode_exact_model_candidate, ExactModelFamily};

    let load = |other: Option<&str>| {
        let mut operations = vec![operation("Counter", "inc", &["value"])];
        let mut contracts = COUNTER_CONTRACT.to_owned();
        if let Some(other) = other {
            operations.push(operation_with(
                "Counter",
                "aux",
                &[("peer", ident(other))],
                None,
                &[],
                false,
            ));
            contracts.push_str("pre Aux using v on M::Counter::aux { Noop() }\n");
        }
        let raw = document(
            "Counter",
            vec![field("Counter", "value", &ident("Level"), "required")],
            operations,
        );
        let mut raw: Json = serde_json::from_slice(&raw).expect("domain document");
        raw["types"]
            .as_array_mut()
            .expect("declared types")
            .push(wire_type(
                &ident("Other"),
                "object_type",
                json!({"supertypes": [], "fields": [], "operations": [], "relationships": []}),
            ));
        raw["populations"][0]["members"]
            .as_array_mut()
            .expect("population members")
            .push(json!(ident("Other")));
        let raw = serde_json::to_vec(&raw).expect("the extra type has no initial instances");
        world(("Counter", "c"), &raw, &contracts, BOUNDED, &[
            "always[0,1] holds(c.value <= 3)",
            "always[0,1] holds(let q: Rational[-4,4;1,4] = 1 / (c.value + 1) in q > rational(0,1))",
        ], &[("c", json!({"value": {"integer": "0"}}))])
    };
    let baseline = load(None);
    let unvisited = load(Some("Other"));
    let kind = SmtQueryKind::Unrolling { depth: 1 };
    let limits = SmtEncodingLimits {
        max_applications: 1,
        ..Default::default()
    };
    let expected = baseline
        .query_with_limits(0, kind, &limits)
        .expect("ordinary legacy query");
    assert!(expected.starts_with("(set-logic QF_LIA)\n"));
    assert_eq!(
        unvisited
            .query_with_limits(0, kind, &limits)
            .expect("the helper has no application"),
        expected
    );

    let before = encode_exact_model_candidate(
        &baseline.subject(&["c"]),
        &baseline.clauses[1],
        1,
        &limits,
        &mut crate::ctx(),
    )
    .expect("the baseline exact predicate encodes");
    let after = encode_exact_model_candidate(
        &unvisited.subject(&["c"]),
        &unvisited.clauses[1],
        1,
        &limits,
        &mut crate::ctx(),
    )
    .expect("the exact query does not read the helper either");
    assert_eq!(after.bytes(), before.bytes());
    assert_eq!(after.first_exact_field(ExactModelFamily::Rational), None);
    let node = after
        .first_exact_predicate_node(ExactModelFamily::Rational)
        .expect("the demanded Rational expression has an original node");
    assert_eq!(
        before.first_exact_predicate_node(ExactModelFamily::Rational),
        Some(node)
    );
    assert_eq!(
        after.first_exact_predicate_node(ExactModelFamily::Decimal),
        None
    );

    let demanded = load(Some("Counter"));
    assert!(matches!(demanded.query(0, kind),
        Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment { form: "call", locus }))
            if locus.clause == "Aux"
    ));
}

/// Over `Counter` with the universe `[c]`, an initial state holding no
/// object and `setTo(n: Integer)`: row 8 `no-instance` comes before row 9
/// `object-lifecycle` and row 12 `parameter-domain`.
#[trace("TC-900", "FR-315-AC-62")]
#[test]
fn no_instance_precedes_the_lifecycle_and_parameter_domain_rows() {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation_with(
            "Counter",
            "setTo",
            &[("n", "ix://filament/native/Integer".to_owned())],
            None,
            &["value"],
            false,
        )],
    );
    let world = world(
        ("Counter", "c"),
        &document,
        "",
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[],
    );
    let refused = world
        .query_with(&["c"], 0, SmtQueryKind::InductionBase { depth: 1 })
        .expect_err("no key is admitted");
    assert!(
        matches!(refused, SmtEncodingRefusal::Refused(Refusal::NoInstance)),
        "{refused:?}"
    );
    assert_eq!((refused.code(), refused.row()), (Some("no-instance"), 8));
}

#[trace("TC-1201", "FR-315-AC-33")]
#[test]
fn bounded_on_each_queries_use_the_finite_monitor_and_end_letter() {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation("Counter", "inc", &["value"])],
    );
    let contract = "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
        post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n";
    let world = world_with_activation(
        ("Counter", "c"),
        &document,
        contract,
        BOUNDED,
        "on each (q: M::Counter)",
        &["eventually[0,1] holds(c.value = 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("encodes");
    assert_eq!(
        declared(&script),
        [
            "s0.c.value Int)",
            "m0.0 Int)",
            "h0 Bool)",
            "s1.c.value Int)",
            "m1.0 Int)",
            "h1 Bool)",
            "s2.c.value Int)",
            "m2.0 Int)",
            "h2 Bool)",
        ]
    );
    has(&script, "(assert (= s0.c.value 0))");
    has(&script, "(assert (not h0))");
    let all = assertions(&script);
    let shown: Vec<String> = all.iter().map(show).collect();
    for position in 0..=2 {
        assert!(shown.contains(&format!(
            "(and (<= 0 s{position}.c.value) (<= s{position}.c.value 3))"
        )));
        assert!(shown.contains(&format!("(and (<= 0 m{position}.0) (<= m{position}.0 2))")));
    }
    assert!(shown.iter().any(|assertion| {
        assertion.starts_with("(and (= h1 (or h0 (not ")
            && assertion.contains("(or h1 (and (< s0.c.value 3)")
            && !assertion.contains("(= s1.c.value s0.c.value)")
    }));
    assert!(shown.iter().any(|assertion| {
        assertion.starts_with("(and (= h2 (or h1 (not ")
            && assertion.contains("(or h2 (and (< s1.c.value 3)")
            && !assertion.contains("(= s2.c.value s1.c.value)")
    }));
    assert!(shown.contains(&"(=> (not (= s0.c.value 3)) (= m0.0 1))".to_owned()));
    assert!(shown.contains(&"(=> (= s0.c.value 3) (= m0.0 0))".to_owned()));
    assert!(shown.contains(&"(=> h0 (= m0.0 0))".to_owned()));
    let negated = operands(all.last().expect("negated property"), "or");
    assert_eq!(negated.len(), 6, "{negated:?}");
    for position in 0..=2 {
        assert_eq!(negated[position * 2], format!("(= m{position}.0 2)"));
        let postcondition_failure = &negated[position * 2 + 1];
        assert!(postcondition_failure.contains(&format!("(not h{position})")));
        assert!(postcondition_failure.contains(&format!("(+ s{position}.c.value 1)")));
    }
    assert_eq!(
        script,
        world
            .query(0, SmtQueryKind::Unrolling { depth: 2 })
            .expect("encodes identically")
    );
    world
        .query(0, SmtQueryKind::InductionBase { depth: 1 })
        .expect("encodes the induction base");
    let step = world
        .query(0, SmtQueryKind::InductionStep { depth: 1 })
        .expect("encodes the induction step");
    let step_assertions: Vec<String> = assertions(&step).iter().map(show).collect();
    assert!(!step.contains("(= s0.c.value 0)"), "{step}");
    assert!(!step_assertions.contains(&"(not h0)".to_owned()), "{step}");
    let step_implication_targets: Vec<String> = assertions(&step)
        .iter()
        .filter_map(implication_target)
        .collect();
    assert!(!step_implication_targets
        .iter()
        .any(|target| target.starts_with("(= m0.0 ")));
    assert!(step_assertions.contains(
        &"(not (and (= h1 h0) (or h1 (= s1.c.value s0.c.value)) (= m1.0 m0.0)))".to_owned()
    ));
}

#[trace("TC-1201", "FR-315-AC-36")]
#[test]
fn guarded_infinite_and_bounded_items_preserve_monitor_and_guard_failures() {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation("Counter", "inc", &["value"])],
    );
    let contract = "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
        post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n";
    let infinite = world_with_activation(
        ("Counter", "c"),
        &document,
        contract,
        INFINITE,
        "on each (q: M::Counter) when (c.value >= 3)",
        &["always holds(c.value <= 1)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = infinite
        .query(0, SmtQueryKind::Unrolling { depth: 1 })
        .expect("guarded infinite item encodes");
    assert_eq!(
        declared(&script),
        [
            "s0.c.value Int)",
            "m0.0 Int)",
            "s1.c.value Int)",
            "m1.0 Int)",
        ]
    );
    assert!(!script.contains("h0"), "{script}");
    let infinite_assertions: Vec<String> = assertions(&script).iter().map(show).collect();
    for expected in [
        "(=> (and (not (>= s0.c.value 3)) (not (<= s0.c.value 1))) (= m0.0 0))",
        "(=> (and (>= s0.c.value 3) (not (<= s0.c.value 1))) (= m0.0 1))",
        "(=> (and (not (>= s0.c.value 3)) (<= s0.c.value 1)) (= m0.0 0))",
        "(=> (and (>= s0.c.value 3) (<= s0.c.value 1)) (= m0.0 2))",
    ] {
        assert!(
            infinite_assertions.contains(&expected.to_owned()),
            "{expected}\n{script}"
        );
    }
    assert!(infinite_assertions.iter().any(|assertion| {
        assertion.starts_with("(or ") && assertion.contains("(= s1.c.value s0.c.value)")
    }));
    for letters in [
        "(not (>= s1.c.value 3)) (not (<= s1.c.value 1))",
        "(>= s1.c.value 3) (not (<= s1.c.value 1))",
        "(not (>= s1.c.value 3)) (<= s1.c.value 1)",
        "(>= s1.c.value 3) (<= s1.c.value 1)",
    ] {
        let expected = format!("(=> (and (= m0.0 1) (and {letters})) (= m1.0 1))");
        assert!(
            infinite_assertions.contains(&expected),
            "{expected}\n{script}"
        );
    }

    let bounded = world_with_activation(
        ("Counter", "c"),
        &document,
        contract,
        BOUNDED,
        "on each (q: M::Counter) when (c.value < 2 and c.value + 2 = c.value)",
        &["eventually[0,3] holds(c.value = 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = bounded
        .query(0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("guarded bounded item encodes");
    let bounded_declarations = declared(&script);
    assert_eq!(
        bounded_declarations,
        [
            "s0.c.value Int)",
            "m0.0 Int)",
            "h0 Bool)",
            "s1.c.value Int)",
            "m1.0 Int)",
            "h1 Bool)",
            "s2.c.value Int)",
            "m2.0 Int)",
            "h2 Bool)",
        ]
    );
    let bounded_assertions = assertions(&script);
    let negated = operands(bounded_assertions.last().expect("negated property"), "or");
    assert_eq!(negated.len(), 9, "{negated:?}");
    for position in 0..=2 {
        assert_eq!(negated[position * 3], format!("(= m{position}.0 4)"));
        assert_eq!(
            negated[position * 3 + 1],
            format!(
                "(and (not h{position}) (not (=> (< s{position}.c.value 2) (and (<= 0 (+ s{position}.c.value 2)) (<= (+ s{position}.c.value 2) 3)))))"
            )
        );
        let postcondition_failure = &negated[position * 3 + 2];
        assert!(postcondition_failure.starts_with(&format!(
            "(and (not h{position}) (and (< s{position}.c.value 3)"
        )));
        assert!(postcondition_failure.contains(&format!("(+ s{position}.c.value 1)")));
        assert!(!postcondition_failure.contains(&format!("(not (= s{position}.c.value 3))")));
    }
}

/// FR-315-AC-58: a package built by hand, whose guard keeps a `value` read
/// that the source unit's left conjunct protects, over two instances of which
/// only `d` lacks the field. Of the negated property's disjuncts only `d`'s
/// condition failure at position 2 is satisfiable, on one path.
#[trace("TC-1201", "FR-315-AC-58")]
#[test]
fn a_hand_built_guards_only_failure_is_one_instances_at_position_two() {
    // `inc` writes the receiver's `value` only (FR-154).
    let mut inc = operation("Counter", "inc", &[]);
    inc["frame"]["modifies_receiver"] = json!([ident("Counter/value")]);
    let document = document(
        "Counter",
        vec![
            field("Counter", "value", &ident("Level"), "required"),
            field("Counter", "held", &ident("Level"), "optional"),
        ],
        vec![inc],
    );
    let contract = "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
        post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n";
    let world = world_with_edited_graph(
        ("Counter", "c"),
        &document,
        contract,
        BOUNDED,
        (
            "on each (q: M::Counter) \
             when (present(c.held) and (c.value < 2 or value(c.held) = 0))",
            |graph| graph.drop_temporal_guard_left_conjunct_after_s3(0),
        ),
        &["eventually[0,3] holds(c.value = 3)"],
        &[
            (
                "c",
                json!({"value": {"integer": "0"}, "held": {"present": {"integer": "0"}}}),
            ),
            (
                "d",
                json!({"value": {"integer": "0"}, "held": {"absent": {}}}),
            ),
        ],
    );
    let script = world
        .query_with(&["c", "d"], 0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("the hand-built item encodes");
    let negated = assertions(&script).pop().expect("the negated property");
    let disjuncts = operands(&negated, "or");
    let failure = |position: u64, object: &str| {
        format!(
            "(and (not h{position}) (not (=> (not (< s{position}.{object}.value 2)) \
             s{position}.{object}.held.present)))"
        )
    };
    for position in 0..=2 {
        for object in ["c", "d"] {
            assert!(
                disjuncts.contains(&failure(position, object)),
                "{disjuncts:#?}"
            );
        }
    }

    let negated_line = format!("(assert {})", show(&negated));
    let unrolling: Vec<&str> = script
        .lines()
        .filter(|line| *line != negated_line)
        .collect();
    assert_eq!(unrolling.len() + 1, script.lines().count());
    let unrolling = unrolling.join("\n");
    let satisfied: Vec<&String> = disjuncts
        .iter()
        .filter(|disjunct| satisfiable(&format!("{unrolling}\n(assert {disjunct})")))
        .collect();
    assert_eq!(satisfied, [&failure(2, "d")]);
    // Every model of that disjunct holds this path: `inc` on `d`, twice.
    assert_unsat(&format!(
        "{unrolling}\n(assert {})\n(assert (not (and (= s0.c.value 0) (= s1.c.value 0) \
         (= s2.c.value 0) (= s0.d.value 0) (= s1.d.value 1) (= s2.d.value 2))))",
        failure(2, "d")
    ));
}

#[trace("TC-1201", "FR-315-AC-38")]
#[test]
fn monitor_queries_encode_one_monitor_per_over_binding() {
    // `inc` writes the receiver's `value` only (FR-154).
    let mut inc = operation("Counter", "inc", &[]);
    inc["frame"]["modifies_receiver"] = json!([ident("Counter/value")]);
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![inc],
    );
    let contract = "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
        post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n";
    let world = world(
        ("Counter", "x"),
        &document,
        contract,
        INFINITE,
        &["always (holds(x.value = 1) implies eventually[0,1] holds(x.value = 2))"],
        &[
            ("c", json!({"value": {"integer": "0"}})),
            ("d", json!({"value": {"integer": "0"}})),
        ],
    );
    let script = world
        .query_with(&["c", "d"], 0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("the multi-instance monitor item encodes");
    assert_eq!(
        declared(&script),
        [
            "s0.c.value Int)",
            "s0.d.value Int)",
            "m0.0 Int)",
            "m0.1 Int)",
            "s1.c.value Int)",
            "s1.d.value Int)",
            "m1.0 Int)",
            "m1.1 Int)",
            "s2.c.value Int)",
            "s2.d.value Int)",
            "m2.0 Int)",
            "m2.1 Int)",
        ]
    );
    let all = assertions(&script);
    let shown: Vec<String> = all.iter().map(show).collect();
    for (index, object) in ["c", "d"].iter().enumerate() {
        let first_position: Vec<&String> = shown
            .iter()
            .filter(|assertion| {
                let term = parse(assertion).remove(0);
                implication_target(&term)
                    .is_some_and(|target| target.starts_with(&format!("(= m0.{index} ")))
            })
            .collect();
        assert_eq!(first_position.len(), 4, "{first_position:?}");
        for assertion in first_position {
            assert!(
                assertion.contains(&format!("s0.{object}.value")),
                "{assertion}"
            );
            let other = if *object == "c" { "d" } else { "c" };
            assert!(
                !assertion.contains(&format!("s0.{other}.value")),
                "{assertion}"
            );
        }
        for position in 1..=2 {
            let transitions: Vec<&String> = shown
                .iter()
                .filter(|assertion| {
                    let term = parse(assertion).remove(0);
                    implication_target(&term).is_some_and(|target| {
                        target.starts_with(&format!("(= m{position}.{index} "))
                    })
                })
                .collect();
            assert_eq!(transitions.len(), 12, "{transitions:?}");
            assert!(transitions.iter().all(|assertion| {
                assertion.contains(&format!("s{position}.{object}.value"))
                    && !assertion.contains(&format!(
                        "s{position}.{}.value",
                        if *object == "c" { "d" } else { "c" }
                    ))
            }));
        }
    }
    let negated = operands(all.last().expect("negated property"), "or");
    assert_eq!(negated.len(), 12, "{negated:?}");
    for position in 0..=2 {
        let base = usize::try_from(position).expect("position fits usize") * 4;
        assert_eq!(negated[base], format!("(= m{position}.0 2)"));
        assert_eq!(negated[base + 1], format!("(= m{position}.1 2)"));
        assert!(negated[base + 2].contains(&format!("s{position}.c.value")));
        assert!(negated[base + 3].contains(&format!("s{position}.d.value")));
    }
    let step = world
        .query_with(&["c", "d"], 0, SmtQueryKind::InductionStep { depth: 1 })
        .expect("the multi-instance induction step encodes");
    let step_assertions: Vec<String> = assertions(&step).iter().map(show).collect();
    assert!(step_assertions.contains(
        &"(not (and (= s1.c.value s0.c.value) (= s1.d.value s0.d.value) (= m1.0 m0.0) (= m1.1 m0.1)))".to_owned()
    ));
}

fn counter_with(contracts: &str, profile: &str, formulas: &[&str]) -> SmtQuery {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation("Counter", "inc", &["value"])],
    );
    world(
        ("Counter", "c"),
        &document,
        contracts,
        profile,
        formulas,
        &[("c", json!({"value": {"integer": "0"}}))],
    )
}

// ---------------------------------------------------------------------------
// A solver-free reading of a script: satisfiability by search over small
// domains, so a test can tell an unsat query from a sat one.
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum Sexp {
    Atom(String),
    List(Vec<Sexp>),
}

fn parse(text: &str) -> Vec<Sexp> {
    let spaced = text.replace('(', " ( ").replace(')', " ) ");
    let mut stack: Vec<Vec<Sexp>> = vec![Vec::new()];
    for token in spaced.split_whitespace() {
        match token {
            "(" => stack.push(Vec::new()),
            ")" => {
                let done = stack.pop().expect("balanced");
                stack.last_mut().expect("balanced").push(Sexp::List(done));
            }
            atom => stack
                .last_mut()
                .expect("balanced")
                .push(Sexp::Atom(atom.to_owned())),
        }
    }
    stack.pop().expect("balanced")
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Val {
    Bool(bool),
    Int(i64),
}

fn constants(term: &Sexp, names: &BTreeMap<String, usize>, found: &mut Vec<usize>) {
    match term {
        Sexp::Atom(name) => {
            if let Some(index) = names.get(name) {
                found.push(*index);
            }
        }
        Sexp::List(items) => items.iter().for_each(|item| constants(item, names, found)),
    }
}

fn eval(term: &Sexp, names: &BTreeMap<String, usize>, env: &[Val]) -> Val {
    let int = |value: Val| match value {
        Val::Int(value) => value,
        Val::Bool(_) => panic!("an integer was expected"),
    };
    let boolean = |value: Val| match value {
        Val::Bool(value) => value,
        Val::Int(_) => panic!("a Boolean was expected"),
    };
    match term {
        Sexp::Atom(atom) => match atom.as_str() {
            "true" => Val::Bool(true),
            "false" => Val::Bool(false),
            _ => match names.get(atom) {
                Some(index) => env[*index],
                None => Val::Int(atom.parse().expect("a numeral")),
            },
        },
        Sexp::List(items) => {
            let Some(Sexp::Atom(head)) = items.first() else {
                panic!("an application")
            };
            let operands: Vec<Val> = items[1..]
                .iter()
                .map(|item| eval(item, names, env))
                .collect();
            match (head.as_str(), operands.as_slice()) {
                ("not", [only]) => Val::Bool(!boolean(*only)),
                ("and", all) => Val::Bool(all.iter().all(|value| boolean(*value))),
                ("or", all) => Val::Bool(all.iter().any(|value| boolean(*value))),
                ("=>", [left, right]) => Val::Bool(!boolean(*left) || boolean(*right)),
                ("=", [left, right]) => Val::Bool(left == right),
                ("<=", [left, right]) => Val::Bool(int(*left) <= int(*right)),
                ("<", [left, right]) => Val::Bool(int(*left) < int(*right)),
                (">=", [left, right]) => Val::Bool(int(*left) >= int(*right)),
                (">", [left, right]) => Val::Bool(int(*left) > int(*right)),
                ("+", all) => Val::Int(all.iter().map(|value| int(*value)).sum()),
                ("-", [only]) => Val::Int(-int(*only)),
                ("-", [left, right]) => Val::Int(int(*left) - int(*right)),
                ("*", [left, right]) => Val::Int(int(*left) * int(*right)),
                ("mod", [left, right]) => Val::Int(int(*left).rem_euclid(int(*right))),
                ("ite", [test, then, other]) => {
                    if boolean(*test) {
                        *then
                    } else {
                        *other
                    }
                }
                other => panic!("an unknown operator {other:?}"),
            }
        }
    }
}

/// The values an Integer constant ranges over in the search below. Every
/// ranged constant of the fixtures lies inside it (`Int[0, 3]`), so an
/// unsatisfiable answer is exact for a script whose Integers are all ranged
/// ([`assert_unsat`] checks that); a satisfiable answer is a witness for any.
const SEARCH_VALUES: std::ops::Range<i64> = 0..8;

/// Whether some assignment of the declared constants satisfies the script,
/// Integers ranging over [`SEARCH_VALUES`].
fn satisfiable(script: &str) -> bool {
    let mut names = BTreeMap::new();
    let mut kinds = Vec::new();
    let mut assertions = Vec::new();
    for command in parse(script) {
        let Sexp::List(items) = command else { continue };
        match items.as_slice() {
            [Sexp::Atom(head), Sexp::Atom(name), Sexp::Atom(sort)] if head == "declare-const" => {
                names.insert(name.clone(), kinds.len());
                kinds.push(sort == "Bool");
            }
            [Sexp::Atom(head), term] if head == "assert" => assertions.push(term.clone()),
            _ => {}
        }
    }
    // Check each assertion as soon as its last constant is assigned.
    let mut by_last: Vec<Vec<&Sexp>> = vec![Vec::new(); kinds.len() + 1];
    for assertion in &assertions {
        let mut found = Vec::new();
        constants(assertion, &names, &mut found);
        by_last[found.into_iter().max().map_or(0, |last| last + 1)].push(assertion);
    }
    fn search(
        at: usize,
        kinds: &[bool],
        names: &BTreeMap<String, usize>,
        by_last: &[Vec<&Sexp>],
        env: &mut Vec<Val>,
    ) -> bool {
        if !by_last[at]
            .iter()
            .all(|term| eval(term, names, env) == Val::Bool(true))
        {
            return false;
        }
        if at == kinds.len() {
            return true;
        }
        let domain: Vec<Val> = if kinds[at] {
            vec![Val::Bool(false), Val::Bool(true)]
        } else {
            SEARCH_VALUES.map(Val::Int).collect()
        };
        for value in domain {
            env.push(value);
            let found = search(at + 1, kinds, names, by_last, env);
            env.pop();
            if found {
                return true;
            }
        }
        false
    }
    search(0, &kinds, &names, &by_last, &mut Vec::new())
}

fn sat(world: &SmtQuery, clause: usize, kind: SmtQueryKind) -> bool {
    satisfiable(&world.query(clause, kind).expect("encodes"))
}

/// The script is unsatisfiable, and the search is exact for it: every
/// Integer constant it declares carries a range inside the searched values.
fn assert_unsat(script: &str) {
    let max = SEARCH_VALUES.end - 1;
    for line in script.lines() {
        if let Some(rest) = line.strip_prefix("(declare-const ") {
            if let Some(name) = rest.strip_suffix(" Int)") {
                let ranged = script.lines().any(|candidate| {
                    candidate == format!("(assert (and (<= 0 {name}) (<= {name} {max})))")
                        || (0..=max).any(|upper| {
                            candidate == format!("(assert (and (<= 0 {name}) (<= {name} {upper})))")
                        })
                });
                assert!(ranged, "`{name}` is searched over 0..{max} but not ranged");
            }
        }
    }
    assert!(!satisfiable(script));
}

/// Regression for SR-12356 FND-001: a state whose guard holds is no reason
/// to cut a path. `value <= 2` is violated at step 3 of the chain, so the
/// unrolling and the base case are satisfiable at depth 4 too, and the
/// stutter keeps the path alive. (The step case at depth 4 needs five pairwise
/// distinct states of a four-valued field and is unsatisfiable on its own.)
#[trace("TC-900")]
#[test]
fn a_violation_at_step_three_is_found_at_depth_four() {
    let world = counter(INFINITE, &["always holds(c.value <= 2)"]);
    for kind in [
        SmtQueryKind::Unrolling { depth: 3 },
        SmtQueryKind::Unrolling { depth: 4 },
        SmtQueryKind::InductionBase { depth: 4 },
        SmtQueryKind::InductionStep { depth: 3 },
    ] {
        assert!(sat(&world, 0, kind), "{kind:?}");
    }
    assert!(!sat(
        &counter(INFINITE, &["always holds(c.value <= 3)"]),
        0,
        SmtQueryKind::Unrolling { depth: 4 }
    ));
}

/// Regression for SR-12356 FND-002: a finite trace that ends before `depth`
/// reads every atom false past its end, so a violation found at depth 3 is
/// found at depth 5, and the horizon past the last state of the chain is a
/// violation of `always[0,4]`.
#[trace("TC-900")]
#[test]
fn a_finite_trace_may_end_before_the_depth() {
    let world = counter(
        BOUNDED,
        &[
            "always[0,5] holds(c.value <= 2)",
            "always[0,4] holds(c.value <= 3)",
        ],
    );
    assert!(sat(&world, 0, SmtQueryKind::Unrolling { depth: 3 }));
    assert!(sat(&world, 0, SmtQueryKind::Unrolling { depth: 5 }));
    assert!(sat(&world, 1, SmtQueryKind::Unrolling { depth: 4 }));
}

/// A bounded `always` whose atom holds at every position of a trace that is
/// as long as its horizon has no violation when the subject cannot end early:
/// an operation without a postcondition that is always enabled.
#[trace("TC-900")]
#[test]
fn a_finite_trace_cannot_end_where_an_operation_is_certainly_enabled() {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation("Counter", "poke", &["value"])],
    );
    let world = world(
        ("Counter", "c"),
        &document,
        "",
        BOUNDED,
        &["always[0,2] holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    assert!(!sat(&world, 0, SmtQueryKind::Unrolling { depth: 2 }));
}

fn slot(formulas: &[&str], held: Json) -> SmtQuery {
    let document = document(
        "Slot",
        vec![field("Slot", "held", &ident("Level"), "optional")],
        vec![
            operation("Slot", "drop", &["held"]),
            operation("Slot", "take", &["held"]),
        ],
    );
    world(
        ("Slot", "s"),
        &document,
        "post Dropped using v on M::Slot::drop { not present(self.held) }\n\
         pre Has using v on M::Slot::take { present(self.held) implies value(self.held) <= 3 }\n\
         post Took using v on M::Slot::take { present(self.held) and value(self.held) = 1 }\n",
        INFINITE,
        formulas,
        &[("s", json!({ "held": held }))],
    )
}

fn has(script: &str, line: &str) {
    assert!(
        script.lines().any(|candidate| candidate == line),
        "missing `{line}` in\n{script}"
    );
}

fn declared(script: &str) -> Vec<&str> {
    script
        .lines()
        .filter_map(|line| line.strip_prefix("(declare-const "))
        .collect()
}

/// FR-315-AC-1: the bounded `Counter` item declares the four copies in
/// order, each followed by its end flag, asserts the initial predicate, one
/// transition per step and the negated property; equal inputs give byte-equal
/// scripts. A finite trace may end, so each step also has the end disjuncts.
#[trace("TC-900", "FR-315-AC-1")]
#[test]
fn an_unrolling_declares_the_copies_and_asserts_the_negated_property() {
    let world = counter(BOUNDED, &["always[0,3] holds(c.value <= 3)"]);
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 3 })
        .expect("encodes");
    assert_eq!(
        declared(&script),
        [
            "s0.c.value Int)",
            "h0 Bool)",
            "s1.c.value Int)",
            "h1 Bool)",
            "s2.c.value Int)",
            "h2 Bool)",
            "s3.c.value Int)",
            "h3 Bool)"
        ]
    );
    assert!(script.starts_with("(set-logic QF_LIA)\n"));
    assert!(script.ends_with("(check-sat)\n"));
    has(&script, "(assert (= s0.c.value 0))");
    has(&script, "(assert (not h0))");
    has(
        &script,
        "(assert (and (= h1 (or h0 (not (and (< s0.c.value 3) (or (= (- 0 s0.c.value) 1) (= (- 1 s0.c.value) 1) (= (- 2 s0.c.value) 1) (= (- 3 s0.c.value) 1)))))) (or h1 (and (< s0.c.value 3) (= (- s1.c.value s0.c.value) 1)))))",
    );
    has(
        &script,
        "(assert (or h0 (not (<= s0.c.value 3)) h1 (not (<= s1.c.value 3)) h2 (not (<= s2.c.value 3)) h3 (not (<= s3.c.value 3))))",
    );
    let again = world
        .query(0, SmtQueryKind::Unrolling { depth: 3 })
        .expect("encodes");
    assert_eq!(script, again);
}

/// FR-315-AC-2: the step case asserts no initial predicate, the property at
/// position 0 and its violation at position 1; the base case asserts the
/// initial predicate on copy 0.
#[trace("TC-900", "FR-315-AC-2")]
#[test]
fn the_step_case_has_no_initial_state_and_the_base_case_has_one() {
    let world = counter(INFINITE, &["always holds(c.value <= 3)"]);
    let step = world
        .query(0, SmtQueryKind::InductionStep { depth: 1 })
        .expect("encodes");
    assert!(!step.contains("(= s0.c.value 0)"), "{step}");
    has(&step, "(assert (not (not (<= s0.c.value 3))))");
    has(&step, "(assert (not (<= s1.c.value 3)))");
    let base = world
        .query(0, SmtQueryKind::InductionBase { depth: 1 })
        .expect("encodes");
    has(&base, "(assert (= s0.c.value 0))");
    // Under infinite-trace the terminal stutter is one more disjunct.
    has(
        &base,
        "(assert (or (and (< s0.c.value 3) (= (- s1.c.value s0.c.value) 1)) (= s1.c.value s0.c.value)))",
    );
}

/// FR-315-AC-3: a field whose sort has no SMT form refuses, naming the
/// object and the field, and writes no script.
#[trace("TC-900", "FR-315-AC-3")]
#[test]
fn a_field_with_no_smt_sort_is_refused_by_name() {
    let document = document(
        "Counter",
        vec![
            field("Counter", "value", &ident("Level"), "required"),
            field(
                "Counter",
                "label",
                "ix://filament/native/String",
                "required",
            ),
        ],
        vec![operation("Counter", "inc", &["value"])],
    );
    let world = world(
        ("Counter", "c"),
        &document,
        COUNTER_CONTRACT,
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[(
            "c",
            json!({"value": {"integer": "0"}, "label": {"kind": "string", "text": "a"}}),
        )],
    );
    assert_eq!(
        world.query(0, SmtQueryKind::Unrolling { depth: 1 }),
        Err(SmtEncodingRefusal::Refused(Refusal::FieldSort {
            object: "c".to_owned(),
            field: "label".to_owned(),
            sort: "a String",
        }))
    );
}

/// FR-056-AC-61 (encoder half): a `Float64` model field has no `QF_LIA` sort,
/// so a direct encoder call refuses `field-sort` naming the object and the
/// field and writes no script; it never stands in a `Real` or `Int` constant.
#[trace("TC-3006", "FR-056-AC-61")]
#[test]
fn a_float_field_is_refused_field_sort_by_name() {
    let document = document(
        "Counter",
        vec![
            field("Counter", "value", &ident("Level"), "required"),
            field(
                "Counter",
                "reading",
                "ix://filament/native/Float64",
                "required",
            ),
        ],
        vec![operation("Counter", "inc", &["value"])],
    );
    let world = world(
        ("Counter", "c"),
        &document,
        COUNTER_CONTRACT,
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[(
            "c",
            json!({
                "value": {"integer": "0"},
                "reading": {"kind": "float64", "bits": "0000000000000000"},
            }),
        )],
    );
    assert!(matches!(
        world.query(0, SmtQueryKind::Unrolling { depth: 1 }),
        Err(SmtEncodingRefusal::Refused(Refusal::FieldSort { object, field, .. }))
            if object == "c" && field == "reading"
    ));
}

/// FR-315-AC-4 (the declarations and the presence reading): an optional field
/// is a value constant and a `Bool` presence constant, the frame and the
/// initial predicate read presence, and every term is linear. S3 refuses a
/// `value` read it cannot prove present (`Unproved(Presence)`), so the
/// spec's `always holds(value(s.held) <= 3)` does not check; the guarded
/// claim stands in for it.
#[trace("TC-900")]
#[test]
fn an_optional_field_is_a_value_and_a_presence_constant() {
    let world = slot(
        &["always holds(present(s.held) implies value(s.held) <= 3)"],
        json!({"present": {"integer": "0"}}),
    );
    let script = world
        .query_with(&["s"], 0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("encodes");
    assert_eq!(
        declared(&script),
        [
            "s0.s.held Int)",
            "s0.s.held.present Bool)",
            "s1.s.held Int)",
            "s1.s.held.present Bool)",
            "s2.s.held Int)",
            "s2.s.held.present Bool)"
        ]
    );
    has(&script, "(assert (and s0.s.held.present (= s0.s.held 0)))");
    has(&script, "(assert (and (<= 0 s1.s.held) (<= s1.s.held 3)))");
    assert!(!script.contains("(* "), "{script}");
}

/// FR-315-AC-5: the step case asserts the copies pairwise distinct; a TP-3
/// item declares a monitor state per position and asserts its steps, the
/// property at a position being the monitor not rejecting there.
#[trace("TC-900", "FR-315-AC-5")]
#[test]
fn the_step_case_asserts_distinct_copies_and_the_monitor_steps() {
    let world = counter(
        INFINITE,
        &[
            "always holds(c.value <= 3)",
            "always[0,1] holds(c.value <= 3)",
        ],
    );
    let plain = world
        .query(0, SmtQueryKind::InductionStep { depth: 2 })
        .expect("encodes");
    for assertion in [
        "(assert (not (= s1.c.value s0.c.value)))",
        "(assert (not (= s2.c.value s0.c.value)))",
        "(assert (not (= s2.c.value s1.c.value)))",
    ] {
        has(&plain, assertion);
    }
    let monitored = world
        .query(1, SmtQueryKind::InductionStep { depth: 2 })
        .expect("encodes");
    assert_eq!(
        declared(&monitored)
            .into_iter()
            .filter(|line| line.starts_with('m'))
            .collect::<Vec<_>>(),
        ["m0 Int)", "m1 Int)", "m2 Int)"]
    );
    assert!(monitored.contains("(=> (and (= m0 "), "{monitored}");
    has(
        &monitored,
        "(assert (not (and (= s1.c.value s0.c.value) (= m1 m0))))",
    );
    // The property at a position is the monitor not rejecting there.
    has(&monitored, "(assert (not (= m0 1)))");
    has(&monitored, "(assert (= m2 1))");
}

/// A TP-3 base case steps the initial monitor state over the letter at
/// position 0.
#[trace("TC-900", "FR-315-AC-5")]
#[test]
fn the_base_case_steps_the_initial_monitor_over_position_zero() {
    let world = counter(INFINITE, &["always[0,1] holds(c.value <= 3)"]);
    let base = world
        .query(0, SmtQueryKind::InductionBase { depth: 1 })
        .expect("encodes");
    has(&base, "(assert (=> (not (<= s0.c.value 3)) (= m0 1)))");
    has(&base, "(assert (=> (<= s0.c.value 3) (= m0 2)))");
}

/// An expression outside `QF_LIA` refuses, naming the construct and the
/// clause it is in.
#[trace("TC-900")]
#[test]
fn a_nonlinear_atom_is_refused_with_its_locus() {
    let world = counter(INFINITE, &["always holds(c.value * c.value <= 3)"]);
    match world.query(0, SmtQueryKind::Unrolling { depth: 1 }) {
        Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment { form, locus })) => {
            assert_eq!(form, "nonlinear multiplication");
            assert_eq!(locus.clause, "C0");
        }
        other => panic!("expected a refusal, got {other:?}"),
    }
}

#[trace("FR-315-AC-68")]
#[test]
fn exact_model_refuses_nonlinear_int_and_checked_partial_calls() {
    use fsl_eval::smt::encode_exact_model_candidate;
    use fsl_semantics::check::{CheckCause, Obligation};

    let mut world = counter(BOUNDED, &["always[0,1] holds(c.value * c.value <= 3)"]);
    let nonlinear = encode_exact_model_candidate(
        &world.subject(&["c"]),
        &world.clauses[0],
        1,
        &SmtEncodingLimits::default(),
        &mut crate::ctx(),
    );
    assert!(matches!(
        nonlinear,
        Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment {
            form: "nonlinear multiplication", locus,
        })) if locus.clause == "C0"
    ));

    let header = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{BOUNDED}\";\n\
         model M = \"{PACKAGE}\";\n{COUNTER_CONTRACT}",
    );
    let source = UnitSource {
        authority: "agent-ix",
        identity: "partial-model",
        path: "partial-model.native",
    };
    let direct = header.clone()
        + "temporal DirectPartial using t over (c: M::Counter) clock \"model-steps\" on origin {\n\
           always[0,1] holds(let q: Rational[-4,4;1,4] = 1 / c.value in q = rational(1,1))\n\
           }";
    let refusals = World::check_unit(&direct, &source, &world.packages, CheckMode::Linked, false)
        .err()
        .expect("direct partiality is refused at S3");
    assert!(
        refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            CheckCause::Unproved(Obligation::Nonzero)
        )),
        "the direct divisor's nonzero obligation remains unproved: {refusals:?}"
    );

    let indirect = header
        + "function q using v(x: Integer): Integer pure { 3 mod x }\n\
           temporal UsesHelper using t over (c: M::Counter) clock \"model-steps\" on origin {\n\
           always[0,1] holds(q(c.value) >= 0)\n\
           }";
    let graph = World::check_unit(
        &indirect,
        &source,
        &world.packages,
        CheckMode::Kernel,
        false,
    )
    .expect("S3 admits a call to a Kernel-checked helper");
    world.world.package = fsl_package::CheckedPackage::link(graph);
    let clause = world.package.checked().temporal_clauses()[0].clause();
    let result = encode_exact_model_candidate(
        &world.subject(&["c"]),
        clause,
        1,
        &SmtEncodingLimits::default(),
        &mut crate::ctx(),
    );
    assert!(matches!(
        result,
        Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment { form: "call", locus }))
            if locus.clause == "UsesHelper"
    ));
}

/// The IEEE relations and the float orderings built from them are outside
/// `QF_LIA`: the query refuses, naming the construct, and writes no script.
#[trace("TC-900", "FR-397-AC-12")]
#[test]
fn ieee_relations_and_float_orderings_are_refused_as_out_of_fragment() {
    let one = "float64(bits: 0x3ff0000000000000)";
    let two = "float64(bits: 0x4000000000000000)";
    for (formula, expected) in [
        (
            format!("always holds(filament::value::ieee::totalOrder({one}, {two}))"),
            "IEEE total order and bit identity are not in the scalar SMT subset",
        ),
        (
            format!("always holds(filament::value::ieee::bitIdentical({one}, {two}))"),
            "IEEE total order and bit identity are not in the scalar SMT subset",
        ),
        (
            format!("always holds({one} < {two})"),
            "IEEE numeric equality is not in the scalar SMT subset",
        ),
    ] {
        let world = counter_with(
            &format!(
                "{COUNTER_CONTRACT}function Fl using v(f: Float64[nearest-even]): Boolean pure {{ true }}\n"
            ),
            INFINITE,
            &[formula.as_str()],
        );
        match world.query(0, SmtQueryKind::Unrolling { depth: 1 }) {
            Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment { form, locus })) => {
                assert_eq!(form, expected, "{formula}");
                assert_eq!(locus.clause, "C0");
            }
            other => panic!("{formula}: expected a refusal, got {other:?}"),
        }
    }
}

/// Items and kinds the proof queries do not cover refuse without a script.
#[trace("TC-900")]
#[test]
fn items_without_a_proof_query_are_refused() {
    let world = counter(
        BOUNDED,
        &[
            "always[0,3] holds(c.value <= 3)",
            "eventually[0,3] holds(c.value = 3)",
        ],
    );
    assert!(matches!(
        world.query(0, SmtQueryKind::InductionStep { depth: 1 }),
        Err(SmtEncodingRefusal::Refused(Refusal::QueryKind {
            kind: "induction-step",
            ..
        }))
    ));
    let live = counter(INFINITE, &["eventually holds(c.value = 3)"]);
    assert!(matches!(
        live.query(0, SmtQueryKind::Unrolling { depth: 1 }),
        Err(SmtEncodingRefusal::Refused(Refusal::ItemForm { .. }))
    ));
}

/// A bounded `eventually` is violated where its atom is false at every
/// position of the horizon.
#[trace("TC-900")]
#[test]
fn a_bounded_eventually_is_violated_where_every_position_is_false() {
    let world = counter(BOUNDED, &["eventually[0,2] holds(c.value = 3)"]);
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("encodes");
    has(
        &script,
        "(assert (and (or h0 (not (= s0.c.value 3))) (or h1 (not (= s1.c.value 3))) (or h2 (not (= s2.c.value 3)))))",
    );
}

/// Queries too large to write refuse with the measure, value and limit.
#[trace("TC-900")]
#[test]
fn a_query_too_large_to_write_is_refused_with_its_measure() {
    let deep = counter(INFINITE, &["always holds(c.value <= 3)"]);
    match deep.query(0, SmtQueryKind::Unrolling { depth: u64::MAX }) {
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure: Measure::Constants,
            ..
        })) => {}
        other => panic!("expected too-large, got {other:?}"),
    }
}

/// DL-7: the deadlock-freedom item is violated at a terminal state no
/// declaration intends, and holds where the terminal state is intended.
#[trace("TC-900")]
#[test]
fn a_deadlock_is_a_terminal_state_no_declaration_intends() {
    let undeclared = counter_with(COUNTER_CONTRACT, INFINITE, &[]);
    let sat_at = |world: &SmtQuery, depth| {
        satisfiable(
            &world
                .deadlock(SmtQueryKind::Unrolling { depth })
                .expect("encodes"),
        )
    };
    // The chain reaches value 3, where `inc` is disabled, at position 3.
    assert!(!sat_at(&undeclared, 2));
    assert!(sat_at(&undeclared, 3));
    let any = counter_with(
        &format!("{COUNTER_CONTRACT}terminal Halt using v on M any;\n"),
        INFINITE,
        &[],
    );
    assert!(!sat_at(&any, 4));
    let at_three = counter_with(
        &format!("{COUNTER_CONTRACT}terminal Done using v on M when {{ self.value = 3 }};\n"),
        INFINITE,
        &[],
    );
    assert!(!sat_at(&at_three, 4));
    let at_two = counter_with(
        &format!("{COUNTER_CONTRACT}terminal Done using v on M when {{ self.value = 2 }};\n"),
        INFINITE,
        &[],
    );
    assert!(sat_at(&at_two, 4));
}

/// FR-315-AC-70: enumerated enabledness keeps its canonical `not (or ...)`
/// grouping when two operation predicates vary over the state.
#[trace("TC-900", "FR-315-AC-70")]
#[test]
fn finite_terminal_enabledness_keeps_one_negated_disjunction() {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![
            operation("Counter", "left", &[]),
            operation("Counter", "right", &[]),
        ],
    );
    let world = world(
        ("Counter", "c"),
        &document,
        "pre Left using v on M::Counter::left { self.value < 2 }\n\
         pre Right using v on M::Counter::right { self.value > 1 }\n",
        INFINITE,
        &[],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = world
        .deadlock(SmtQueryKind::Unrolling { depth: 0 })
        .expect("finite operation domains encode");
    let expected = "(not (or (< s0.c.value 2) (> s0.c.value 1)))";
    assert!(script.contains(expected), "expected {expected}: {script}");
}

/// FR-315-AC-69: a finite object-reference parameter remains an enumerated
/// application dimension with literal object bindings.
#[trace("TC-900", "FR-315-AC-69")]
#[test]
fn finite_reference_operation_parameters_remain_supported() {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation_with(
            "Counter",
            "visit",
            &[("target", ident("Counter"))],
            None,
            &[],
            false,
        )],
    );
    let world = world(
        ("Counter", "c"),
        &document,
        "pre Visit using v on M::Counter::visit { self.value = target.value }\n",
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 1 })
        .expect("finite reference parameters use their enumerated object values");
    assert!(script.contains("(= s0.c.value s0.c.value)"), "{script}");
}

/// FR-315-AC-70: a partial postcondition at the final state is witnessed by
/// its own bounded symbolic tuple, not an undeclared transition parameter.
#[trace("TC-900", "FR-315-AC-70")]
#[test]
fn final_partiality_uses_a_range_guarded_failure_tuple() {
    let identity = ident("Wide");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    let wide = wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer", "constraints": [
            constraint("min", "0"), constraint("max", "70000")
        ]}),
    );
    let mut package: Json = serde_json::from_slice(&document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation_with(
            "Counter",
            "widen",
            &[("n", identity.clone())],
            None,
            &["value"],
            false,
        )],
    ))
    .expect("document JSON");
    package["types"].as_array_mut().expect("types").push(wide);
    let world = world(
        ("Counter", "c"),
        &package.to_string().into_bytes(),
        "pre Widen using v on M::Counter::widen { n <= 3 - self.value }\n\
         post Widen using v on M::Counter::widen { self.value = pre(self.value) + n }\n",
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 1 })
        .expect("the translated partial postcondition encodes");
    assert!(script.contains("(exists ((f1.a0.o0.p0 Int))"), "{script}");
    assert!(script.contains("(<= 0 f1.a0.o0.p0)"), "{script}");
    assert!(script.contains("(<= f1.a0.o0.p0 70000)"), "{script}");
    assert!(
        !script.contains("(declare-const s1.a0.o0.p0 Int)"),
        "{script}"
    );
    let failure = script
        .lines()
        .filter(|line| line.starts_with("(assert "))
        .find(|line| line.contains("(exists ((f1.a0.o0.p0 Int))"))
        .expect("the final partiality failure assertion binds its witness");
    assert!(failure.contains("f1.a0.o0.p0"), "{failure}");
}

/// FR-315-AC-70: the production terminal encoder substitutes all eleven
/// bound names at once, keeping p1 and p10 separate.
#[trace("TC-900", "FR-315-AC-70")]
#[test]
fn terminal_encoding_binds_p1_and_p10_without_prefix_capture() {
    let identity = ident("Wide");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    let wide = wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer", "constraints": [
            constraint("min", "0"), constraint("max", "70000")
        ]}),
    );
    let params: Vec<(String, String)> = (0..11)
        .map(|index| (format!("p{index}"), identity.clone()))
        .collect();
    let params: Vec<(&str, String)> = params
        .iter()
        .map(|(name, value_type)| (name.as_str(), value_type.clone()))
        .collect();
    let mut package: Json = serde_json::from_slice(&document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation_with("Counter", "many", &params, None, &[], false)],
    ))
    .expect("document JSON");
    package["types"].as_array_mut().expect("types").push(wide);
    let world = world(
        ("Counter", "c"),
        &package.to_string().into_bytes(),
        "pre Many using v on M::Counter::many { p1 = p10 }\n",
        INFINITE,
        &[],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = world
        .deadlock(SmtQueryKind::Unrolling { depth: 0 })
        .expect("eleven symbolic parameter dimensions are supported");
    let terminal = script
        .lines()
        .find(|line| line.contains("(forall ((u0.0.0.0 Int)"))
        .expect("the operation has a terminal universal tuple");
    let body = terminal
        .split_once("(=> ")
        .map(|(_, body)| body)
        .expect("the terminal tuple has a type guard");
    assert!(
        body.contains("(not (= u0.0.0.1 u0.0.0.10))"),
        "the production terminal body maps each index to its own binder: {terminal}"
    );
    assert_eq!(body.matches("u0.0.0.1 ").count(), 1, "{terminal}");
    assert_eq!(body.matches("u0.0.0.10)").count(), 1, "{terminal}");
}

#[trace("TC-519", "FR-124-AC-8", "TC-1076", "FR-391-AC-9")]
#[test]
fn terminal_when_smt_reads_constants_once_and_refuses_population_outside_its_fragment() {
    for (predicate, deadlocked) in [("true", false), ("false", true)] {
        let world = counter_with(
            &format!("{COUNTER_CONTRACT}terminal Done using v on M when {{ {predicate} }};\n"),
            INFINITE,
            &[],
        );
        let script = world
            .deadlock(SmtQueryKind::Unrolling { depth: 3 })
            .expect("self-free terminal encodes");
        assert_eq!(satisfiable(&script), deadlocked, "{predicate}");
    }
    let world = counter_with(
        &format!(
            "{COUNTER_CONTRACT}terminal Done using v on M when {{ exists(c in M::objects : c.value = 3) }};\n"
        ),
        INFINITE,
        &[],
    );
    assert!(
        matches!(
            world.deadlock(SmtQueryKind::Unrolling { depth: 0 }),
            Err(SmtEncodingRefusal::Refused(Refusal::OutOfFragment { .. }))
        ),
        "population expressions must get a typed fragment refusal"
    );
}

// ---------------------------------------------------------------------------
// The `Tally` subject of FR-315-AC-4 and the scripts read as text.
// ---------------------------------------------------------------------------

const TALLY_CONTRACT: &str =
    "pre G using v on M::Tally::bump { self.tally < 3 and self.next = self.tally + 1 }\n\
     post B using v on M::Tally::bump { self.tally - pre(self.tally) = 1 }\n\
     post C using v on M::Tally::bump { self.tally < 3 and self.next = self.tally + 1 }\n";

fn tally(contracts: &str, profile: &str, formulas: &[&str]) -> SmtQuery {
    let document = document(
        "Tally",
        vec![
            field("Tally", "tally", &ident("Level"), "required"),
            field("Tally", "next", &ident("Level"), "required"),
        ],
        vec![operation("Tally", "bump", &["tally", "next"])],
    );
    world(
        ("Tally", "t"),
        &document,
        &format!("{TALLY_CONTRACT}{contracts}"),
        profile,
        formulas,
        &[(
            "t",
            json!({"tally": {"integer": "0"}, "next": {"integer": "1"}}),
        )],
    )
}

fn show(term: &Sexp) -> String {
    match term {
        Sexp::Atom(atom) => atom.clone(),
        Sexp::List(items) => format!("({})", items.iter().map(show).collect::<Vec<_>>().join(" ")),
    }
}

/// The assertion lines of a script, in order, as terms.
fn assertions(script: &str) -> Vec<Sexp> {
    script
        .lines()
        .filter(|line| line.starts_with("(assert "))
        .map(|line| match parse(line).remove(0) {
            Sexp::List(mut items) => items.remove(1),
            atom => atom,
        })
        .collect()
}

/// The operands of `term` when it is an application of `head`, else the term.
fn operands(term: &Sexp, head: &str) -> Vec<String> {
    match term {
        Sexp::List(items) if matches!(items.first(), Some(Sexp::Atom(h)) if h == head) => {
            items[1..].iter().map(show).collect()
        }
        other => vec![show(other)],
    }
}

fn implication_target(term: &Sexp) -> Option<String> {
    match term {
        Sexp::List(items) if matches!(items.first(), Some(Sexp::Atom(head)) if head == "=>") => {
            items.get(2).map(show)
        }
        _ => None,
    }
}

/// FR-315-AC-15: the infinite-trace step is `bump`'s disjunct and then the
/// proof-query stutter, which holds the field equalities and nothing else.
#[trace("TC-900", "FR-315-AC-15")]
#[test]
fn the_proof_query_stutter_holds_only_field_equalities() {
    let world = tally("", INFINITE, &["always holds(t.tally < 2)"]);
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 3 })
        .expect("encodes");
    let steps: Vec<Vec<String>> = assertions(&script)
        .iter()
        .filter(|term| {
            show(term).contains("s1.t.next s0.t.next")
                || show(term).contains("s2.t.next s1.t.next")
                || show(term).contains("s3.t.next s2.t.next")
        })
        .map(|term| operands(term, "or"))
        .collect();
    assert_eq!(steps.len(), 3);
    for (index, disjuncts) in steps.iter().enumerate() {
        assert_eq!(disjuncts.len(), 2, "{disjuncts:?}");
        let (to, from) = (index + 1, index);
        assert_eq!(
            disjuncts[1],
            format!("(and (= s{to}.t.next s{from}.t.next) (= s{to}.t.tally s{from}.t.tally))")
        );
    }
}

/// FR-315-AC-16, read by a search over the script: the stutter carries a
/// path to a violation where `bump` is disabled, and the induction queries of
/// a true invariant close; `Tally`'s deadlock-freedom item.
#[trace("TC-900", "FR-315-AC-16")]
#[test]
fn the_tally_queries_are_satisfiable_where_the_stutter_reaches_a_violation() {
    let world = tally(
        "",
        INFINITE,
        &["always holds(t.tally < 2)", "always holds(t.tally < 3)"],
    );
    assert!(sat(&world, 0, SmtQueryKind::Unrolling { depth: 3 }));
    assert!(sat(&world, 0, SmtQueryKind::InductionBase { depth: 3 }));
    for kind in [
        SmtQueryKind::InductionBase { depth: 1 },
        SmtQueryKind::InductionStep { depth: 1 },
    ] {
        assert_unsat(&world.query(1, kind).expect("encodes"));
    }
    let undeclared = |depth| {
        world
            .deadlock(SmtQueryKind::InductionBase { depth })
            .expect("encodes")
    };
    assert!(satisfiable(&undeclared(2)));
    assert_unsat(&undeclared(1));
    let intended = tally(
        "terminal Done using v on M when { self.tally = 2 };\n",
        INFINITE,
        &[],
    );
    assert_unsat(
        &intended
            .deadlock(SmtQueryKind::InductionBase { depth: 3 })
            .expect("encodes"),
    );
}

/// FR-315-AC-4: the range coercion of `t.tally + 1` carries its definedness
/// condition under the `and`'s short-circuit, and `G`'s and `C`'s coercions
/// are `bump`'s precondition and postcondition failures at every position.
#[trace("TC-900", "FR-315-AC-4")]
#[test]
fn a_partial_construct_contributes_its_definedness_failure_at_every_position() {
    let world = tally(
        "",
        INFINITE,
        &["always holds(t.tally < 3 and t.next = t.tally + 1)"],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("encodes");
    let negated = operands(assertions(&script).last().expect("negated property"), "or");
    for position in 0..=2 {
        let range =
            format!("(and (<= 0 (+ s{position}.t.tally 1)) (<= (+ s{position}.t.tally 1) 3))");
        // The atom's failure, equal to `G`'s precondition failure and printed
        // once: the guard holds and the sum lies outside the range.
        let outside = format!("(not (=> (< s{position}.t.tally 3) {range}))");
        assert!(
            negated.contains(&outside),
            "position {position}: {negated:?}"
        );
        // `C`'s postcondition failure over the 16 candidates of (tally, next).
        let post = negated
            .iter()
            .filter(|disjunct| disjunct.contains(&format!("(= (- 0 s{position}.t.tally) 1)")))
            .collect::<Vec<_>>();
        assert_eq!(post.len(), 1, "position {position}");
        assert_eq!(post[0].matches("(= (- ").count(), 16, "{}", post[0]);
    }
    // `B` holds no partial construct, and every term is linear.
    assert!(!script.contains("(* "));
}

/// FR-315-AC-19: at position 1 of the step case the negated property holds
/// `bump`'s precondition and postcondition failures over copy 1, and the
/// position-0 assertion negates the same failures over copy 0.
#[trace("TC-900", "FR-315-AC-19")]
#[test]
fn the_step_case_negates_the_failures_at_the_positions_before_the_last() {
    let world = tally("", INFINITE, &["always holds(t.tally < 3)"]);
    let script = world
        .query(0, SmtQueryKind::InductionStep { depth: 1 })
        .expect("encodes");
    let all = assertions(&script);
    let negated = operands(&all[all.len() - 1], "or");
    let before = operands(&all[all.len() - 2], "and");
    assert_eq!(negated.len(), 3, "{negated:?}");
    for disjunct in &negated {
        let at_zero = format!("(not {})", disjunct.replace("s1.", "s0."));
        assert!(before.contains(&at_zero), "{at_zero} in {before:?}");
    }
    for failure in &negated[1..] {
        assert!(
            failure.contains("s1.t") && !failure.contains("s0."),
            "{failure}"
        );
    }
}

/// FR-315-AC-20: the deadlock-freedom item declares no `m<i>` or `h<i>`,
/// keeps the stutter, and reads a violation as a terminal copy; with
/// `terminal when P` the violation conjoins the negation of `P`.
#[trace("TC-900", "FR-315-AC-20")]
#[test]
fn deadlock_freedom_reads_terminal_by_the_candidate_expansion() {
    let plain = tally("", INFINITE, &[]);
    let script = plain
        .deadlock(SmtQueryKind::InductionBase { depth: 2 })
        .expect("encodes");
    assert!(!script.contains(" m0 ") && !script.contains("(declare-const h"));
    assert!(script.contains("(= s1.t.next s0.t.next)"));
    let negated = operands(assertions(&script).last().expect("negated"), "or");
    // 16 candidates of (tally, next), `B` read with each tally literal.
    assert!(
        negated[0].matches("(= (- 0 s0.t.tally) 1)").count() == 4,
        "{}",
        negated[0]
    );
    let declared = tally(
        "terminal Done using v on M when { self.tally = 2 };\n",
        INFINITE,
        &[],
    );
    let script = declared
        .deadlock(SmtQueryKind::InductionBase { depth: 2 })
        .expect("encodes");
    let negated = operands(assertions(&script).last().expect("negated"), "or");
    assert!(
        negated[0].ends_with("(not (= s0.t.tally 2)))"),
        "{}",
        negated[0]
    );
}

/// FR-315-AC-17: under false-extension the step is `(and (= h<i+1> (or h<i>
/// T)) (or h<i+1> D))` with no stutter, the violation includes `h<p>`, and
/// the queries that are no V-2 query refuse `query-kind`.
#[trace("TC-900", "FR-315-AC-17")]
#[test]
fn the_false_extension_step_is_exactly_the_end_flag_equation() {
    let world = counter(
        BOUNDED,
        &[
            "always[0,5] holds(c.value <= 3)",
            "always[0,3] holds(c.value <= 3)",
            "eventually[0,3] holds(c.value = 3)",
        ],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 5 })
        .expect("encodes");
    has(&script, "(assert (not h0))");
    let enabled = "(and (< s0.c.value 3) (or (= (- 0 s0.c.value) 1) (= (- 1 s0.c.value) 1) (= (- 2 s0.c.value) 1) (= (- 3 s0.c.value) 1)))";
    has(
        &script,
        &format!(
            "(assert (and (= h1 (or h0 (not {enabled}))) (or h1 (and (< s0.c.value 3) (= (- s1.c.value s0.c.value) 1)))))"
        ),
    );
    let negated = operands(assertions(&script).last().expect("negated"), "or");
    for position in 0..=5 {
        assert!(negated.contains(&format!("h{position}")), "{negated:?}");
    }
    assert!(matches!(
        world.query(1, SmtQueryKind::InductionBase { depth: 3 }),
        Err(SmtEncodingRefusal::Refused(Refusal::QueryKind { .. }))
    ));
    assert!(matches!(
        world.query(2, SmtQueryKind::Unrolling { depth: 2 }),
        Err(SmtEncodingRefusal::Refused(Refusal::QueryKind { .. }))
    ));
}

/// FR-315-AC-18, read by a search over the script.
#[trace("TC-900", "FR-315-AC-18")]
#[test]
fn the_bounded_queries_are_decided_as_the_finite_behaviours_decide_them() {
    let world = counter(
        BOUNDED,
        &[
            "always[0,3] holds(c.value <= 3)",
            "always[0,5] holds(c.value <= 3)",
            "always[0,5] holds(c.value <= 2)",
            "eventually[0,3] holds(c.value = 3)",
            "eventually[0,2] holds(c.value = 3)",
        ],
    );
    assert_unsat(
        &world
            .query(0, SmtQueryKind::Unrolling { depth: 3 })
            .expect("encodes"),
    );
    assert!(sat(&world, 1, SmtQueryKind::Unrolling { depth: 5 }));
    assert!(sat(&world, 2, SmtQueryKind::Unrolling { depth: 5 }));
    assert_unsat(
        &world
            .query(3, SmtQueryKind::Unrolling { depth: 3 })
            .expect("encodes"),
    );
    assert!(sat(&world, 4, SmtQueryKind::Unrolling { depth: 2 }));
}

/// FND-011: a field the frame grants but that has no finite domain is
/// written, not frozen. `inc` raises `id` by one, so `id <= 0` is violated
/// after one step; the frame leaves `id` free.
#[trace("TC-900")]
#[test]
fn a_granted_field_without_a_finite_domain_is_not_frozen() {
    let integer = "ix://filament/native/Integer".to_owned();
    let package = document(
        "Counter",
        vec![
            field("Counter", "id", &integer, "required"),
            field("Counter", "value", &ident("Level"), "required"),
        ],
        vec![operation("Counter", "inc", &["id", "value"])],
    );
    let granted = world(
        ("Counter", "c"),
        &package,
        "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
         post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n\
         post Id using v on M::Counter::inc { self.id - pre(self.id) = 1 }\n",
        INFINITE,
        &["always holds(c.id <= 0)"],
        &[(
            "c",
            json!({"id": {"integer": "0"}, "value": {"integer": "0"}}),
        )],
    );
    for kind in [
        SmtQueryKind::Unrolling { depth: 1 },
        SmtQueryKind::Unrolling { depth: 2 },
        SmtQueryKind::InductionBase { depth: 1 },
        SmtQueryKind::InductionBase { depth: 2 },
    ] {
        assert!(sat(&granted, 0, kind), "{kind:?}");
    }
    // The false-extension query expands `inc`'s candidates and refuses
    // `field-domain` at `c.id` (FR-315-AC-24).
    let bounded = {
        let package = document(
            "Counter",
            vec![
                field("Counter", "id", &integer, "required"),
                field("Counter", "value", &ident("Level"), "required"),
            ],
            vec![operation("Counter", "inc", &["id", "value"])],
        );
        world(
            ("Counter", "c"),
            &package,
            "post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n",
            BOUNDED,
            &["always[0,2] holds(c.value <= 3)"],
            &[(
                "c",
                json!({"id": {"integer": "0"}, "value": {"integer": "0"}}),
            )],
        )
    };
    match bounded.query(0, SmtQueryKind::Unrolling { depth: 2 }) {
        Err(SmtEncodingRefusal::Refused(Refusal::FieldDomain { object, field })) => {
            assert_eq!((object.as_str(), field.as_str()), ("c", "id"));
        }
        other => panic!("expected field-domain, got {other:?}"),
    }
}

/// FR-315-AC-24: a result is a literal in each postcondition read, and the
/// script declares no constant for it.
#[trace("TC-900", "FR-315-AC-24")]
#[test]
fn an_operation_result_is_read_as_each_of_its_values() {
    let boolean = "ix://filament/native/Boolean".to_owned();
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![
            operation("Counter", "inc", &["value"]),
            operation_with("Counter", "isZero", &[], Some(boolean), &[], false),
        ],
    );
    let world = world(
        ("Counter", "c"),
        &document,
        "pre CanInc using v on M::Counter::inc { self.value < 3 }\n\
         post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n\
         post Z using v on M::Counter::isZero { result = (self.value = 0) }\n",
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 1 })
        .expect("encodes");
    assert_eq!(declared(&script), ["s0.c.value Int)", "s1.c.value Int)"]);
    let step = &assertions(&script)
        .iter()
        .find(|term| show(term).contains("false"))
        .map(|term| operands(term, "or"))
        .expect("a step");
    assert!(
        step.contains(
            &"(and (or (= false (= s1.c.value 0)) (= true (= s1.c.value 0))) (= s1.c.value s0.c.value))"
                .to_owned()
        ),
        "{step:?}"
    );
}

/// FR-315-AC-25: an optional field's equality is presence-equal and, where
/// present, value-equal; the stutter and the distinctness assertion print it.
#[trace("TC-900", "FR-315-AC-25")]
#[test]
fn optional_field_equality_ignores_the_value_of_an_absent_field() {
    let world = slot(
        &["always holds(present(s.held) or not present(s.held))"],
        json!({"absent": {}}),
    );
    let script = world
        .query(0, SmtQueryKind::InductionStep { depth: 1 })
        .expect("encodes");
    let equality = "(and (= s1.s.held.present s0.s.held.present) (or (not s1.s.held.present) (= s1.s.held s0.s.held)))";
    assert!(script.contains(equality), "{script}");
    has(&script, &format!("(assert (not {equality}))"));
}

/// FR-315-AC-22: declaration, assertion and disjunct order over two objects.
#[trace("TC-900", "FR-315-AC-22")]
#[test]
fn the_canonical_order_covers_two_objects_and_parameters() {
    let document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![
            operation("Counter", "inc", &["value"]),
            operation_with(
                "Counter",
                "setTo",
                &[("n", ident("Level"))],
                None,
                &["value"],
                false,
            ),
        ],
    );
    let world = world(
        ("Counter", "x"),
        &document,
        "post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n\
         post Assign using v on M::Counter::setTo { self.value = n }\n",
        INFINITE,
        &["always holds(x.value <= 2)"],
        &[
            ("d", json!({"value": {"integer": "0"}})),
            ("c", json!({"value": {"integer": "0"}})),
        ],
    );
    let script = world
        .query_with(&["d", "c"], 0, SmtQueryKind::InductionStep { depth: 2 })
        .expect("encodes");
    assert_eq!(
        declared(&script),
        [
            "s0.c.value Int)",
            "s0.d.value Int)",
            "s1.c.value Int)",
            "s1.d.value Int)",
            "s2.c.value Int)",
            "s2.d.value Int)"
        ]
    );
    let all = assertions(&script);
    // Six ranges, two steps, three distinctness, two positions, the negation.
    assert_eq!(all.len(), 6 + 2 + 3 + 2 + 1, "{script}");
    let step = operands(&all[6], "or");
    // c.inc, c.setTo(0..3), d.inc, d.setTo(0..3), the stutter.
    assert_eq!(step.len(), 1 + 4 + 1 + 4 + 1);
    let negated = operands(&all[all.len() - 1], "or");
    assert_eq!(negated[0], "(not (<= s2.d.value 2))");
    assert_eq!(negated[1], "(not (<= s2.c.value 2))");
    assert!(show(&all[8]).starts_with("(not (and "));
}

/// FR-315-AC-23: the monitor's range, its implications and its start.
#[trace("TC-900", "FR-315-AC-23")]
#[test]
fn the_monitor_implications_follow_the_step_assertions() {
    let world = counter(
        INFINITE,
        &["always (holds(c.value = 3) implies always holds(c.value = 3))"],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 2 })
        .expect("encodes");
    let all = assertions(&script);
    let implications: Vec<&Sexp> = all
        .iter()
        .filter(|term| matches!(term, Sexp::List(items) if matches!(items.first(), Some(Sexp::Atom(head)) if head == "=>")))
        .collect();
    let states: usize = (0..9)
        .find(|n| script.contains(&format!("(<= m0 {n})")))
        .map(|last| last + 1)
        .expect("a range for m0");
    // Position 0 reads each letter once; positions 1 and 2 each state and letter.
    let letters = implications
        .iter()
        .filter(|term| matches!(term, Sexp::List(items) if show(&items[2]).starts_with("(= m0 ")))
        .count();
    assert_eq!(implications.len(), letters * (1 + 2 * states));
    let last_step = all
        .iter()
        .rposition(|term| show(term).contains("s2.c.value s1.c.value"))
        .expect("a step");
    let first_implication = all
        .iter()
        .position(|term| matches!(term, Sexp::List(items) if matches!(items.first(), Some(Sexp::Atom(head)) if head == "=>")))
        .expect("an implication");
    assert!(first_implication > last_step);
    let step_case = world
        .query(0, SmtQueryKind::InductionStep { depth: 2 })
        .expect("encodes");
    assert!(
        !assertions(&step_case)
            .iter()
            .any(|term| matches!(term, Sexp::List(items) if show(&items[0]) == "=>" && show(&items[2]).starts_with("(= m0 "))),
        "m0 is constrained by its range alone"
    );
}

/// FR-315-AC-21: the refusals, with their codes.
#[trace(
    "TC-900",
    "FR-315-AC-21",
    "FR-315-AC-40",
    "FR-315-AC-69",
    "FR-315-AC-70"
)]
#[test]
fn each_refusal_has_its_code_and_symbolic_parameters_are_encoded() {
    let code = |result: Result<String, SmtEncodingRefusal>| match result {
        Err(refusal) => refusal.code().expect("a refusal, not a fault"),
        Ok(script) => panic!("expected a refusal, got\n{script}"),
    };
    let counter_world = counter(
        INFINITE,
        &[
            "always eventually holds(c.value = 0)",
            "always holds(c.value * c.value <= 9)",
            "always holds(c.value <= 3)",
        ],
    );
    let kind = SmtQueryKind::Unrolling { depth: 1 };
    let item_form = counter_world.query(0, kind);
    assert_eq!(item_form, counter_world.query(0, kind));
    assert_eq!(code(item_form), "item-form");
    let out_of_fragment = counter_world.query(1, kind);
    assert_eq!(out_of_fragment, counter_world.query(1, kind));
    assert_eq!(code(out_of_fragment), "out-of-fragment");
    let large_depth = SmtQueryKind::Unrolling { depth: 1 << 20 };
    let large_depth_refusal = counter_world.query(2, large_depth);
    assert_eq!(large_depth_refusal, counter_world.query(2, large_depth));
    match large_depth_refusal {
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge {
            measure,
            value,
            limit,
            setting,
        })) => assert_eq!(
            (measure, value, limit, setting),
            (
                Measure::Constants,
                1_048_577,
                1_048_576,
                "smt_encoding.max_constants"
            )
        ),
        other => panic!("expected too-large, got {other:?}"),
    }
    let nested = counter(
        BOUNDED,
        &["always[0,3] eventually[0,1] holds(c.value >= 1)"],
    );
    let nested_item_form = nested.query(0, kind);
    assert_eq!(nested_item_form, nested.query(0, kind));
    assert_eq!(code(nested_item_form), "item-form");
    let subject = counter_world.without_initial_state(&["c"]);
    let no_initial = encode_smt_query(
        &subject,
        SmtItem::Clause(&counter_world.clauses[2]),
        kind,
        &SmtEncodingLimits::default(),
        &mut crate::ctx(),
    );
    assert_eq!(
        no_initial,
        encode_smt_query(
            &subject,
            SmtItem::Clause(&counter_world.clauses[2]),
            kind,
            &SmtEncodingLimits::default(),
            &mut crate::ctx(),
        )
    );
    assert_eq!(
        no_initial.map_err(|refusal| refusal.code()),
        Err(Some("no-initial-state"))
    );
    let none = world(
        ("Counter", "c"),
        &document(
            "Counter",
            vec![field("Counter", "value", &ident("Level"), "required")],
            vec![operation("Counter", "inc", &["value"])],
        ),
        COUNTER_CONTRACT,
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[],
    );
    let no_instance = none.query_with(&[], 0, kind);
    assert_eq!(no_instance, none.query_with(&[], 0, kind));
    assert_eq!(code(no_instance), "no-instance");
    let spawning = world(
        ("Counter", "c"),
        &document(
            "Counter",
            vec![field("Counter", "value", &ident("Level"), "required")],
            vec![operation_with("Counter", "spawn", &[], None, &[], true)],
        ),
        "",
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let spawning_refusal = spawning.query(0, kind);
    assert_eq!(spawning_refusal, spawning.query(0, kind));
    match spawning_refusal {
        Err(SmtEncodingRefusal::Refused(Refusal::ObjectLifecycle(locus))) => {
            assert!(format!("{locus:?}").contains("spawn"), "{locus:?}");
        }
        other => panic!("expected object-lifecycle, got {other:?}"),
    }
    let parameter_document = document(
        "Counter",
        vec![field("Counter", "value", &ident("Level"), "required")],
        vec![operation_with(
            "Counter",
            "setTo",
            &[("n", "ix://filament/native/Integer".to_owned())],
            None,
            &["value"],
            false,
        )],
    );
    let unbounded = world(
        ("Counter", "c"),
        &parameter_document,
        "",
        INFINITE,
        &["always holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let script = unbounded
        .query(0, kind)
        .expect("unbounded translated parameter encodes");
    assert!(script.contains("(set-logic LIA)"), "{script}");
    assert!(
        script.contains("(declare-const s0.a0.o0.p0 Int)"),
        "{script}"
    );
    let finite = world(
        ("Counter", "c"),
        &parameter_document,
        "pre Set using v on M::Counter::setTo { self.value = n }\n",
        BOUNDED,
        &["always[0,1] holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let terminal_script = finite
        .deadlock(SmtQueryKind::Unrolling { depth: 0 })
        .expect("terminal check quantifies an unbounded parameter");
    assert!(
        terminal_script.starts_with("(set-logic LIA)\n"),
        "{terminal_script}"
    );
    assert!(
        terminal_script.contains("(forall ((u0.0.0.0 Int))"),
        "{terminal_script}"
    );
    let quantified_enabledness =
        "(forall ((u0.0.0.0 Int)) (=> true (not (= s0.c.value u0.0.0.0))))";
    assert!(
        terminal_script.contains(quantified_enabledness),
        "the terminal check excludes every admissible setTo argument: {terminal_script}"
    );
    assert!(
        !terminal_script.contains("(declare-const s0.a0.o0.p0 Int)"),
        "{terminal_script}"
    );
    assert!(
        terminal_script.contains("(exists ((f0.a0.o0.p0 Int))"),
        "{terminal_script}"
    );
    let disabled = world(
        ("Counter", "c"),
        &parameter_document,
        "pre Set using v on M::Counter::setTo { false }\n",
        BOUNDED,
        &["always[0,1] holds(c.value <= 3)"],
        &[("c", json!({"value": {"integer": "0"}}))],
    )
    .deadlock(SmtQueryKind::Unrolling { depth: 0 })
    .expect("a disabled operation has a terminal witness");
    assert!(
        disabled.contains("(forall ((u0.0.0.0 Int)) (=> true (not false)))"),
        "the disabled precondition makes every admissible tuple terminal: {disabled}"
    );
}

/// FND-005: a step case whose pairwise distinctness alone passes the byte
/// limit refuses `script-bytes` without writing the pairs.
#[trace("TC-900")]
#[test]
fn a_step_case_over_the_byte_limit_refuses_before_it_builds_the_pairs() {
    let world = counter(INFINITE, &["always holds(c.value <= 3)"]);
    match world.query(
        0,
        SmtQueryKind::InductionStep {
            depth: (1 << 20) - 1,
        },
    ) {
        Err(SmtEncodingRefusal::Refused(Refusal::TooLarge { measure, limit, .. })) => {
            assert_eq!((measure, limit), (Measure::ScriptBytes, 1 << 28));
        }
        other => panic!(
            "expected too-large, got {:?}",
            other.map(|script| script.len())
        ),
    }
}

/// FR-315-AC-27: an operation's postcondition failure over its one candidate
/// reads each result in order, and its disjunct is the disjunction of them.
#[trace("TC-900", "FR-315-AC-27")]
#[test]
fn a_later_result_fails_only_where_the_earlier_ones_are_rejected() {
    let boolean = "ix://filament/native/Boolean".to_owned();
    let package = document(
        "Tally",
        vec![
            field("Tally", "tally", &ident("Level"), "required"),
            field("Tally", "next", &ident("Level"), "required"),
        ],
        vec![
            operation("Tally", "bump", &["tally", "next"]),
            operation_with("Tally", "peek", &[], Some(boolean), &[], false),
        ],
    );
    let world = world(
        ("Tally", "t"),
        &package,
        &format!(
            "{TALLY_CONTRACT}post P using v on M::Tally::peek {{ result = (self.tally < 3 and self.next = self.tally + 1) }}\n"
        ),
        INFINITE,
        &["always holds(t.tally < 3)"],
        &[(
            "t",
            json!({"tally": {"integer": "0"}, "next": {"integer": "1"}}),
        )],
    );
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 1 })
        .expect("encodes");
    let all = assertions(&script);
    let negated = operands(&all[all.len() - 1], "or");
    let failure = negated
        .iter()
        .find(|disjunct| disjunct.starts_with("(or ") && disjunct.contains("(and (not "))
        .unwrap_or_else(|| panic!("{negated:?}"));
    let parsed = parse(failure).remove(0);
    let Sexp::List(items) = &parsed else {
        panic!("{failure}")
    };
    assert_eq!(items.len(), 3, "(or U1 (and (not A1) U2)): {failure}");
    let second = show(&items[2]);
    assert!(second.starts_with("(and (not "), "{second}");
    // `peek`'s postcondition part is `(or A1 A2)`.
    let step = operands(
        all.iter()
            .find(|term| show(term).contains("s1.t.next s0.t.next"))
            .expect("a step"),
        "or",
    );
    assert_eq!(step.len(), 3, "bump, peek, stutter");
    assert!(step[1].starts_with("(and (or "), "{}", step[1]);
}

/// FR-315-AC-31 (the violation order): the violation of `always[0,3]` is
/// `h<p>` and then the negation of the atom, as two disjuncts, at positions
/// 0 to 3 and at no position past 3. S3 proves no range for AC-31's
/// `pre(self.value) + 1` form (`Unproved(Range)`), so this fixture reads the
/// subtraction form, whose postcondition holds no partial construct and has
/// no failure term; the `(and (not h<p>) F)` shape is read in the tests of
/// AC-4 and AC-27 under infinite-trace only.
#[trace("TC-900", "FR-315-AC-31")]
#[test]
fn the_always_violation_is_two_disjuncts_per_position() {
    let world = counter(BOUNDED, &["always[0,3] holds(c.value <= 3)"]);
    let script = world
        .query(0, SmtQueryKind::Unrolling { depth: 5 })
        .expect("encodes");
    let negated = operands(assertions(&script).last().expect("negated"), "or");
    let mut expected = Vec::new();
    for position in 0..=3 {
        expected.push(format!("h{position}"));
        expected.push(format!("(not (<= s{position}.c.value 3))"));
    }
    assert_eq!(negated, expected);
}

/// FR-315-AC-45 and FR-315-AC-50: the scripts of TP-3 items, which read a
/// tabulated monitor, are byte-equal to the golden bytes recorded from `main`
/// before the table was built through the `CheckedFormula` constructor.
#[trace("TC-1264", "FR-315-AC-50")]
#[test]
fn monitored_scripts_are_byte_equal_to_the_recorded_golden_bytes() {
    let world = counter(
        INFINITE,
        &[
            "always (holds(c.value = 3) implies always holds(c.value = 3))",
            "always[0,1] holds(c.value <= 3)",
        ],
    );
    let kinds = [
        ("unrolling-2", SmtQueryKind::Unrolling { depth: 2 }),
        ("base-1", SmtQueryKind::InductionBase { depth: 1 }),
        ("step-2", SmtQueryKind::InductionStep { depth: 2 }),
    ];
    for (clause, name) in [(0, "implies-always"), (1, "bounded-always")] {
        for (label, kind) in kinds {
            let script = world.query(clause, kind).expect("encodes");
            let path = format!(
                "{}/tests/golden/smt_monitor/{name}-{label}.smt2",
                env!("CARGO_MANIFEST_DIR")
            );
            let golden = std::fs::read(&path).expect("the golden file");
            assert_eq!(script.as_bytes(), golden.as_slice(), "{name}-{label}");
        }
    }
}

/// FR-315-AC-50: the table of a TP-3 item is the one the constructor over the
/// item's formula and profile gives, with the numbering of the golden scripts.
#[trace("TC-1264", "FR-315-AC-50")]
#[test]
fn the_tp3_item_table_is_the_constructors_table() {
    let world = counter(
        INFINITE,
        &["always (holds(c.value = 3) implies always holds(c.value = 3))"],
    );
    let clause = &world.clauses[0];
    let evaluator_clause = clause;
    let limits = SmtEncodingLimits::default();
    let of = MonitorTable::of(
        evaluator_clause,
        limits.max_monitor_atoms,
        limits.max_monitor_states,
    )
    .expect("tabulates");
    let over = MonitorTable::over(
        evaluator_clause.formula(),
        evaluator_clause.profile(),
        limits.max_monitor_atoms,
        limits.max_monitor_states,
    )
    .expect("tabulates");
    assert_eq!(of, over);
    assert_eq!(of.atoms().len(), 2);
    assert_eq!((of.states(), of.initial()), (3, 0));
    assert!(of.rejecting().is_some());
    let moves: Vec<(usize, u64, usize)> = of
        .moves()
        .iter()
        .map(|step| (step.from, step.letter, step.to))
        .collect();
    assert_eq!(moves, IMPLIES_ALWAYS_MOVES);
}

/// The numbered moves of `always (A implies always B)` over two atoms:
/// breadth-first numbering, initial state 0, letter bit `j` being atom `j`.
pub(crate) const IMPLIES_ALWAYS_MOVES: [(usize, u64, usize); 12] = [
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

/// FR-315-AC-32: the hyper refusals are codes of the closed set, applied in
/// the order FR-315 states them.
#[trace("TC-900", "FR-315-AC-32")]
#[test]
fn the_hyper_refusals_are_closed_codes_in_their_stated_order() {
    let clause = || "NonInterference".to_owned();
    let refusals = [
        Refusal::HyperForm {
            clause: clause(),
            form: "HP-3",
        },
        Refusal::SubjectBinding { alias: None },
        Refusal::InstanceBinding {
            parameter: "v".to_owned(),
        },
        Refusal::ProductIdentity { clause: clause() },
        Refusal::HyperBody { clause: clause() },
        Refusal::MatchConjunct {
            clause: clause(),
            conjunct: 2,
            site: "hyper NonInterference match 2".to_owned(),
            tuple: vec!["step(0)".to_owned(), "step(0)".to_owned()],
        },
    ];
    let codes: Vec<&str> = refusals.iter().map(Refusal::code).collect();
    assert_eq!(
        codes,
        [
            "hyper-form",
            "subject-binding",
            "instance-binding",
            "product-identity",
            "hyper-body",
            "match-conjunct"
        ]
    );
    let rows: Vec<u8> = refusals.iter().map(Refusal::row).collect();
    assert!(rows.windows(2).all(|pair| pair[0] < pair[1]), "{rows:?}");
    assert!(rows[0] > 17);
}
