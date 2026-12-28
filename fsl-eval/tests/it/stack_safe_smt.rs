// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-5 (TC-902): smt entry points take 100,000-deep inputs on a
//! 512 KiB stack.
//!
//! `encode_smt_query` reads a clause whose state predicate nests 100,000
//! levels and prints it into the script, with no nesting refusal; the
//! public `smt::script::Term` prints, clones, compares, formats, normalizes
//! and drops a 100,000-deep term. Each case runs on a thread spawned with a
//! 512 KiB stack, so a recursive walk anywhere in the path overflows the test.

use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::Integer;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ExpansionLimits, ModelSimulationRequest, PopulationUniverse};
use fsl_eval::smt::script::Term;
use fsl_eval::smt::{encode_smt_query, SmtEncodingLimits, SmtItem, SmtQueryKind};
use fsl_foundation::SourceIdentity;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning, ModelPackageInput};
use fsl_semantics::model::observation::{DocumentProvision, DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

const DEPTH: usize = 100_000;
const SMALL_STACK: usize = 512 * 1024;
const PACKAGE: &str = "test/stack-safe-smt";
const INFINITE: &str = "filament.temporal.infinite-trace/v1";

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(run)
        .expect("spawns")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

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

/// The domain package: `Counter` with one `Int[0, 3]` field `value`, an
/// operation `inc` that modifies it, and the population `objects`.
fn document() -> Vec<u8> {
    let level = ident("Level");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{level}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&level),
        })
    };
    let field = ident("Counter/value");
    let inc = ident("Counter/inc");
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
    let counter = ident("Counter");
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
            wire_type(&level, "value_type", json!({"scalar": "integer",
                "constraints": [constraint("min", "0"), constraint("max", "3")]})),
            wire_type(&counter, "object_type", json!({
                "supertypes": [],
                "fields": [{
                    "identity": field, "name": "value", "typeRef": level,
                    "presence": "required", "nullable": false, "defaultKind": "none",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                    "origin": origin(&field),
                }],
                "operations": [{
                    "identity": inc, "name": "inc", "params": [], "pre": [], "post": [],
                    "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
                        "startLine": 1, "startColumn": 1}},
                    "frame": {"modifies": [field], "creates": [], "deletes": []},
                }],
                "relationships": [],
            })),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [counter], "extent": "closed", "origin": origin(&population),
        }],
    })
    .to_string()
    .into_bytes()
}

/// `c.value` under `levels` nested levels, alternately `-( … )` and
/// `… + 1`, so its type stays within `Int[-3, 3]` at any depth.
fn deep_sum(levels: usize) -> String {
    let negations = levels.div_ceil(2);
    let mut text = "-(".repeat(negations);
    text.push_str("c.value");
    for level in 0..levels {
        text.push_str(if level % 2 == 0 { ")" } else { " + 1" });
    }
    text
}

/// A checked package with one clause, `always holds(<formula> <= 3)` over
/// `c: M::Counter`, the domain it reads and the snapshot of `c` at 0.
struct World {
    package: CheckedPackage,
    clause: CheckedTemporalClause,
    packages: ModelPackageInput,
    snapshots: DocumentProvision,
}

fn world(formula: &str) -> World {
    let document = document();
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the domain admits");
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{INFINITE}\";\n\
         model M = \"{PACKAGE}\";\n\
         temporal C using t over (c: M::Counter) clock \"model-steps\" on origin {{ always holds({formula} <= 3) }}\n",
    );
    let limits = fsl_cst::SyntaxLimits {
        source_bytes: unit.len() + 1,
        tokens: 8 * DEPTH,
        nodes: 64 * DEPTH,
        ..fsl_cst::SyntaxLimits::default()
    };
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("agent-ix", "stack-safe-smt"),
        "stack-safe-smt.native",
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
            &fsl_cst::ParserContext::new(),
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .expect("the operation clauses parse");
    let checking = CheckingLimits::default()
        .with_nodes(u64::try_from(64 * DEPTH).expect("fits"))
        .with_input_bytes(u64::try_from(64 * unit.len()).expect("fits"));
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
    .check(
        CheckMode::Linked,
        checking,
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let clause = crate::clause_copy(graph.checked().temporal_clauses()[0].clause());
    let header = json!({"identity": PACKAGE});
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current", "model": header,
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": ident("objects"), "complete": true,
            "objects": [{"key": "c", "type": ident("Counter"),
                "fields": {"value": {"integer": "0"}}}]}],
    });
    let bytes = snapshot.to_string().into_bytes();
    World {
        package: CheckedPackage::link(graph),
        clause,
        packages,
        snapshots: BTreeMap::from([(
            fsl_semantics::model::observation::document_reference(&bytes)
                .expect("a document names itself"),
            bytes,
        )]),
    }
}

impl World {
    fn query(&self, kind: SmtQueryKind) -> String {
        let subject = ModelSubject {
            simulation: ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(&self.package),
                packages: &self.packages,
                snapshots: &self.snapshots,
                initial: vec![DocumentRef {
                    authority: "test".to_owned(),
                    identity: "s0".to_owned(),
                }],
                universes: vec![PopulationUniverse {
                    population: DeclarationKey {
                        package: PACKAGE.to_owned(),
                        node: ident("objects"),
                    },
                    keys: vec!["c".to_owned()],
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
        };
        let limits = SmtEncodingLimits {
            max_script_bytes: 1 << 30,
            ..SmtEncodingLimits::default()
        };
        let script = encode_smt_query(
            &subject,
            SmtItem::Clause(&self.clause),
            kind,
            &limits,
            &mut crate::ctx(),
        )
        .unwrap_or_else(|refusal| panic!("the query encodes: {refusal:?}"));
        String::from_utf8(script).expect("a script is UTF-8")
    }
}

/// FR-356-AC-5: a clause whose state predicate nests 100,000 levels of
/// negation and addition encodes into an unrolling query on a 512 KiB
/// stack, with no nesting refusal (the reading used to refuse past 256
/// levels), and the script holds every level.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn encode_smt_query_reads_a_100000_deep_predicate_on_a_small_stack() {
    let script = on_small_stack(|| {
        let world = world(&deep_sum(DEPTH));
        world.query(SmtQueryKind::Unrolling { depth: 1 })
    });
    assert!(
        script.matches("(- ").count() >= DEPTH / 2,
        "every negation is printed"
    );
    assert!(script.ends_with("(check-sat)\n"));
}

/// The 300-level predicate past the old 256-level cap encodes to the same
/// script shape as a shallow one: one assertion per position read.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn encode_smt_query_reads_past_the_old_nesting_cap() {
    let shallow = world(&deep_sum(4)).query(SmtQueryKind::Unrolling { depth: 1 });
    let deep = world(&deep_sum(300)).query(SmtQueryKind::Unrolling { depth: 1 });
    assert_eq!(
        deep.matches("(assert ").count(),
        shallow.matches("(assert ").count()
    );
    assert!(deep.matches("(- ").count() >= 150);
}

/// `x` under `levels` nested levels, cycling through `(+ t 1)`, `(- t)` and
/// `(* 2 t)`, built bottom up in a loop.
fn deep_term(
    levels: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Term, filament_exact::Stop> {
    let mut term = Term::constant("x", bounds, storage)?;
    for level in 0..levels {
        term = match level % 3 {
            0 => Term::add([term, Term::int(1, bounds, storage)?], bounds, storage)?,
            1 => term.negated(bounds, storage)?,
            _ => Term::scaled(Integer::from(1_i64), term, bounds, storage)?,
        };
    }
    Ok(term)
}

/// FR-356-AC-5: the public term prints, clones, compares, formats and
/// drops at 100,000 levels on a 512 KiB stack.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn a_100000_deep_term_prints_clones_compares_and_drops_on_a_small_stack() {
    on_small_stack(|| {
        let bounds = crate::shared_bounds();
        let storage = crate::builder();
        let term = deep_term(DEPTH, bounds, &storage).expect("an admitted deep term");
        let text = term.text(bounds, &storage).expect("an admitted text");
        assert_eq!(text.matches("(+ ").count(), DEPTH.div_ceil(3));
        let copy = term
            .checked_copy(bounds, &storage)
            .expect("an admitted copy");
        assert_eq!(copy, term);
        assert_ne!(
            copy,
            deep_term(DEPTH - 1, bounds, &storage).expect("an admitted deep term")
        );
        let shown = format!("{term:?}");
        assert!(shown.starts_with("Add([Scale("), "{}", &shown[..40]);
        assert_eq!(shown.matches("Negate(").count(), (DEPTH + 1) / 3);
        drop(copy);
        drop(term);
    });
}

/// FR-356-AC-5: the refinement normal form rewrites a 100,000-deep term on
/// a 512 KiB stack: the negations cancel in pairs, the unit products drop
/// and the additions gather into one literal.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn a_100000_deep_term_normalizes_on_a_small_stack() {
    on_small_stack(|| {
        let bounds = crate::shared_bounds();
        let storage = crate::builder();
        let levels = 6 * (DEPTH / 6);
        let normal = deep_term(levels, bounds, &storage)
            .expect("an admitted deep term")
            .normal(bounds, &storage)
            .expect("an admitted normal form");
        // Every six levels, `-(-(x + 1) + 1)` is `x`.
        assert_eq!(
            normal.text(bounds, &storage).expect("an admitted text"),
            "x"
        );
    });
}

/// FR-356-AC-8: a 1,000,000-deep term drops on a 512 KiB stack.
#[trace("FR-356-AC-8", "TC-902")]
#[test]
fn a_1000000_deep_term_drops_on_a_small_stack() {
    on_small_stack(|| {
        let bounds = crate::shared_bounds();
        let storage = crate::builder();
        drop(deep_term(1_000_000, bounds, &storage).expect("an admitted deep term"));
    });
}
