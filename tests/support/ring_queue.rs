// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-020 §8's ring buffer refined to a queue (FR-139, FR-140; TC-544,
//! TC-545): two domain packages and the `RingIsQueue` refinement over them,
//! assembled and checked with the rest of its unit.
//!
//! The abstract package `example/ring-queue-spec` holds `Queue { items,
//! used, busy, cells, lone, ghost, solid, total }` and `Cell { value }`; the
//! concrete package `example/ring-queue-impl` holds `Ring { head, size }` and
//! `Slot { ring, index, value }` with the populations `rings` and `slots`.
//! Every row of `RingIsQueue` reads `R::slots` whole.

#![allow(
    dead_code,
    reason = "each test binary uses the part of the fixture it needs"
)]

use filament_semantic_value::checking::CheckMode;

use filament_checked::key::DeclarationKey;
use filament_semantic_value::checking::CheckingLimits;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{PackageDeclarations, SemanticCheckRefusal};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning, ModelPackageInput};
use serde_json::{json, Value};

thread_local! {
    /// One roomy bounds and storage pair per thread, which the fixtures below
    /// admit every unit and package under.
    static ROOM: &'static (filament_exact::Bounds, filament_exact::StorageBudget) = {
        let limit = 1 << 20;
        Box::leak(Box::new((
            filament_exact::Bounds::new(
                filament_exact::ValueLimits {
                    integer_bits: limit,
                    decimal_digits: limit,
                    scale_expansion: limit,
                    text_input_bytes: limit,
                    text_scalars: limit,
                    normalized_scalars: limit,
                    unit_edges: limit,
                    value_occurrences: limit,
                },
                filament_exact::Cancel::new(),
            ),
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1 << 34),
        )))
    };
}

fn bounds() -> &'static filament_exact::Bounds {
    ROOM.with(|room| &room.0)
}

fn storage() -> &'static filament_exact::StorageBudget {
    ROOM.with(|room| &room.1)
}

/// The ring fixtures declare no reward, so the checker never asks for one.
struct NoRewards;

impl fsl_semantics::model::reward::RewardEvaluator for NoRewards {
    fn evaluate(
        &self,
        _graph: &filament_checked::CheckedGraph,
        _reward: &filament_checked::model::probabilistic::CheckedReward,
        _arguments: Vec<filament_exact::Value>,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
    ) -> Result<
        Result<filament_exact::Value, fsl_semantics::model::reward::RewardEvaluationFailure>,
        filament_exact::Stop,
    > {
        Ok(Ok(filament_exact::Value::Integer(
            filament_exact::Integer::from(0_i64),
        )))
    }
}

/// The abstract package.
pub(crate) const QUEUE: &str = "example/ring-queue-spec";
/// The concrete package.
pub(crate) const RING: &str = "example/ring-queue-impl";

const INTEGER: &str = "ix://filament/native/Integer";
const BOOLEAN: &str = "ix://filament/native/Boolean";

/// The identity text of `path` in `package`.
pub(crate) fn node(package: &str, path: &str) -> String {
    format!("ix://{package}/{path}")
}

/// The declaration key of `path` in `package`.
pub(crate) fn key(package: &str, path: &str) -> DeclarationKey {
    DeclarationKey {
        package: package.to_owned(),
        node: node(package, path),
    }
}

pub(super) fn origin(package: &str, path: &str) -> Value {
    let identity = node(package, path);
    json!({"generated": {
        "generatorIdentity": identity,
        "generatorVersion": "1.0.0",
        "inputIdentities": [identity],
    }})
}

pub(super) fn construct(package: &str, name: &str, semantic_meaning: &str) -> Value {
    json!({
        "kind": {"module": package, "name": name},
        "moduleVersion": "1.0.0",
        "construct": {
            "identity": "none", "shape": "record", "members": {},
            "meaning": semantic_meaning,
        },
    })
}

pub(super) fn declaration(package: &str, path: &str, kind: &str, members: Value) -> Value {
    let mut value = json!({
        "identity": node(package, path), "displayName": node(package, path),
        "kind": {"module": package, "name": kind},
        "roles": [], "origin": origin(package, path),
        "constraints": [], "extensions": [], "unknownPolicy": "reject",
    });
    value
        .as_object_mut()
        .expect("an object")
        .extend(members.as_object().expect("an object").clone());
    value
}

/// `Int[0, upper]` as a declared value type.
pub(crate) fn bounded(package: &str, name: &str, upper: u32) -> Value {
    ranged(package, name, 0, upper)
}

/// `Int[lower, upper]` as a declared value type.
pub(super) fn ranged(package: &str, name: &str, lower: u32, upper: u32) -> Value {
    let constraints: Vec<Value> = [("min", lower.to_string()), ("max", upper.to_string())]
        .iter()
        .map(|(keyword, value)| {
            let path = format!("{name}/constraints/{keyword}");
            json!({
                "identity": node(package, &path), "keyword": keyword,
                "operands": {"value": value},
                "appliesTo": INTEGER,
                "diagnosticCode": format!("bound.{keyword}"),
                "origin": origin(package, &path),
            })
        })
        .collect();
    declaration(
        package,
        name,
        "value_type",
        json!({"scalar": "integer", "constraints": constraints}),
    )
}

/// An `Option<T>` value type used as a required object field.
pub(super) fn option(package: &str, name: &str, inner: &str) -> Value {
    let identity = node(package, name);
    json!({
        "identity": identity, "displayName": identity,
        "kind": "option", "roles": [], "origin": origin(package, name),
        "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "inner": inner,
    })
}

/// A field with the multiplicity `lower..upper`: `(1, 1, false)` is a single
/// value, `(0, n, true)` a sequence and `(0, n, false)` a set.
pub(super) fn field(
    package: &str,
    owner: &str,
    name: &str,
    type_ref: &str,
    (lower, upper, ordered): (u32, u32, bool),
) -> Value {
    let path = format!("{owner}/{name}");
    json!({
        "identity": node(package, &path), "name": name, "typeRef": type_ref,
        "presence": "required", "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": lower, "upper": upper, "ordered": ordered, "unique": !ordered},
        "origin": origin(package, &path),
    })
}

pub(crate) fn single(package: &str, owner: &str, name: &str, type_ref: &str) -> Value {
    field(package, owner, name, type_ref, (1, 1, false))
}

/// The operation `name` of `owner`, taking `parameters` (name, type) and
/// returning `returns`, whose frame modifies `modifies`.
pub(crate) fn operation(
    package: &str,
    owner: &str,
    name: &str,
    parameters: &[(&str, &str)],
    returns: Option<&str>,
    modifies: &[&str],
) -> Value {
    let path = format!("{owner}/{name}");
    let mut value = json!({
        "identity": node(package, &path), "name": name,
        "params": parameters
            .iter()
            .map(|(parameter_name, type_ref)| {
                let parameter_path = format!("{path}/{parameter_name}");
                json!({
                    "identity": node(package, &parameter_path), "name": parameter_name,
                    "typeRef": type_ref, "presence": "required", "nullable": false,
                    "defaultKind": "none",
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                    "origin": origin(package, &parameter_path),
                })
            })
            .collect::<Vec<_>>(),
        "pre": [], "post": [],
        "origin": {"source": {
            "sourceIdentity": node(package, "spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1,
        }},
        "frame": {
            "modifies": modifies
                .iter()
                .map(|field| node(package, &format!("{owner}/{field}")))
                .collect::<Vec<_>>(),
            "creates": [], "deletes": [],
        },
    });
    if let Some(type_ref) = returns {
        value["returns"] = json!({
            "typeRef": type_ref,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        });
    }
    value
}

pub(crate) fn object_type(
    package: &str,
    name: &str,
    fields: Vec<Value>,
    operations: Vec<Value>,
) -> Value {
    declaration(
        package,
        name,
        "object_type",
        json!({
            "supertypes": [],
            "fields": fields,
            "operations": operations,
            "relationships": [],
        }),
    )
}

pub(crate) fn population(package: &str, name: &str, member: &str) -> Value {
    json!({
        "identity": node(package, name), "displayName": node(package, name),
        "kind": {"module": package, "name": "population"},
        "members": [node(package, member)], "extent": "closed",
        "origin": origin(package, name),
    })
}

pub(crate) fn document(package: &str, types: Vec<Value>, populations: Vec<Value>) -> Vec<u8> {
    let has_record = types
        .iter()
        .any(|ty| ty["kind"]["name"] == "record_value_type");
    let has_tuple = types.iter().any(|ty| ty["kind"]["name"] == "tuple_type");
    let has_variant = types.iter().any(|ty| ty["kind"]["name"] == "variant_type");
    let mut constructs = vec![
        construct(package, "object_type", meaning::OBJECT_TYPE),
        construct(package, "population", meaning::POPULATION),
        construct(package, "value_type", meaning::VALUE_TYPE),
    ];
    if has_record {
        constructs.push(construct(
            package,
            "record_value_type",
            meaning::RECORD_VALUE_TYPE,
        ));
    }
    if has_tuple {
        constructs.push(json!({
            "kind": {"module": package, "name": "tuple_type"},
            "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "tuple", "members": {"positions": "required"}, "meaning": meaning::TUPLE_VALUE_TYPE}
        }));
    }
    if has_variant {
        constructs.push(json!({
            "kind": {"module": package, "name": "variant_type"},
            "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "enumeration", "members": {"variants": "required"}, "meaning": meaning::VARIANT_TYPE}
        }));
    }
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {
            "identity": node(package, "spec"), "version": "1.0.0",
            "dialect": "spec-bundle",
        },
        "package": {
            "identity": package, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": [],
        },
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": types,
        "populations": populations,
    })
    .to_string()
    .into_bytes()
}

/// The abstract package: `Queue` with `enq(x)` and `deq()`, and `Cell`, over
/// `Digit = Int[0, 1]` and `Two = Int[0, 2]`.
pub(super) fn queue_spec() -> Vec<u8> {
    let digit = node(QUEUE, "Digit");
    let two = node(QUEUE, "Two");
    document(
        QUEUE,
        vec![
            bounded(QUEUE, "Digit", 1),
            bounded(QUEUE, "Two", 2),
            object_type(
                QUEUE,
                "Queue",
                vec![
                    field(QUEUE, "Queue", "items", &digit, (0, 2, true)),
                    single(QUEUE, "Queue", "used", &two),
                    single(QUEUE, "Queue", "busy", BOOLEAN),
                    field(QUEUE, "Queue", "cells", &node(QUEUE, "Cell"), (0, 2, false)),
                    single(QUEUE, "Queue", "lone", &digit),
                    single(QUEUE, "Queue", "ghost", &digit),
                    single(QUEUE, "Queue", "solid", BOOLEAN),
                    single(QUEUE, "Queue", "total", &two),
                ],
                vec![
                    operation(QUEUE, "Queue", "enq", &[("x", &digit)], None, &["items"]),
                    operation(QUEUE, "Queue", "deq", &[], Some(&digit), &["items"]),
                ],
            ),
            object_type(
                QUEUE,
                "Cell",
                vec![single(QUEUE, "Cell", "value", &digit)],
                Vec::new(),
            ),
        ],
        vec![
            population(QUEUE, "queues", "Queue"),
            population(QUEUE, "cells", "Cell"),
        ],
    )
}

/// The concrete package: `Ring { head, size }` and `Slot { ring, index,
/// value }` with `put(x)` and `take()`, the populations `rings` and `slots`.
pub(super) fn ring_buffer() -> Vec<u8> {
    let digit = node(RING, "Digit");
    document(
        RING,
        vec![
            bounded(RING, "Digit", 1),
            bounded(RING, "Two", 2),
            object_type(
                RING,
                "Ring",
                vec![
                    single(RING, "Ring", "head", &digit),
                    single(RING, "Ring", "size", &node(RING, "Two")),
                ],
                Vec::new(),
            ),
            object_type(
                RING,
                "Slot",
                vec![
                    single(RING, "Slot", "ring", &node(RING, "Ring")),
                    single(RING, "Slot", "index", &digit),
                    single(RING, "Slot", "value", &digit),
                ],
                vec![
                    operation(RING, "Slot", "put", &[("x", &digit)], None, &["value"]),
                    operation(RING, "Slot", "take", &[], Some(&digit), &["value"]),
                ],
            ),
        ],
        vec![
            population(RING, "rings", "Ring"),
            population(RING, "slots", "Slot"),
        ],
    )
}

/// The `items` row of ADR-020 §8. `s.index + 0` is `s.index` as an
/// `Integer`, which is what an equality with the `mod` result types.
pub(crate) const ITEMS: &str = "items = seq(i in 0 .. self.size - 1: \
     only(s in R::slots where s.ring = self and s.index + 0 = (self.head + i) mod 2: s.value));";

/// The `Queue` object row's field rows: the `items` row of ADR-020 §8 and
/// one row for each other form that reads the slots whole.
/// `ghost` keeps `s.index + 0`: without it `self.head + 2` is coerced into
/// `Digit` and its range obligation refuses at evaluation, instead of no slot
/// satisfying the condition.
pub(super) fn all_rows() -> String {
    format!(
        "{ITEMS}\n\
         used = count(s in R::slots where s.ring = self);\n\
         busy = exists(s in R::slots where s.value = 1);\n\
         cells = R::slots;\n\
         lone = only(s in R::slots where s.ring = self: s.value);\n\
         ghost = only(s in R::slots where s.ring = self and s.index + 0 = self.head + 2: s.value);\n\
         solid = all(s in R::slots where s.value = 1);\n\
         total = sum(s in R::slots where s.ring = self: s.value);"
    )
}

/// `RingIsQueue` with the `Queue` object row's field rows `rows`, after a
/// state clause under the complete value profile, which is what admits `mod`
/// in the rows (the profile is the unit's, not the row's).
pub(super) fn ring_is_queue(rows: &str) -> String {
    ring_is_queue_over(rows, "value = self.value;")
}

/// [`ring_is_queue`] whose `Cell` object row holds `cell_rows`.
pub(super) fn ring_is_queue_over(rows: &str, cell_rows: &str) -> String {
    format!(
        "invariant Anything using v on R::Ring at current {{ true }}\n\
         refinement RingIsQueue using inf abstract Q concrete R {{\n\
         population Q::queues from R::rings;\n\
         population Q::cells from R::slots;\n\
         object Q::Queue from R::Ring {{ {rows} }}\n\
         object Q::Cell from R::Slot {{ {cell_rows} }}\n\
         step R::Slot::put -> Q::Queue::enq(self.ring, x);\n\
         step R::Slot::take -> Q::Queue::deq(self.ring);\n\
         }}"
    )
}

/// A refusal with the text of the unit it is located at.
pub(crate) struct Refused {
    /// The refusal.
    pub refusal: SemanticCheckRefusal,
    /// The text of the unit at its region.
    pub at: String,
}

/// A checked unit and what built it.
pub(crate) struct Checked {
    /// The checked graph.
    pub graph: SourceCheckedGraph,
    /// The domain packages, by declared identity.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
}

/// The unit holding `body` over both models, checked, or its refusals.
pub(super) fn check(body: &str) -> Result<Checked, Vec<Refused>> {
    check_over(&queue_spec(), body)
}

/// [`check`] over the abstract package `queue`.
pub(super) fn check_over(queue: &[u8], body: &str) -> Result<Checked, Vec<Refused>> {
    check_models(queue, ("R", RING, &ring_buffer()), false, body)
}

/// The unit holding `body` over the abstract package `queue` as `Q` and the
/// concrete package `concrete` (alias, identity, document), which `timed`
/// selects the complete temporal profile for; checked, or its refusals.
pub(super) fn check_models(
    queue: &[u8],
    concrete: (&str, &str, &[u8]),
    timed: bool,
    body: &str,
) -> Result<Checked, Vec<Refused>> {
    check_models_with_profiles(queue, concrete, timed, "", body)
}

/// [`check_models`] with additional profile selections before model selections.
/// `profiles` contains complete declarations, including their trailing newline.
pub(super) fn check_models_with_profiles(
    queue: &[u8],
    concrete: (&str, &str, &[u8]),
    timed: bool,
    profiles: &str,
    body: &str,
) -> Result<Checked, Vec<Refused>> {
    let mut packages = ModelPackageInput::new();
    let mut selections = String::new();
    for (alias, identity, bytes) in [("Q", QUEUE, queue), concrete] {
        let value = serde_json::from_slice(bytes).expect("the fixture model is JSON");
        let mut single = ModelPackageInput::new();
        single
            .insert(
                identity.to_owned(),
                fsl_semantics::model::intake::ModelPackageDocument::from_value(value),
                u64::try_from(bytes.len()).expect("fixture size fits u64"),
            )
            .expect("fixture identity is unique");
        selections.push_str(&format!("model {alias} = {identity:?};\n"));
        packages
            .append(single)
            .expect("package identities are unique");
    }
    let temporal = if timed {
        "profile t = \"filament.temporal.complete/v1\";\n"
    } else {
        ""
    };
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         {temporal}{profiles}{selections}{body}\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "tc-544"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), [], "the unit is admissible: {text}");
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let selected = admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
        bounds(),
        storage(),
    )
    .unwrap_or_else(|refusal| panic!("I1 refused: {refusal:?}"));
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_string(),
        built,
        selected,
        vec![],
        bounds(),
        storage(),
    )
    .unwrap_or_else(|refusal| panic!("{body}: the unit assembles: {refusal:?}"))
    .with_unwritten_refinements();
    let declarations = if timed {
        declarations.with_unwritten_timed_members()
    } else {
        declarations
    };
    let regions = declarations.regions();
    match declarations.check(CheckMode::Linked, CheckingLimits::default(), &NoRewards) {
        Ok(graph) => Ok(Checked { graph, packages }),
        Err(refusals) => Err(refusals
            .into_iter()
            .map(|refusal| {
                let region = regions
                    .refusal_region(&refusal)
                    .unwrap_or_else(|| panic!("{refusal:?} names a region"));
                let (start, end) = (
                    usize::try_from(region.start()).expect("a start"),
                    usize::try_from(region.end()).expect("an end"),
                );
                Refused {
                    at: text[start..end].to_owned(),
                    refusal,
                }
            })
            .collect()),
    }
}

/// [`check`], which must succeed.
pub(super) fn checked(body: &str) -> Checked {
    checked_over(&queue_spec(), body)
}

/// [`check_over`], which must succeed.
pub(super) fn checked_over(queue: &[u8], body: &str) -> Checked {
    check_over(queue, body).unwrap_or_else(|refusals| {
        panic!(
            "{body}: {:?}",
            refusals
                .iter()
                .map(|refused| (&refused.refusal, &refused.at))
                .collect::<Vec<_>>()
        )
    })
}

/// [`check`], which must be refused.
pub(super) fn refused(body: &str) -> Vec<Refused> {
    match check(body) {
        Ok(_) => panic!("{body}: expected a refusal"),
        Err(refusals) => refusals,
    }
}

/// The timed concrete package `example/clock-calls`: `Call { n, d, x }` with the
/// clock `x`, over the population `calls`. The refinement-row fixture of
/// FR-1040-AC-3 (TC-3084): the same `Call` shape as FSpec FR-415-AC-15's.
pub(crate) const CLOCKS: &str = "example/clock-calls";

/// The package `example/clock-calls`: a `Call` with `n` in `0..=2` and the
/// clock field `x`.
pub(super) fn clock_calls() -> Vec<u8> {
    clock_calls_with_heap_fields(false, false)
}

/// The same timed Clock package with required and optional arbitrary
/// integers used by the evaluator's observation-backed allocation controls.
pub(super) fn clock_calls_with_heap_integer() -> Vec<u8> {
    clock_calls_with_heap_fields(true, false)
}

/// The same package with both required and optional heap-backed integers.
pub(super) fn clock_calls_with_optional_heap_integer() -> Vec<u8> {
    clock_calls_with_heap_fields(true, true)
}

fn clock_calls_with_heap_fields(include_heap: bool, include_optional_heap: bool) -> Vec<u8> {
    let two = node(CLOCKS, "Two");
    let mut clock = single(CLOCKS, "Call", "x", "ix://filament/native/Clock");
    clock["multiplicity"]["unique"] = json!(false);
    let mut fields = vec![
        single(CLOCKS, "Call", "n", &two),
        single(CLOCKS, "Call", "d", &node(CLOCKS, "Digit")),
        clock,
    ];
    if include_heap {
        fields.push(single(CLOCKS, "Call", "heap", INTEGER));
    }
    if include_optional_heap {
        let mut optional_heap = single(CLOCKS, "Call", "optionalHeap", INTEGER);
        optional_heap["presence"] = json!("optional");
        fields.push(optional_heap);
    }
    document(
        CLOCKS,
        vec![
            bounded(CLOCKS, "Two", 2),
            bounded(CLOCKS, "Digit", 1),
            object_type(CLOCKS, "Call", fields, Vec::new()),
        ],
        vec![population(CLOCKS, "calls", "Call")],
    )
}

/// The refinement `CallsAreQueue` from the timed `C::Call` to the abstract
/// `Queue`, whose `Queue` object row holds `rows`, under `time C dense unit
/// ms`.
pub(super) fn clock_refinement(rows: &str) -> String {
    format!(
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time C dense unit ms;\n\
         refinement CallsAreQueue using inf abstract Q concrete C {{\n\
         population Q::queues from C::calls;\n\
         population Q::cells from C::calls;\n\
         object Q::Queue from C::Call {{ {rows} }}\n\
         object Q::Cell from C::Call {{ value = self.d; }}\n\
         }}"
    )
}

/// [`check_over`] with the timed concrete package `C` ([`clock_calls`]).
pub(super) fn check_clock_refinement(body: &str) -> Result<Checked, Vec<Refused>> {
    check_models(&queue_spec(), ("C", CLOCKS, &clock_calls()), true, body)
}

/// [`check_clock_refinement`] with the observation-backed heap integer fields.
pub(crate) fn check_clock_refinement_with_heap_integer(
    body: &str,
) -> Result<Checked, Vec<Refused>> {
    check_models(
        &queue_spec(),
        ("C", CLOCKS, &clock_calls_with_heap_integer()),
        true,
        body,
    )
}

/// [`check_clock_refinement`] with required and optional observation-backed heap integers.
pub(super) fn check_clock_refinement_with_optional_heap_integer(
    body: &str,
) -> Result<Checked, Vec<Refused>> {
    check_models(
        &queue_spec(),
        ("C", CLOCKS, &clock_calls_with_optional_heap_integer()),
        true,
        body,
    )
}
