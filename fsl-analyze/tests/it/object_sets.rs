// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cross-route comparison of the object set a claim ranges over (FR-125
//! "Instancing"): every route and checker is given the same populations and
//! asked which keys are instances, or why there are none. Expected values
//! are written from the criteria, never from a route's output.
//!
//! An ordered instance list is read from a route by probing: instance `i`
//! of the expected list is given `age` `i + 1`, and the claim `x.age <= i`
//! is refuted at the `i`-th instance for each `i < n` and proved at `i = n`.
//! An excluded key holds no object, so an extra instance changes a verdict.
//!
//! The analyze routes are driven from a `program` request and from a
//! `package` request over the same unit's handoff (the `package_` rows).
//!
//! Not driven here:
//!
//! - HP-5 (single-existential) from a package: an object parameter is not yet
//!   implemented there (FR-181-AC-10).
//! - The hyper replay and settlement entries of `fsl_replay` called directly
//!   (`replay_hyper_trace_tuple`, `replay_model_relation_tuple`,
//!   `check_match_witness`, `replay_finite_hyper_refutation`,
//!   `check_package_hyper_closure`, `check_model_relation_closure` and the
//!   `settle_*hyper*` and `settle_model_relation_check` functions). The
//!   analyze routes reach them only for the instances their engine decided,
//!   so no row here gives one of them an empty or conflicting set.
//! - Statistical settlement from a package: a bounded probability claim is
//!   refused `not-yet-implemented` (`missing-claim-profile`), since
//!   `probability_claim_form` reads no such form.
//! - The timed routes (zone, digital clocks, timed state graph) from a
//!   package: the request is refused `not-yet-implemented`, since the
//!   fixture's timed form has no package form in the model-check input.
//! - The package form of the library rows (state-graph and closure checkers,
//!   product-closure checker, SMT encoders, plan policy).

use filament_checked::model::state_graph::CheckedStateGraphClaim;
use fsl_replay::plan_certificate::{RetainedPlanSemanticIncomplete, RuleStop};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use filament_checked::model::hyper::HyperForm;
use filament_exact::{ObjectReference, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_analyze::model_check::{
    check_model, check_state_graph, ModelCheckRefusal, ModelCheckRequest, StateGraphItem,
    StateGraphRequest,
};
use fsl_analyze::plan_search::{
    search, CertificateOutcome, PlanCertificateChecker, PlanLengths, PlanSearchLimits,
    PlanSearchRequest, PlanStatus, PlanStopCause,
};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ModelSystem, PopulationUniverse};
use fsl_foundation::diagnostic::Code;
use fsl_package::CheckedPackage;
use fsl_replay::plan_certificate::CheckedPlanReader;
use fsl_replay::{
    check_closure, check_components, check_product_closure, encode_hyper_query,
    encode_temporal_smt_query, ClosureCertificate, ComponentCertificate, HyperQueryRequest,
    ModelCheckItem, ModelCheckLimits, ModelCheckOutcome, ProductClosure, ProductClosureCertificate,
    ProductClosureRequest, ProofCertificate, Refusal as SmtRefusal, SmtEncodingLimits,
    SmtEncodingRefusal, SmtQueryKind, StateGraphCertificate, StateGraphCertificateRequest,
    StateGraphOutcome,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureCheckedCopy};

use fsl_semantics::model::observation::{document_reference, AdmissionFailure, DocumentRef};
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::analyze_cli_support::{analyze, package_selection, request_over, Run, Workspace};
use crate::counter::{declarations_in, unit_text_with_profiles};
use crate::model_instances::{
    document, ident, universes, world, Held, InstanceExtra, World, PACKAGE,
};
use crate::shared_world::ModelDocuments;

struct AcceptCertificate;

impl PlanCertificateChecker<RuleStop, RetainedPlanSemanticIncomplete> for AcceptCertificate {
    fn check(
        &mut self,
        _transport: fsl_replay::plan_certificate_transport::PlanCertificateTransport,
        _budget: fsl_foundation::budget::Budget,
        _plan_value: Option<&filament_exact::Rational>,
        _exec: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<CertificateOutcome, PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete>> {
        Ok(CertificateOutcome::Accepted)
    }
}
use crate::timed_world::{unit_text, DENSE};

#[path = "liveness_empty_components.rs"]
mod liveness_empty_components;

type Named = &'static [(&'static str, &'static [&'static str])];

/// The object set a claim over the case's subject ranges over, or why it has
/// none, in FR-125's order of causes.
#[derive(Clone, Copy, Debug)]
enum Expect {
    Instances(&'static [&'static str]),
    NoInstance,
    NoInitialState,
    Conflict,
    RequiresBound,
}

#[derive(Clone, Copy)]
struct Case {
    name: &'static str,
    populations: Named,
    held: &'static [Held<'static>],
    listed: Named,
    initial: bool,
    make: bool,
    /// The model declares `Animal` as its only object type, which a timed
    /// model needs (FR-230-AC-38).
    single_type: bool,
    over: &'static str,
    expect: Expect,
}

const ONE: Named = &[("animals", &["Animal"])];
const TWO: Named = &[("P1", &["Animal"]), ("P2", &["Dog"])];

const BASE: Case = Case {
    name: "base",
    populations: ONE,
    held: &[("animals", &[("a", "Animal")])],
    listed: &[("animals", &["a"])],
    initial: true,
    make: false,
    single_type: false,
    over: "Animal",
    expect: Expect::NoInstance,
};

const EMPTY_UNIVERSE: Case = Case {
    name: "empty-universe",
    held: &[("animals", &[])],
    listed: &[("animals", &[])],
    ..BASE
};
const ONLY_UNADMITTED: Case = Case {
    name: "only-unadmitted",
    held: &[("animals", &[])],
    listed: &[("animals", &["u"])],
    ..BASE
};
const ORPHAN: Case = Case {
    name: "orphan",
    over: "Thing",
    ..BASE
};
const NO_INITIAL: Case = Case {
    name: "no-initial",
    initial: false,
    expect: Expect::NoInitialState,
    ..BASE
};
const EMPTY_UNIVERSE_NO_INITIAL: Case = Case {
    name: "empty-universe-no-initial",
    held: &[("animals", &[])],
    listed: &[("animals", &[])],
    initial: false,
    expect: Expect::NoInitialState,
    ..BASE
};
const ORPHAN_NO_INITIAL: Case = Case {
    name: "orphan-no-initial",
    over: "Thing",
    initial: false,
    expect: Expect::NoInitialState,
    ..BASE
};
const NO_UNIVERSE: Case = Case {
    name: "no-universe-no-initial",
    listed: &[],
    initial: false,
    expect: Expect::RequiresBound,
    ..BASE
};
const CONFLICT: Case = Case {
    name: "conflicting-identity",
    populations: TWO,
    held: &[("P1", &[("c", "Cat")]), ("P2", &[("c", "Dog")])],
    listed: &[("P1", &["c"]), ("P2", &["c"])],
    expect: Expect::Conflict,
    ..BASE
};
/// FR-125-AC-13's own records: an `Animal` under `c` in `animals` and a `Dog`
/// under `c` in `dogs`.
const ANIMAL_AND_DOG: Case = Case {
    name: "animal-and-dog",
    populations: &[("animals", &["Animal"]), ("dogs", &["Dog"])],
    held: &[("animals", &[("c", "Animal")]), ("dogs", &[("c", "Dog")])],
    listed: &[("animals", &["c"]), ("dogs", &["c"])],
    expect: Expect::Conflict,
    ..BASE
};
/// `c` is a `Dog` in `P1` and a `Cat` in `P2`: a claim over `Cat` ranges over
/// `P2` alone, so no population overlapping its type disagrees.
const CONFLICT_OUTSIDE_OVER: Case = Case {
    name: "conflict-outside-over",
    populations: &[("P1", &["Dog"]), ("P2", &["Cat"])],
    held: &[("P1", &[("c", "Dog")]), ("P2", &[("c", "Cat")])],
    listed: &[("P1", &["c"]), ("P2", &["c"])],
    over: "Cat",
    expect: Expect::Instances(&["c"]),
    ..BASE
};
/// `CONFLICT` with a third overlapping population that has no universe: the
/// missing universe is reported before the conflicting records.
const CONFLICT_NO_UNIVERSE: Case = Case {
    name: "missing-universe-before-conflict",
    populations: &[("P1", &["Animal"]), ("P2", &["Dog"]), ("P3", &["Cat"])],
    held: &[
        ("P1", &[("c", "Cat")]),
        ("P2", &[("c", "Dog")]),
        ("P3", &[]),
    ],
    expect: Expect::RequiresBound,
    ..CONFLICT
};
const UNADMITTED_KEY: Case = Case {
    name: "unadmitted-key",
    listed: &[("animals", &["u", "a", "v"])],
    expect: Expect::Instances(&["a"]),
    ..BASE
};
const SUBTYPE_ONLY: Case = Case {
    name: "subtype-only",
    populations: &[("dogs", &["Dog"])],
    held: &[("dogs", &[("d", "Dog"), ("e", "Dog")])],
    listed: &[("dogs", &["e", "d"])],
    expect: Expect::Instances(&["e", "d"]),
    ..BASE
};
const CREATED: Case = Case {
    name: "created",
    held: &[("animals", &[("c", "Animal"), ("d", "Animal")])],
    listed: &[("animals", &["c", "d", "z"])],
    make: true,
    expect: Expect::Instances(&["c", "d"]),
    ..BASE
};
const UNADMITTED_ACROSS: Case = Case {
    name: "unadmitted-across-populations",
    populations: TWO,
    held: &[("P1", &[("d", "Animal")]), ("P2", &[("a", "Dog")])],
    listed: &[("P1", &["d", "u"]), ("P2", &["u", "a"])],
    expect: Expect::Instances(&["d", "a"]),
    ..BASE
};
const TWO_POPULATIONS: Case = Case {
    name: "two-populations",
    populations: TWO,
    held: &[
        ("P1", &[("d", "Animal"), ("c", "Dog")]),
        ("P2", &[("c", "Dog"), ("a", "Dog")]),
    ],
    listed: &[("P1", &["d", "c"]), ("P2", &["c", "a"])],
    expect: Expect::Instances(&["d", "c", "a"]),
    ..BASE
};

const fn single(case: Case) -> Case {
    Case {
        single_type: true,
        ..case
    }
}

/// Two populations of the one object type, listing `c` in both.
const TIMED_TWO_POPULATIONS: Case = single(Case {
    populations: &[("P1", &["Animal"]), ("P2", &["Animal"])],
    held: &[
        ("P1", &[("d", "Animal"), ("c", "Animal")]),
        ("P2", &[("c", "Animal"), ("a", "Animal")]),
    ],
    ..TWO_POPULATIONS
});

/// Every case with at least one instance.
const INSTANCES: &[Case] = &[
    UNADMITTED_KEY,
    SUBTYPE_ONLY,
    CREATED,
    UNADMITTED_ACROSS,
    TWO_POPULATIONS,
];
/// Every case with none, by the cause FR-125's order reports.
const CAUSES: &[Case] = &[
    EMPTY_UNIVERSE,
    ONLY_UNADMITTED,
    ORPHAN,
    NO_INITIAL,
    EMPTY_UNIVERSE_NO_INITIAL,
    ORPHAN_NO_INITIAL,
    NO_UNIVERSE,
    CONFLICT,
];

/// The cases a single-object-type model can state, for the timed routes.
const TIMED_INSTANCES: &[Case] = &[single(UNADMITTED_KEY), single(CREATED)];
const TIMED_NO_INSTANCE: &[Case] = &[single(EMPTY_UNIVERSE), single(ONLY_UNADMITTED)];
const TIMED_EARLIER_CAUSES: &[Case] = &[
    single(NO_INITIAL),
    single(EMPTY_UNIVERSE_NO_INITIAL),
    single(NO_UNIVERSE),
];

fn operation(name: &str, creates: &[String]) -> Json {
    let identity = ident(&format!("Animal/{name}"));
    json!({
        "identity": identity, "name": name, "params": [], "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {"modifies": [], "creates": creates, "deletes": []},
    })
}

impl Case {
    fn instances(&self) -> &'static [&'static str] {
        match self.expect {
            Expect::Instances(instances) => instances,
            _ => &[],
        }
    }

    /// The case's populations, and the `actors` population a protocol's
    /// roles range over.
    fn populations(&self) -> Vec<(&str, &[&str])> {
        let mut populations = self.populations.to_vec();
        if !self.single_type {
            populations.push(("actors", &["Other"]));
        }
        populations
    }

    fn held(&self) -> Vec<Held<'static>> {
        let mut held = self.held.to_vec();
        if !self.single_type {
            held.push(("actors", &[("p", "Other")]));
        }
        held
    }

    fn listed(&self) -> Vec<(&str, &[&str])> {
        let mut listed = self.listed.to_vec();
        if !self.single_type {
            listed.push(("actors", &["p"]));
        }
        listed
    }

    fn model(&self) -> Vec<u8> {
        let mut model: Json = serde_json::from_slice(&document(&self.populations())).expect("JSON");
        let types = model["types"].as_array_mut().expect("types");
        if self.single_type {
            types.retain(|ty| {
                ty["kind"]["name"] != "object_type" || ty["identity"] == json!(ident("Animal"))
            });
        }
        for ty in types {
            if ty["identity"] == json!(ident("Animal")) {
                ty["fields"].as_array_mut().expect("fields").truncate(1);
                let mut operations = vec![operation("idle", &[])];
                if self.make {
                    operations.push(operation("make", &[ident("Animal")]));
                }
                ty["operations"] = Json::Array(operations);
            }
        }
        model.to_string().into_bytes()
    }

    fn age(&self, key: &str) -> usize {
        self.instances()
            .iter()
            .position(|instance| *instance == key)
            .map_or(1, |at| at + 1)
    }

    fn snapshot(&self, name: &str, held: &[Held<'_>]) -> Vec<u8> {
        let built = world(&self.populations(), held);
        let bytes = built
            .documents
            .snapshots
            .values()
            .next()
            .expect("one snapshot");
        let mut snapshot: Json = serde_json::from_slice(bytes).expect("JSON");
        snapshot["identity"]["identity"] = json!(name);
        for population in snapshot["populations"].as_array_mut().expect("populations") {
            for object in population["objects"].as_array_mut().expect("objects") {
                if object["fields"].get("age").is_some() {
                    let age = self.age(object["key"].as_str().expect("a key"));
                    object["fields"] = json!({"age": {"integer": age.to_string()}});
                }
            }
        }
        snapshot.to_string().into_bytes()
    }

    fn universe_snapshot(&self) -> Vec<u8> {
        let objects: Vec<(&str, Vec<(&str, &str)>)> = self
            .listed()
            .into_iter()
            .map(|(population, keys)| {
                let member = self
                    .populations()
                    .into_iter()
                    .find(|(name, _)| *name == population)
                    .expect("a declared population")
                    .1[0];
                (population, keys.iter().map(|key| (*key, member)).collect())
            })
            .collect();
        let held: Vec<Held<'_>> = objects
            .iter()
            .map(|(population, objects)| (*population, objects.as_slice()))
            .collect();
        self.snapshot("u0", &held)
    }

    /// `native-analyze/1` over `unit` with this case's subject.
    fn analyze(&self, unit: &str, items: Vec<Json>) -> Run {
        self.analyze_from(Subject::Program, unit, items)
    }

    /// [`Self::analyze`], with the unit given as `from` says.
    fn analyze_from(&self, from: Subject, unit: &str, items: Vec<Json>) -> Run {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let initial = if self.initial {
            json!([{"authority": "test", "identity": "s0"}])
        } else {
            json!([])
        };
        let ws = Workspace::new(&format!(
            "object-sets-{}",
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let program = request_over(
            &ws,
            unit,
            &self.model(),
            &[self.snapshot("s0", &self.held()), self.universe_snapshot()],
            json!({"invocation": crate::analyze_cli_support::function_invocation(), "items": items, "subject": {
                "initial_states": initial,
                "universes": [{"authority": "test", "identity": "u0"}],
                "proof_bounds": []}}),
        );
        match from {
            Subject::Program => analyze(&program),
            Subject::Package => {
                let document: Json =
                    serde_json::from_slice(&std::fs::read(&program).expect("the request"))
                        .expect("request JSON");
                let (selected, _) = package_selection(&ws, &document["request"]);
                let selected = json!({"format": "native-analyze/1", "request": selected});
                analyze(&ws.write("analyze-package.json", selected.to_string().as_bytes()))
            }
        }
    }

    /// The probes of this case: one per bound `0..=n` over a non-empty set,
    /// one that reads no field otherwise.
    fn probes(&self) -> Vec<(usize, String)> {
        let n = self.instances().len();
        if n == 0 {
            return vec![(0, "true".to_owned())];
        }
        (0..=n).map(|i| (i, format!("x.age <= {i}"))).collect()
    }
}

/// What a request names its unit by.
#[derive(Clone, Copy)]
enum Subject {
    Program,
    Package,
}

#[derive(Clone, Copy, Debug)]
enum Route {
    Temporal,
    Liveness,
    /// Liveness probed with the refuted claims only.
    LivenessOrder,
    StateGraph,
    SingleExistential,
    ForallForall,
    ForallExists,
    Zone,
    Digital,
    TimedStateGraph,
}

impl Route {
    fn claim(self, name: &str, over: &str, p: &str) -> String {
        match self {
            Self::Temporal => format!(
                "temporal {name} using t0 over (x: M::{over}) clock \"model-steps\" on origin {{ always holds({p}) }}\n"
            ),
            Self::Liveness | Self::LivenessOrder => format!(
                "temporal {name} using t0 over (x: M::{over}) clock \"model-steps\" on origin {{ eventually holds({p}) }}\n"
            ),
            Self::StateGraph | Self::TimedStateGraph => {
                format!("possible {name} using v over (x: M::{over}) {{ {p} }}\n")
            }
            Self::SingleExistential => format!(
                "hyper {name} using t0 over behaviours (x: M::{over}) exists trace a of M {{ always holds(({p}) @ a) }}\n"
            ),
            Self::ForallForall => format!(
                "hyper {name} using t0 over behaviours (x: M::{over}) forall trace a of M forall trace b of M {{ always holds(({p}) @ a) }}\n"
            ),
            Self::ForallExists => format!(
                "hyper {name} using t0 over behaviours (x: M::{over}) forall trace a of M exists trace b of M {{ always holds(({p}) @ b) }}\n"
            ),
            Self::Zone | Self::Digital => format!(
                "temporal {name} using tt over (x: M::{over}) clock \"model-time\" on origin {{ always holds({p}) }}\n"
            ),
        }
    }

    fn unit(self, claims: &str) -> String {
        let terminal = "terminal Done using v on M when { true };\n";
        match self {
            Self::Zone | Self::Digital | Self::TimedStateGraph => unit_text(
                PACKAGE,
                "profile tt = \"filament.temporal.timed/v1\";\n",
                &format!("{DENSE}{terminal}{claims}"),
            ),
            _ => unit_text_with_profiles(PACKAGE, "", &format!("{terminal}{claims}")),
        }
    }

    fn item(self, name: &str) -> Json {
        match self {
            Self::Digital => json!({"claim": name, "options": {"method": "digital-clocks"}}),
            _ => json!({"claim": name}),
        }
    }
}

/// The key the reported binding names, in whichever form the route writes it.
fn binding(item: &Json) -> Option<String> {
    let cx = &item["counterexample"];
    // Graph evidence and `over_binding` spell the identity as hex (FSpec FR-181).
    let typed = [
        &cx["over_binding"]["identity"],
        &item["record"]["instance"]["key"]["identity"],
        &item["instance"]["key"]["identity"],
        &cx["instance"]["key"]["identity"],
    ]
    .into_iter()
    .find_map(Json::as_str);
    if let Some(hex) = typed {
        let bytes = (0..hex.len())
            .step_by(2)
            .map(|at| u8::from_str_radix(hex.get(at..at + 2)?, 16).ok())
            .collect::<Option<Vec<_>>>()?;
        return String::from_utf8(bytes).ok();
    }
    [
        &cx["instance"][0]["key"]["value"],
        &cx["instance"]["identity"],
    ]
    .into_iter()
    .find_map(Json::as_str)
    .map(str::to_owned)
}

/// The FR-181-AC-21 identity of an object key: the lowercase hex of its
/// UTF-8 bytes, written once.
fn identity_hex(key: &str) -> String {
    key.bytes().map(|b| format!("{b:02x}")).collect()
}

fn short(value: &Json) -> String {
    value.to_string().chars().take(300).collect()
}

/// The `conflicting-identity` diagnostic naming `c`, at the request or at
/// each item.
fn is_conflict(diagnostic: &Json) -> bool {
    diagnostic["code"] == "invalid_runtime_input" && diagnostic["cause"] == "conflicting-identity"
}

/// What is wrong with `item` against a cause or a probe's verdict.
fn judge(case: &Case, i: usize, document: &Json, at: usize) -> Option<String> {
    let item = &document["items"][at];
    let record = &item["record"];
    let right = match case.expect {
        Expect::Instances(instances) => match instances.get(i) {
            Some(key) => record["result"] == "refuted" && binding(item).as_deref() == Some(*key),
            None => record["result"] == "proved",
        },
        Expect::NoInstance => {
            record["result"] == "inconclusive" && record["cause"]["kind"] == "no-instance"
        }
        Expect::NoInitialState => {
            record["result"] == "inconclusive" && record["cause"]["kind"] == "no-initial-state"
        }
        // FR-281 "RequiresBound".
        Expect::RequiresBound => {
            record["result"] == "unsupported"
                && record["diagnostic"]["code"] == "unsupported_projection"
                && record["diagnostic"]["cause"] == "unbounded-extent"
        }
        Expect::Conflict => {
            is_conflict(&document["diagnostics"][0]) || is_conflict(&record["diagnostic"])
        }
    };
    if right {
        return None;
    }
    let seen = if item.is_null() {
        short(&document["diagnostics"])
    } else {
        format!("{} binding={:?}", short(record), binding(item))
    };
    Some(format!(
        "{} probe {i}: expected {:?}, got {seen}",
        case.name, case.expect
    ))
}

fn assert_clean(wrong: Vec<String>) {
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

fn check_route(route: Route, cases: &[Case]) {
    assert_clean(route_findings(Subject::Program, route, cases));
}

/// What is wrong with `route` over `cases`, the unit given as `from` says.
fn route_findings(from: Subject, route: Route, cases: &[Case]) -> Vec<String> {
    let mut wrong = Vec::new();
    for case in cases {
        let mut probes = case.probes();
        if case.instances().is_empty() {
            // A hyper body names its trace, and `Orphan` has no field.
            if matches!(
                route,
                Route::SingleExistential | Route::ForallForall | Route::ForallExists
            ) {
                probes = vec![(0, "x = x".to_owned())];
            }
        } else if matches!(route, Route::LivenessOrder) {
            // The proved probe is `liveness_ranges_over_the_admitted_keys`.
            probes.pop();
        }
        let claims: String = probes
            .iter()
            .map(|(i, p)| route.claim(&format!("C{i}"), case.over, p))
            .collect();
        let items = probes
            .iter()
            .map(|(i, _)| route.item(&format!("C{i}")))
            .collect();
        let document = case
            .analyze_from(from, &route.unit(&claims), items)
            .document();
        wrong.extend(
            probes
                .iter()
                .enumerate()
                .filter_map(|(at, (i, _))| judge(case, *i, &document, at))
                .map(|finding| format!("{route:?} {finding}")),
        );
    }
    wrong
}

#[derive(Clone, Copy)]
enum Probabilistic {
    Exact,
    Statistical,
}

/// The probabilistic routes list every binding they decided: the exact
/// route in its basis, the statistical one in its tests.
fn check_probabilistic(route: Probabilistic, cases: &[Case]) {
    assert_clean(probabilistic_findings(Subject::Program, route, cases));
}

/// What is wrong with `route` over `cases`, the unit given as `from` says.
fn probabilistic_findings(from: Subject, route: Probabilistic, cases: &[Case]) -> Vec<String> {
    let mut wrong = Vec::new();
    for case in cases {
        let n = case.instances().len();
        let over = case.over;
        let p = if n == 0 {
            "true".to_owned()
        } else {
            format!("x.age <= {n}")
        };
        let (unit, item) = match route {
            Probabilistic::Exact => (
                unit_text_with_profiles(
                    PACKAGE,
                    "",
                    &format!(
                        "terminal Done using v on M when {{ true }};\nprobabilistic C0 using t0 on M over (x: M::{over}) under every scheduler on origin {{ probability >= 0.5 [ eventually holds({p}) ] }}\n"
                    ),
                ),
                json!({"claim": "C0", "probabilistic": {"evidence": "exact"}}),
            ),
            Probabilistic::Statistical => {
                let make = if case.make {
                    " weight Animal::make = 1;"
                } else {
                    ""
                };
                (
                    unit_text_with_profiles(
                        PACKAGE,
                        "profile ev = \"filament.temporal.event-position.false-extension/v1\";\n",
                        &format!(
                            "terminal Done using v on M when {{ true }};\nworkload Even on M {{ weight Animal::idle = 1;{make} }}\nprobabilistic C0 using ev on M over (x: M::{over}) under Even on origin with alpha 0.1, beta 0.1, indifference 0.05 {{ probability >= 0.9 [ eventually[0,1] holds({p}) ] }}\n"
                        ),
                    ),
                    json!({"claim": "C0", "probabilistic": {"evidence": "statistical", "seed": "7"}}),
                )
            }
        };
        let document = case.analyze_from(from, &unit, vec![item]).document();
        let Expect::Instances(expected) = case.expect else {
            wrong.extend(judge(case, 0, &document, 0));
            continue;
        };
        // FR-181-AC-21: an identity is the hex of the key's UTF-8 bytes.
        let expected: Vec<String> = expected.iter().map(|key| identity_hex(key)).collect();
        let item = &document["items"][0];
        let entries = match route {
            Probabilistic::Exact => &item["record"]["basis"]["entries"],
            Probabilistic::Statistical => &item["verdict"]["provenance"]["tests"],
        };
        let listed: Vec<&str> = entries
            .as_array()
            .map(Vec::as_slice)
            .unwrap_or_default()
            .iter()
            .filter_map(|entry| {
                entry["binding"]["identity"]
                    .as_str()
                    .or_else(|| entry["binding"]["key"]["identity"].as_str())
            })
            .collect();
        if listed != expected {
            wrong.push(format!(
                "{}: expected {expected:?}, listed {listed:?}, item {} {}",
                case.name,
                short(item),
                short(&document["diagnostics"])
            ));
        }
    }
    wrong
}

/// Global protocol conformance over a protocol whose first send admits a
/// message only while the bound object's age passes the probe, so the
/// blocked key is read from the counterexample (FR-896 "The objects checked
/// over every behaviour"). A `check` condition cannot be used: FR-218
/// "Constructs" refuses one that reads model state.
fn check_conformance(cases: &[Case]) {
    let mut wrong = Vec::new();
    for case in cases {
        let over = case.over;
        for (i, p) in case.probes() {
            let p = p.replace("x.", "k.");
            let unit = unit_text_with_profiles(
                PACKAGE,
                "profile pp = \"filament.protocol.finite-global/v1\";\n",
                &format!(
                    "record Ack {{ ok: Boolean; }}\n\
                     protocol Flow using pp over (k: M::{over}) on origin {{\n\
                     role Buyer on M::Other;\nrole Seller on M::Other;\n\
                     channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
                     run sequence Main {{\n\
                     send Placed via Order as (placed: Ack) {{ {p} }};\n\
                     receive Got via Order of Placed as (got: Ack) {{ true }};\n\
                     }}\n\
                     finish Done2 as (zz: Boolean) {{ true }};\n}}\n"
                ),
            );
            let item = json!({"claim": "Flow", "kind": "global-conformance"});
            let document = case.analyze(&unit, vec![item]).document();
            if matches!(case.expect, Expect::Instances(_)) {
                let item = &document["items"][0];
                let result = &item["record"]["result"];
                let right = match case.instances().get(i) {
                    // The counterexample's protocol subject
                    // names the blocked key.
                    Some(key) => {
                        let hex = identity_hex(key);
                        result == "refuted"
                            && item["counterexample"]
                                .to_string()
                                .contains(&format!("\"identity\":\"{hex}\""))
                    }
                    None => result == "proved",
                };
                if !right {
                    wrong.push(format!(
                        "{} probe {i}: {} {}",
                        case.name,
                        short(item),
                        short(&document["diagnostics"])
                    ));
                }
            } else {
                wrong.extend(judge(case, i, &document, 0));
            }
        }
    }
    assert_clean(wrong);
}

/// A checked package of `body` with the case's model, snapshots and
/// universes, for the routes and checkers driven as a library.
struct Library {
    world: World,
    package: CheckedPackage,
    universes: Vec<(String, Vec<String>)>,
}

impl Case {
    fn library(&self, body: &str) -> Library {
        let document = self.model();
        let body = format!("terminal Done using v on M when {{ true }};\n{body}");
        let check = |body: &str| {
            CheckedPackage::link(
                declarations_in(PACKAGE, &document, body)
                    .check(
                        CheckMode::Linked,
                        CheckingLimits::default(),
                        &fsl_eval::value::S6aRewardEvaluator,
                    )
                    .unwrap_or_else(|refusals| panic!("{body}: the unit checks: {refusals:?}")),
            )
        };
        let package = check(&body);
        let bytes = self.snapshot("s0", &self.held());
        let initial = self.initial.then(|| DocumentRef {
            authority: "test".to_owned(),
            identity: "s0".to_owned(),
        });
        let world = World {
            documents: ModelDocuments {
                document: document.clone(),
                packages: fsl_model_intake::package_input(
                    [document.as_slice()],
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("a package input"),
                snapshots: BTreeMap::from([(
                    document_reference(&bytes).expect("a document names itself"),
                    bytes,
                )]),
            },
            initial: initial.into_iter().collect(),
            package: std::sync::Arc::new(check("")),
            extra: InstanceExtra,
        };
        Library {
            world,
            package,
            universes: self
                .listed()
                .into_iter()
                .map(|(population, keys)| {
                    (
                        population.to_owned(),
                        keys.iter().map(|key| (*key).to_owned()).collect(),
                    )
                })
                .collect(),
        }
    }
}

impl Library {
    fn universes(&self) -> Vec<PopulationUniverse> {
        self.universes
            .iter()
            .flat_map(|(population, keys)| {
                let keys: Vec<&str> = keys.iter().map(String::as_str).collect();
                universes(&[(population.as_str(), keys.as_slice())])
            })
            .collect()
    }

    fn subject(&self) -> ModelSubject<'_> {
        self.world.subject(&self.package, self.universes())
    }

    fn state_graph<'a>(&'a self, claim: &'a CheckedStateGraphClaim) -> StateGraphRequest<'a> {
        StateGraphRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            subject: self.subject(),
            temporal_clock_selections: Vec::new(),
            items: vec![StateGraphItem::new(claim)],
            reductions: Default::default(),
            deadlock_freedom: false,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            workers: 1,
            retained: None,
            seed: None,
        }
    }
}

/// Whether a library refusal, or an outcome, spells the case's cause.
fn spells(expect: Expect, seen: &str) -> bool {
    match expect {
        Expect::Instances(_) => false,
        Expect::NoInstance => seen.contains("NoInstance"),
        Expect::NoInitialState => seen.contains("NoInitialState"),
        Expect::Conflict => seen.contains("conflicting-identity"),
        Expect::RequiresBound => seen.contains("RequiresBound"),
    }
}

/// The records of the conflicting cases with `c` typed once, so that the
/// subject admits and the letters a checker request carries can be built.
const ONE_TYPE_HELD: &[Held<'static>] = &[("P1", &[("c", "Dog")]), ("P2", &[("c", "Dog")])];

impl Case {
    fn admitting(&self) -> Case {
        let mut admitting = *self;
        if matches!(self.expect, Expect::Conflict) {
            admitting.held = ONE_TYPE_HELD;
        }
        if self.name == CONFLICT_NO_UNIVERSE.name {
            admitting.held = &[
                ("P1", &[("c", "Dog")]),
                ("P2", &[("c", "Dog")]),
                ("P3", &[]),
            ];
            admitting.listed = &[("P1", &["c"]), ("P2", &["c"]), ("P3", &[])];
        }
        if self.listed.is_empty() {
            admitting.listed = BASE.listed;
        }
        admitting
    }

    /// The temporal clause `formula holds(p)` over this case, as a library.
    fn clause(&self, formula: &str, p: &str) -> Library {
        let over = self.over;
        self.library(&format!(
            "temporal C using t0 over (x: M::{over}) clock \"model-steps\" on origin {{ {formula} holds({p}) }}\n"
        ))
    }
}

/// EN-1 over `subject`, and the core's check of `offered`: of the component
/// checker for a liveness formula, of the closure checker otherwise. With
/// nothing offered the checker gets the empty certificate of its kind.
fn prove_and_check(
    subject: &Library,
    letters_from: &Library,
    liveness: bool,
    offered: Option<&ProofCertificate>,
) -> (Result<ModelCheckOutcome, ModelCheckRefusal>, String) {
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let node = &letters_from.package.checked().temporal_clauses()[0];
    let system =
        ModelSystem::new(letters_from.subject().simulation, &mut exec).expect("the letters admit");
    let letters = system
        .clause_letters(node, &exec)
        .expect("an unguarded clause");
    let item = || ModelCheckItem::Clause {
        clause: node.clause(),
        letters: &letters,
    };
    let limits = ModelCheckLimits::default();
    let outcome = check_model(
        ModelCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: subject.subject(),
            item: item(),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut exec,
    );
    let claim = fsl_replay::node_occurrence(node);
    let request = fsl_replay::CertificateRequest {
        subject: fsl_analyze::analyze::checked_model_subject(&subject.subject(), &exec)
            .expect("bounded subject projection")
            .expect("the certificate request names its subject's package"),
        package_provision: Ok(None),
        temporal_clock_selections: &[],
        item: fsl_analyze::model_check::ModelCheckRequest::check_item(&item(), Some(&claim))
            .expect("the certificate names the clause"),
        smt_encoding: Default::default(),
    };
    let request = crate::model_intake_support::with_model_certificate_provision(
        request,
        &subject.package,
        &[],
    );
    let checked = match offered {
        Some(ProofCertificate::Component(proof)) => {
            check_components(&request, proof, &limits, &mut exec)
        }
        Some(ProofCertificate::Closure(proof)) => {
            check_closure(&request, proof, &limits, &mut exec)
        }
        None if liveness => check_components(
            &request,
            &ComponentCertificate {
                closure: ClosureCertificate { states: Vec::new() },
                components: Vec::new(),
            },
            &limits,
            &mut exec,
        ),
        None => check_closure(
            &request,
            &ClosureCertificate { states: Vec::new() },
            &limits,
            &mut exec,
        ),
    };
    (outcome, format!("{checked:?}"))
}

/// Over a case with no instance, both the engine and the checker spell why.
fn check_certificate_causes(formula: &str, cases: &[Case]) {
    let liveness = formula != "always";
    let mut wrong = Vec::new();
    for case in cases {
        let subject = case.clause(formula, "true");
        let control = case.admitting().clause(formula, "true");
        let (engine, checked) = prove_and_check(&subject, &control, liveness, None);
        let engine = format!("{engine:?}");
        if !(spells(case.expect, &engine) && spells(case.expect, &checked)) {
            wrong.push(format!(
                "{}: engine {} checker {}",
                case.name,
                engine.chars().take(200).collect::<String>(),
                checked.chars().take(200).collect::<String>()
            ));
        }
    }
    assert_clean(wrong);
}

/// Over a case with instances: the claim every instance meets is proved with
/// a certificate the checker accepts; each claim the `i`-th instance is the
/// first to break is refuted at it, and the checker does not accept that
/// certificate for a claim the `i`-th instance alone breaks.
fn check_certificate_instances(formula: &str, cases: &[Case]) {
    let liveness = formula != "always";
    let mut wrong = Vec::new();
    for case in cases {
        let instances = case.instances();
        let all = case.clause(formula, &format!("x.age <= {}", instances.len()));
        let (outcome, _) = prove_and_check(&all, &all, liveness, None);
        let Ok(ModelCheckOutcome::Holds { certificate, .. }) = outcome else {
            wrong.push(format!("{}: not proved: {outcome:?}", case.name));
            continue;
        };
        let (_, checked) = prove_and_check(&all, &all, liveness, Some(&certificate));
        if checked != "Ok(Accepted)" {
            wrong.push(format!("{}: checker {checked}", case.name));
        }
        for (i, key) in instances.iter().enumerate() {
            let ordered = case.clause(formula, &format!("x.age <= {i}"));
            let (outcome, _) = prove_and_check(&ordered, &ordered, liveness, None);
            // A claim only the `i`-th instance breaks, so a checker that does
            // not read it accepts.
            let only = case.clause(formula, &format!("x.age != {}", i + 1));
            let (_, checked) = prove_and_check(&only, &only, liveness, Some(&certificate));
            let bound = match &outcome {
                Ok(ModelCheckOutcome::Violated { counterexample, .. }) => counterexample
                    .over_binding
                    .as_ref()
                    .map(|binding| binding.key.as_str()),
                _ => None,
            };
            if bound != Some(*key) {
                wrong.push(format!("{} probe {i}: bound {bound:?}", case.name));
            }
            if checked == "Ok(Accepted)" {
                wrong.push(format!("{} probe {i}: the checker accepted", case.name));
            }
        }
    }
    assert_clean(wrong);
}

/// The state-graph engine as a library lists each instance, and the core
/// checks the certificate of each.
/// The reference the engine writes for the instance `a`, which a checker
/// request over a case with no instance names.
fn a_reference() -> ObjectReference {
    let library = BASE.library("possible C using v over (x: M::Animal) { true }\n");
    let mut run = check_state_graph(
        library.state_graph(&library.package.checked().state_graph_claims()[0]),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the base case runs");
    run.items[0][0].over.take().expect("a bound instance")
}

fn check_state_graph_library(cases: &[Case]) {
    let mut wrong = Vec::new();
    for case in cases {
        let n = case.instances().len();
        let over = case.over;
        let p = if n == 0 {
            "true".to_owned()
        } else {
            format!("x.age <= {n}")
        };
        let library = case.library(&format!(
            "possible C using v over (x: M::{over}) {{ {p} }}\n"
        ));
        let claim = &library.package.checked().state_graph_claims()[0];
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let run = check_state_graph(library.state_graph(claim), &mut exec);
        if !matches!(case.expect, Expect::Instances(_)) {
            let checked = fsl_replay::check_state_graph(
                &StateGraphCertificateRequest {
                    subject: fsl_analyze::analyze::checked_model_subject(&library.subject(), &exec)
                        .expect("bounded subject projection")
                        .expect("the subject names its package"),
                    claim,
                    over: Some(a_reference()),
                },
                &StateGraphCertificate {
                    closure: Vec::new(),
                    ranks: Vec::new(),
                    counts: Vec::new(),
                },
                &ModelCheckLimits::default(),
                &mut exec,
            );
            let checked = format!("{checked:?}");
            if !spells(case.expect, &checked) {
                wrong.push(format!("{} checker: {checked}", case.name));
            }
        }
        let run = match run {
            Ok(run) => run,
            Err(refusal) => {
                let seen = format!("{refusal:?}");
                if !spells(case.expect, &seen) {
                    wrong.push(format!("{}: {seen}", case.name));
                }
                continue;
            }
        };
        let instances = &run.items[0];
        let Expect::Instances(expected) = case.expect else {
            let seen = format!(
                "{:?}",
                instances.iter().map(|i| &i.outcome).collect::<Vec<_>>()
            );
            if instances.len() != 1 || !spells(case.expect, &seen) {
                wrong.push(format!("{}: {seen}", case.name));
            }
            continue;
        };
        let listed: Vec<&str> = instances
            .iter()
            .filter_map(|instance| instance.over.as_ref())
            .map(|reference| reference.object().as_str())
            .collect();
        if listed != expected {
            wrong.push(format!("{}: listed {listed:?}", case.name));
        }
        for instance in instances {
            let StateGraphOutcome::Witnessed { certificate, .. } = &instance.outcome else {
                wrong.push(format!("{}: {:?}", case.name, instance.outcome));
                continue;
            };
            let checked = fsl_replay::check_state_graph(
                &StateGraphCertificateRequest {
                    subject: fsl_analyze::analyze::checked_model_subject(&library.subject(), &exec)
                        .expect("bounded subject projection")
                        .expect("the subject names its package"),
                    claim,
                    over: instance.over.as_ref().map(|reference| {
                        let universe = filament_exact::UniverseId::construct(
                            reference.universe().root_type().clone(),
                            exec.bounds(),
                            exec.builder(),
                        )
                        .expect("the bounded instance universe copies");
                        let object_type = reference
                            .object_type()
                            .checked_copy(exec.bounds(), exec.builder())
                            .expect("the bounded instance type copies");
                        let object = filament_exact::ObjectId::construct(
                            reference.object().as_str().to_owned(),
                            exec.bounds(),
                            exec.builder(),
                        )
                        .expect("the bounded instance identity copies");
                        ObjectReference::construct(
                            universe,
                            object_type,
                            object,
                            exec.bounds(),
                            exec.builder(),
                        )
                        .expect("the bounded instance reference copies")
                    }),
                },
                certificate,
                &ModelCheckLimits::default(),
                &mut exec,
            );
            let checked = format!("{checked:?}");
            if checked != "Ok(Accepted)" {
                wrong.push(format!("{}: checker {checked}", case.name));
            }
        }
    }
    assert_clean(wrong);
}

/// FR-1012 plan policies: one monitor per admitted key, and a plan keeps the
/// policy only when every monitor accepts it. Probe `i` is broken by the
/// `i`-th instance alone, so a monitor missing for it leaves the search
/// optimal; the last probe is broken by no instance.
fn check_plan_policies(cases: &[Case]) {
    let mut wrong = Vec::new();
    for case in cases {
        let n = case.instances().len();
        for i in 0..=n {
            let (p, wanted) = if i < n {
                (format!("x.age != {}", i + 1), PlanStatus::Infeasible)
            } else {
                ("x.age != 0".to_owned(), PlanStatus::Optimal)
            };
            let over = case.over;
            let library = case.library(&format!(
                "type Lengths = Int[0,1];\n\
                 synthesis Reach using t0 grammar M::Animal domain Lengths satisfies {{ true }};\n\
                 temporal C using t0 over (x: M::{over}) clock \"model-steps\" on origin {{ always holds({p}) }}\n"
            ));
            let seen = (|| {
                let root = crate::route::TestRoot::new();
                let mut exec = root.exec();
                let system = ModelSystem::new(library.subject().simulation, &mut exec)
                    .map_err(|failure| format!("{failure:?}"))?;
                let node = &library.package.checked().temporal_clauses()[0];
                let synthesis = &library.package.checker_record().syntheses()[0];
                let mut rules = CheckedPlanReader::new(
                    &library.package,
                    synthesis,
                    &system,
                    vec![node],
                    &mut exec,
                )
                .map_err(|error| format!("{error:?}"))?;
                let mut checker = AcceptCertificate;
                search(
                    &system,
                    &mut rules,
                    &mut checker,
                    PlanSearchRequest {
                        lengths: PlanLengths::new(0, 1).expect("ordered"),
                        limits: PlanSearchLimits::default(),
                        cancel: root.bounds().cancel(),
                        fault: None,
                    },
                    &mut exec,
                )
                .map(|result| result.status)
                .map_err(|error| format!("{error:?}"))
            })();
            if seen != Ok(wanted) {
                wrong.push(format!(
                    "{} probe {i}: expected {wanted:?}, got {seen:?}",
                    case.name
                ));
            }
        }
    }
    assert_clean(wrong);
}

/// The SMT temporal encoder: each case with the refusal FR-315's ordered
/// table gives it, or `None` where it writes a script. No solver is run, so
/// the instance list itself is not read back.
fn check_smt_temporal(cases: &[(Case, Option<&str>)]) {
    let mut wrong = Vec::new();
    for (case, refusal) in cases {
        let over = case.over;
        let p = if case.instances().is_empty() {
            "true"
        } else {
            "x.age <= 9"
        };
        let library = case.library(&format!(
            "temporal C using t0 over (x: M::{over}) clock \"model-steps\" on origin {{ always holds({p}) }}\n"
        ));
        let encoded = encode_temporal_smt_query(
            &library.subject(),
            library.package.checked().temporal_clauses()[0].clause(),
            SmtQueryKind::InductionBase { depth: 1 },
            &SmtEncodingLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        );
        let seen = format!("{:?}", encoded.map(|script| script.len()));
        let right = match refusal {
            Some(name) => seen.starts_with("Err(") && seen.contains(name),
            None => seen.starts_with("Ok("),
        };
        if !right {
            wrong.push(format!("{}: expected {refusal:?}, got {seen}", case.name));
        }
    }
    assert_clean(wrong);
}

impl Case {
    /// A two-universal clause over this case, and its listed keys.
    fn hyper(&self) -> (Library, Vec<&'static str>) {
        let p = if self.instances().is_empty() {
            "x = x"
        } else {
            "x.age <= 9"
        };
        let library = self.library(&Route::ForallForall.claim("C", self.over, p));
        let mut keys: Vec<&str> = self
            .listed
            .iter()
            .flat_map(|(_, keys)| keys.iter().copied())
            .collect();
        keys.sort_unstable();
        keys.dedup();
        (library, keys)
    }
}

impl Library {
    /// The SMT hyper encoder's answer for the instance `key`.
    fn encode_hyper(&self, key: &str) -> String {
        // One subject for the one model alias, `M`.
        let subjects = vec![self.subject()];
        let root = crate::route::TestRoot::new();
        let encoded = encode_hyper_query(
            HyperQueryRequest {
                clause: &self.package.checked().hyper_clauses()[0],
                subjects: &subjects,
                instance: &[("x".to_owned(), key.to_owned())],
                bounds: root.bounds(),
                encoding: SmtEncodingLimits::default(),
            },
            SmtQueryKind::InductionBase { depth: 1 },
        );
        format!("{:?}", encoded.map(|query| query.script.len()))
    }
}

/// The SMT hyper encoder takes each admitted key as an instance. FR-315's
/// `object-lifecycle` row then refuses a universe holding an object that no
/// initial state holds, and the `constant-name` row two objects under one
/// key.
fn check_hyper_admitted_keys(cases: &[Case]) {
    let mut wrong = Vec::new();
    for case in cases {
        let (library, keys) = case.hyper();
        let all_held = keys.iter().all(|key| case.instances().contains(key));
        for &key in case.instances() {
            let seen = library.encode_hyper(key);
            let right = if case.name == "two-populations" {
                // `c` is held by both populations (the `constant-name` row).
                seen.contains("ConstantName")
            } else if all_held {
                seen.starts_with("Ok(")
            } else {
                seen.contains("ObjectLifecycle")
            };
            if !right {
                wrong.push(format!("{} smt key {key}: {seen}", case.name));
            }
        }
    }
    assert_clean(wrong);
}

/// A key that is not an instance is `instance-binding`, which precedes the
/// ordered table (FR-315-AC-59).
fn check_hyper_excluded_keys(cases: &[Case]) {
    let mut wrong = Vec::new();
    for case in cases {
        let (library, keys) = case.hyper();
        for key in keys
            .into_iter()
            .filter(|key| !case.instances().contains(key))
        {
            let seen = library.encode_hyper(key);
            if !seen.contains("InstanceBinding") {
                wrong.push(format!("{} smt key {key}: {seen}", case.name));
            }
        }
    }
    assert_clean(wrong);
}

impl Library {
    /// The product-closure checker's answer to an empty closure certificate
    /// that names the instance `key`.
    fn check_product(&self, key: &str) -> String {
        let subjects = vec![self.subject()];
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let checked = check_product_closure(
            &ProductClosureRequest {
                subject: fsl_replay::CheckedProductSubject {
                    subjects: subjects
                        .iter()
                        .map(|subject| {
                            fsl_replay::checked_subject(
                                &subject.simulation,
                                subject
                                    .proof_bounds
                                    .iter()
                                    .map(FixtureCheckedCopy::fixture_copy)
                                    .collect(),
                            )
                            .expect("native checked owner")
                        })
                        .collect(),
                    claim: (&self.package.checked().hyper_clauses()[0])
                        .occurrence()
                        .expect("authored claim occurrence")
                        .clone(),
                    position_limit: u64::MAX,
                },
            },
            &ProductClosureCertificate {
                form: HyperForm::Universal,
                instance: vec![("x".to_owned(), key.to_owned())],
                reduction: None,
                closure: ProductClosure::Product(Vec::new()),
                components: Some(Vec::new()),
            },
            &ModelCheckLimits::default(),
            &mut exec,
        );
        format!("{checked:?}")
    }
}

/// A certificate naming a key that is not an instance is refused: for the key,
/// or over an empty `initial` list for that (FR-125 "Instancing").
fn check_product_refuses_non_instances(cases: &[Case]) {
    let mut wrong = Vec::new();
    for case in cases {
        let (library, mut keys) = case.hyper();
        if keys.is_empty() {
            keys.push("a");
        }
        let refusal = if matches!(case.expect, Expect::NoInitialState) {
            "Input(\"no-initial-state\")"
        } else {
            "Input(\"instance-key\")"
        };
        for key in keys
            .into_iter()
            .filter(|key| !case.instances().contains(key))
        {
            let seen = library.check_product(key);
            if !seen.contains(refusal) {
                wrong.push(format!("{} product key {key}: {seen}", case.name));
            }
        }
    }
    assert_clean(wrong);
}

/// A certificate naming an instance gets past the checker's instance checks.
fn check_product_takes_instances(cases: &[Case]) {
    let mut wrong = Vec::new();
    for case in cases {
        let (library, _) = case.hyper();
        for &key in case.instances() {
            let seen = library.check_product(key);
            if seen.starts_with("Err(Input(") {
                wrong.push(format!("{} product key {key}: {seen}", case.name));
            }
        }
    }
    assert_clean(wrong);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10", "FR-125-AC-14")]
#[test]
fn temporal_ranges_over_the_admitted_keys() {
    check_route(Route::Temporal, INSTANCES);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13", "FSpec-FR-361-AC-8")]
#[trace("TC-520", "FSpec-FR-361-AC-14", "FSpec-FR-361-AC-16")]
#[test]
fn temporal_names_why_there_is_no_instance() {
    check_route(Route::Temporal, CAUSES);
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn temporal_names_a_missing_universe_before_a_conflict() {
    check_route(Route::Temporal, &[CONFLICT_NO_UNIVERSE]);
}

// The refuted probes only. No criterion is tagged: that no further instance
// follows is not shown here, but in the row below.
#[trace("TC-520")]
#[test]
fn liveness_binds_the_instances_in_order() {
    check_route(Route::LivenessOrder, INSTANCES);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10", "FR-125-AC-14")]
#[test]
fn liveness_ranges_over_the_admitted_keys() {
    check_route(Route::Liveness, INSTANCES);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13", "FSpec-FR-361-AC-8")]
#[trace("TC-520", "FSpec-FR-361-AC-14", "FSpec-FR-361-AC-16")]
#[test]
fn liveness_names_why_there_is_no_instance() {
    check_route(Route::LivenessOrder, CAUSES);
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn liveness_names_a_missing_universe_before_a_conflict() {
    check_route(Route::LivenessOrder, &[CONFLICT_NO_UNIVERSE]);
}

/// A refuted state-graph item names its instance at top level, the same
/// binding its record holds, and a proved item names none. FR-621-AC-24's
/// disagreeing-replay case is not run here.
#[trace("TC-3219")]
#[test]
fn a_state_graph_item_names_its_instance_beside_the_record() {
    let case = &INSTANCES[0];
    let probes = case.probes();
    let claims: String = probes
        .iter()
        .map(|(i, p)| Route::StateGraph.claim(&format!("C{i}"), case.over, p))
        .collect();
    let items = probes
        .iter()
        .map(|(i, _)| Route::StateGraph.item(&format!("C{i}")))
        .collect();
    let document = case
        .analyze(&Route::StateGraph.unit(&claims), items)
        .document();
    let (mut refuted, mut proved) = (0, 0);
    for at in 0..probes.len() {
        let item = &document["items"][at];
        if item["record"]["result"] == "refuted" {
            refuted += 1;
            assert_eq!(item["instance"]["type"], "instance", "{item}");
            assert_eq!(item["instance"]["parameter"], "x", "{item}");
            assert!(item["instance"]["key"]["identity"].is_string(), "{item}");
            assert_eq!(item["instance"], item["record"]["instance"], "{item}");
        } else {
            proved += 1;
            assert_eq!(item["record"]["result"], "proved", "{item}");
            assert!(item.get("instance").is_none(), "{item}");
        }
    }
    assert!(refuted > 0 && proved > 0, "{document}");
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10", "FR-125-AC-14")]
#[test]
fn state_graph_ranges_over_the_admitted_keys() {
    check_route(Route::StateGraph, INSTANCES);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13", "FSpec-FR-361-AC-8")]
#[trace("TC-520", "FSpec-FR-361-AC-14", "FSpec-FR-361-AC-16")]
#[test]
fn state_graph_names_why_there_is_no_instance() {
    check_route(Route::StateGraph, CAUSES);
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn state_graph_names_a_missing_universe_before_a_conflict() {
    check_route(Route::StateGraph, &[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10", "FR-125-AC-14")]
#[test]
fn state_graph_library_lists_the_instances_its_checker_accepts() {
    check_state_graph_library(INSTANCES);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13")]
#[test]
fn state_graph_library_names_why_there_is_no_instance() {
    check_state_graph_library(CAUSES);
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn state_graph_library_names_a_missing_universe_before_a_conflict() {
    check_state_graph_library(&[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10", "FR-125-AC-14")]
#[test]
fn closure_checker_reads_every_instance() {
    check_certificate_instances("always", INSTANCES);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13")]
#[test]
fn closure_checker_names_why_there_is_no_instance() {
    check_certificate_causes("always", CAUSES);
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn closure_checker_names_a_missing_universe_before_a_conflict() {
    check_certificate_causes("always", &[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10", "FR-125-AC-14")]
#[test]
fn component_checker_reads_every_instance() {
    check_certificate_instances("eventually", INSTANCES);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13")]
#[test]
fn component_checker_names_why_there_is_no_instance() {
    check_certificate_causes("eventually", CAUSES);
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn component_checker_names_a_missing_universe_before_a_conflict() {
    check_certificate_causes("eventually", &[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-172-AC-10")]
#[test]
fn hp5_ranges_over_a_subtype_population() {
    check_route(Route::SingleExistential, &[SUBTYPE_ONLY]);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-125-AC-20")]
#[test]
fn hp5_excludes_unadmitted_keys() {
    check_route(Route::SingleExistential, &[UNADMITTED_KEY, CREATED]);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-172-AC-10")]
#[test]
fn hp5_ranges_over_several_populations() {
    check_route(
        Route::SingleExistential,
        &[UNADMITTED_ACROSS, TWO_POPULATIONS],
    );
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hp5_names_the_causes_before_instancing() {
    check_route(Route::SingleExistential, &[NO_INITIAL, NO_UNIVERSE]);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hp5_reports_an_empty_universe() {
    check_route(
        Route::SingleExistential,
        &[EMPTY_UNIVERSE, EMPTY_UNIVERSE_NO_INITIAL],
    );
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hp5_reports_no_instance_over_unadmitted_keys() {
    check_route(Route::SingleExistential, &[ONLY_UNADMITTED]);
}

#[trace("TC-3219", "FR-172-AC-11")]
#[test]
fn hp5_checks_a_type_no_population_overlaps() {
    check_route(Route::SingleExistential, &[ORPHAN, ORPHAN_NO_INITIAL]);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hp5_refuses_conflicting_identity() {
    check_route(Route::SingleExistential, &[CONFLICT]);
}

#[trace("TC-520", "FR-125-AC-13")]
#[test]
fn hyper_names_a_missing_universe_before_a_conflict() {
    check_route(Route::SingleExistential, &[CONFLICT_NO_UNIVERSE]);
    check_route(Route::ForallForall, &[CONFLICT_NO_UNIVERSE]);
    check_route(Route::ForallExists, &[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-172-AC-10")]
#[test]
fn hyper_ranges_over_a_subtype_population() {
    check_route(Route::ForallForall, &[SUBTYPE_ONLY]);
    check_route(Route::ForallExists, &[SUBTYPE_ONLY]);
}

#[trace("TC-3219", "FR-125-AC-19")]
#[test]
fn hyper_excludes_unadmitted_keys() {
    check_route(Route::ForallForall, &[UNADMITTED_KEY]);
    check_route(Route::ForallExists, &[UNADMITTED_KEY]);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-172-AC-10")]
#[test]
fn hyper_ranges_over_several_populations() {
    check_route(Route::ForallForall, &[UNADMITTED_ACROSS, TWO_POPULATIONS]);
    check_route(Route::ForallExists, &[UNADMITTED_ACROSS, TWO_POPULATIONS]);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hyper_names_the_causes_before_instancing() {
    let cases = &[
        EMPTY_UNIVERSE,
        NO_INITIAL,
        EMPTY_UNIVERSE_NO_INITIAL,
        NO_UNIVERSE,
    ];
    check_route(Route::ForallForall, cases);
    check_route(Route::ForallExists, cases);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hyper_reports_no_instance_over_unadmitted_keys() {
    check_route(Route::ForallForall, &[ONLY_UNADMITTED]);
    check_route(Route::ForallExists, &[ONLY_UNADMITTED]);
}

#[trace("TC-3219", "FR-172-AC-11")]
#[test]
fn hyper_checks_a_type_no_population_overlaps() {
    check_route(Route::ForallForall, &[ORPHAN, ORPHAN_NO_INITIAL]);
    check_route(Route::ForallExists, &[ORPHAN, ORPHAN_NO_INITIAL]);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hyper_refuses_conflicting_identity() {
    check_route(Route::ForallForall, &[CONFLICT]);
    check_route(Route::ForallExists, &[CONFLICT]);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-125-AC-20", "FR-315-AC-59")]
#[test]
fn hyper_smt_takes_the_admitted_keys() {
    check_hyper_admitted_keys(&[UNADMITTED_KEY, SUBTYPE_ONLY, CREATED]);
}

struct HyperAttempt {
    query: fsl_analyze::provider::HyperSmtQuery,
    attempt: std::num::NonZeroU64,
}

impl fsl_analyze::provider::HyperSmtInvocationEvidence for HyperAttempt {
    fn query(&self) -> &fsl_analyze::provider::HyperSmtQuery {
        &self.query
    }

    fn attempt(&self) -> std::num::NonZeroU64 {
        self.attempt
    }

    fn query_bytes(&self) -> &[u8] {
        self.query.query_bytes()
    }

    fn status(&self) -> fsl_replay::SolverStatus {
        fsl_replay::SolverStatus::Unsat
    }

    fn stdout(&self) -> Option<&[u8]> {
        Some(b"unsat\n")
    }
}

struct LinkedHyper;

impl fsl_analyze::provider::ExternalProvider for LinkedHyper {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        cancel: &filament_exact::Cancel,
        _: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        use fsl_analyze::provider::{HyperSmtInvocationEvidence, ProviderTarget};
        use fsl_replay::{CrossCheckRun, HyperSmtOutcome, HyperSmtResult};
        use fsl_replay_base::model_check::hyper_smt_outcome::HyperProductIdentity;

        let [ProviderTarget::Hyper(selected)] = request.targets() else {
            panic!("one checked HP-2 provider target");
        };
        let root = crate::route::TestRoot::with_cancel(cancel);
        let mut exec = root.exec();
        let depth = selected.depth();
        let step = SmtQueryKind::InductionStep { depth };
        let foreign = selected
            .with_query(&mut exec, |bound, exec| bound.encode_query(step, exec))
            .unwrap()
            .unwrap();
        selected
            .with_query(&mut exec, |bound, exec| {
                let base = HyperAttempt {
                    query: bound
                        .encode_query(SmtQueryKind::InductionBase { depth }, exec)
                        .unwrap(),
                    attempt: std::num::NonZeroU64::MIN,
                };
                let mut step = HyperAttempt {
                    query: bound.encode_query(step, exec).unwrap(),
                    attempt: std::num::NonZeroU64::new(2).unwrap(),
                };
                let foreign = HyperAttempt {
                    query: foreign,
                    attempt: step.attempt,
                };
                let try_answer =
                    |runs: &[&dyn HyperSmtInvocationEvidence],
                     exec: &mut fsl_eval::context::EvalContext<'_>| {
                        let outcome = HyperSmtOutcome {
                            product: Ok(
                                HyperProductIdentity::of(&bound.query_request(), exec).unwrap()
                            ),
                            result: HyperSmtResult::Inductive { depth },
                        };
                        request.hyper_smt_answer(
                            request.items()[0].index(),
                            &bound,
                            runs,
                            outcome,
                            None,
                            CrossCheckRun::Absent { tool: "z3".into() },
                        )
                    };
                assert!(try_answer(&[], exec).is_err());
                assert!(try_answer(&[&base, &foreign], exec).is_err());
                step.attempt = base.attempt;
                assert!(try_answer(&[&base, &step], exec).is_err());
                step.attempt = foreign.attempt;
                Ok(vec![try_answer(&[&base, &step], exec).unwrap()])
            })
            .unwrap()
    }
}

#[test]
#[trace("FR-950-AC-6")]
fn selected_linked_hyper_rejects_a_foreign_product_attempt() {
    use filament_checked::model::capability::Capability;
    use fsl_analyze::analyze::{
        analyze, AnalyzeLimits, AnalyzeRequest, BackendTool, ClaimItem, DeadlineSupply, Engine,
        Engines, ItemForm, NegotiatedItem, SourceProvision, SubjectBinding, TemporalItem,
    };
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_route::request::ExtentClassification;
    use fsl_route::{
        BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty,
    };

    let (library, _) = BASE.hyper();
    let package = &library.package;
    let claim = package.checked().hyper_clauses()[0]
        .occurrence()
        .unwrap()
        .clone();
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let backend = BackendId::new("smt-hyper-fixture");
    let candidate = Candidate::new(backend.clone());
    let descriptor = BackendDescriptor::new(
        candidate.clone(),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [(Capability::TemporalSatisfaction, Mode::Unbounded)],
        Some(
            [fsl_foundation::bound::DomainKind::Population]
                .into_iter()
                .collect(),
        ),
        None,
    )
    .unwrap()
    .with_obligation_forms([ObligationForm::Induction]);
    let mut engines = Engines::fsl().unwrap();
    engines
        .with(
            Engine::external(
                descriptor,
                BackendTool::new("smt-hyper-fixture", "1").unwrap(),
                Box::new(LinkedHyper),
            )
            .unwrap(),
        )
        .unwrap();
    let index = RequestIndex::new(7);
    let mut item = ClaimItem::new(
        package,
        index,
        claim,
        Capability::TemporalSatisfaction,
        ExtentClassification::Bounded,
        exec.bounds(),
        exec.builder(),
    )
    .unwrap();
    item.backend = Some(backend);
    item.candidates = vec![candidate.clone()];
    item.form = Some(ItemForm::Temporal(TemporalItem::default()));
    let subject = library.subject().simulation;
    let body = format!(
        "terminal Done using v on M when {{ true }};\n{}",
        Route::ForallForall.claim("C", BASE.over, "x.age <= 9"),
    );
    let text = crate::counter::unit_text_in(PACKAGE, &body);
    let result = analyze(
        package,
        &AnalyzeRequest {
            binding: SubjectBinding {
                universe_selectors: Vec::new(),
                packages: subject.packages,
                snapshots: subject.snapshots,
                initial: subject.initial,
                universes: subject.universes,
            },
            provision: SourceProvision::single(package.checker_record().source(), text.as_bytes()),
            items: vec![NegotiatedItem {
                item,
                disposition: fsl_route::routing::RouteDisposition::Supported(candidate),
                diagnostic: None,
            }],
            certification: Default::default(),
            invocation: None,
        },
        &engines,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &filament_exact::Cancel::new(),
    )
    .unwrap()
    .into_value();
    assert_eq!(result.records[0].request_index(), index);
    assert_eq!(
        result.records[0].value().certification(),
        Some(fsl_replay::Certification::Uncertified)
    );
}

#[trace("TC-3219", "FR-125-AC-19", "FR-125-AC-20", "FR-315-AC-59")]
#[test]
fn hyper_smt_refuses_excluded_keys() {
    check_hyper_excluded_keys(&[ONLY_UNADMITTED, UNADMITTED_KEY, CREATED]);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-315-AC-59")]
#[test]
fn hyper_smt_takes_only_instances_of_several_populations() {
    check_hyper_admitted_keys(&[UNADMITTED_ACROSS, TWO_POPULATIONS]);
    check_hyper_excluded_keys(&[UNADMITTED_ACROSS]);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hyper_product_checker_refuses_a_key_where_there_is_no_instance() {
    check_product_refuses_non_instances(&[EMPTY_UNIVERSE, NO_INITIAL]);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hyper_product_checker_names_no_initial_state_over_an_empty_universe() {
    check_product_refuses_non_instances(&[EMPTY_UNIVERSE_NO_INITIAL]);
}

#[trace("TC-3219", "FR-125-AC-21")]
#[test]
fn hyper_product_checker_refuses_excluded_keys() {
    check_product_refuses_non_instances(&[ONLY_UNADMITTED, UNADMITTED_KEY, CREATED]);
}

#[trace("TC-3219", "FR-125-AC-19")]
#[test]
fn hyper_product_checker_takes_instances() {
    check_product_takes_instances(&[SUBTYPE_ONLY]);
}

#[trace("TC-3219", "FR-125-AC-19")]
#[test]
fn hyper_product_checker_takes_instances_of_several_populations() {
    check_product_takes_instances(&[UNADMITTED_ACROSS, TWO_POPULATIONS]);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-14")]
#[test]
fn zone_ranges_over_the_admitted_keys() {
    check_route(Route::Zone, TIMED_INSTANCES);
    check_route(Route::Zone, &[TIMED_TWO_POPULATIONS]);
}

#[trace("TC-520", "FR-125-AC-13", "FSpec-FR-361-AC-16")]
#[test]
fn zone_names_the_causes_before_instancing() {
    check_route(Route::Zone, TIMED_EARLIER_CAUSES);
}

#[trace("TC-520", "FR-125-AC-7", "FSpec-FR-361-AC-8")]
#[test]
fn zone_reports_no_instance() {
    check_route(Route::Zone, TIMED_NO_INSTANCE);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-14")]
#[test]
fn digital_ranges_over_the_admitted_keys() {
    check_route(Route::Digital, TIMED_INSTANCES);
    check_route(Route::Digital, &[TIMED_TWO_POPULATIONS]);
}

#[trace("TC-520", "FR-125-AC-13", "FSpec-FR-361-AC-16")]
#[test]
fn digital_names_no_initial_state() {
    check_route(
        Route::Digital,
        &[single(NO_INITIAL), single(EMPTY_UNIVERSE_NO_INITIAL)],
    );
}

#[trace("TC-520", "FR-125-AC-13")]
#[test]
fn digital_names_a_missing_universe() {
    check_route(Route::Digital, &[single(NO_UNIVERSE)]);
}

#[trace("TC-520", "FR-125-AC-7", "FSpec-FR-361-AC-8")]
#[test]
fn digital_reports_no_instance() {
    check_route(Route::Digital, TIMED_NO_INSTANCE);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-14")]
#[test]
fn timed_state_graph_ranges_over_the_admitted_keys() {
    check_route(Route::TimedStateGraph, TIMED_INSTANCES);
}

#[trace("TC-520", "FR-125-AC-8", "FR-165-AC-8")]
#[test]
fn timed_state_graph_ranges_over_two_populations() {
    check_route(Route::TimedStateGraph, &[TIMED_TWO_POPULATIONS]);
}

#[trace("TC-520", "FR-125-AC-8", "FR-165-AC-8")]
#[test]
fn state_graph_ranges_over_two_populations_of_one_type() {
    check_route(Route::StateGraph, &[TIMED_TWO_POPULATIONS]);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13", "FSpec-FR-361-AC-8")]
#[trace("TC-520", "FSpec-FR-361-AC-16")]
#[test]
fn timed_state_graph_names_why_there_is_no_instance() {
    check_route(Route::TimedStateGraph, TIMED_NO_INSTANCE);
    check_route(
        Route::TimedStateGraph,
        &[single(NO_INITIAL), single(EMPTY_UNIVERSE_NO_INITIAL)],
    );
}

#[trace("TC-520", "FR-125-AC-13")]
#[test]
fn timed_state_graph_names_a_missing_universe() {
    check_route(Route::TimedStateGraph, &[single(NO_UNIVERSE)]);
}

#[trace("TC-520", "FR-125-AC-8")]
#[test]
fn exact_binds_the_one_admitted_key() {
    check_probabilistic(Probabilistic::Exact, &[UNADMITTED_KEY]);
}

#[trace("TC-3241", "FR-203-AC-34")]
#[test]
fn exact_reports_no_instance() {
    check_probabilistic(
        Probabilistic::Exact,
        &[EMPTY_UNIVERSE, ONLY_UNADMITTED, ORPHAN],
    );
}

#[trace("TC-3241", "FR-203-AC-20")]
#[test]
fn exact_names_no_initial_state() {
    check_probabilistic(
        Probabilistic::Exact,
        &[NO_INITIAL, EMPTY_UNIVERSE_NO_INITIAL, ORPHAN_NO_INITIAL],
    );
}

#[trace("TC-3241", "FR-203-AC-36")]
#[test]
fn exact_refuses_before_instancing() {
    check_probabilistic(Probabilistic::Exact, &[NO_UNIVERSE, CONFLICT]);
}

#[trace("TC-3241", "FR-203-AC-36")]
#[test]
fn exact_names_a_missing_universe_before_a_conflict() {
    check_probabilistic(Probabilistic::Exact, &[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10", "FR-125-AC-14")]
#[test]
fn statistical_tests_each_admitted_key() {
    check_probabilistic(Probabilistic::Statistical, INSTANCES);
}

#[trace("TC-520", "FR-125-AC-13", "FSpec-FR-361-AC-14", "FSpec-FR-361-AC-16")]
#[test]
fn statistical_names_the_causes_before_instancing() {
    check_probabilistic(
        Probabilistic::Statistical,
        &[
            NO_INITIAL,
            EMPTY_UNIVERSE_NO_INITIAL,
            ORPHAN_NO_INITIAL,
            NO_UNIVERSE,
            CONFLICT,
        ],
    );
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn statistical_names_a_missing_universe_before_a_conflict() {
    check_probabilistic(Probabilistic::Statistical, &[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-520", "FR-125-AC-7", "FSpec-FR-361-AC-8")]
#[test]
fn statistical_reports_no_instance() {
    check_probabilistic(
        Probabilistic::Statistical,
        &[EMPTY_UNIVERSE, ONLY_UNADMITTED, ORPHAN],
    );
}

#[trace("TC-520", "FR-125-AC-13", "FSpec-FR-361-AC-14")]
#[test]
fn conformance_refuses_conflicting_identity() {
    check_conformance(&[CONFLICT]);
}

/// FR-125-AC-13, AC-23: a finite-replay item over two initial records of one
/// key with different types is refused `conflicting-identity` (FR-315 row 7),
/// the way the conformance item is, and is no fault of the system. The item
/// admits and reads the supplied trace first, so nothing earlier refuses.
#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn finite_replay_refuses_conflicting_identity() {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let case = CONFLICT;
    let unit = unit_text_with_profiles(
        PACKAGE,
        "profile pp = \"filament.protocol.finite-global/v1\";\n",
        "record Ack { ok: Boolean; }\n\
         protocol Flow using pp over (k: M::Animal) on origin {\n\
         role Buyer on M::Other;\nrole Seller on M::Other;\n\
         channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
         run sequence Main {\n\
         send Placed via Order as (placed: Ack) { true };\n\
         receive Got via Order of Placed as (got: Ack) { true };\n\
         }\n\
         finish Done2 as (zz: Boolean) { true };\n}\n",
    );
    let trace = json!({"format": "filament.protocol-trace/v1",
        "identity": {"authority": "test", "identity": "t0"}, "prefix": []});
    let ws = Workspace::new(&format!(
        "object-sets-replay-{}",
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let path = request_over(
        &ws,
        &unit,
        &case.model(),
        &[
            case.snapshot("s0", &case.held()),
            case.universe_snapshot(),
            trace.to_string().into_bytes(),
        ],
        json!({"invocation": crate::analyze_cli_support::function_invocation(), "items": [{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": "t0"}}],
            "subject": {
                "initial_states": [{"authority": "test", "identity": "s0"}],
                "universes": [{"authority": "test", "identity": "u0"}],
                "proof_bounds": []}}),
    );
    let document = analyze(&path).document();
    assert_clean(judge(&case, 0, &document, 0).into_iter().collect());
}

#[trace("TC-520", "FR-125-AC-13", "FR-125-AC-23")]
#[test]
fn conformance_names_a_missing_universe_before_a_conflict() {
    check_conformance(&[CONFLICT_NO_UNIVERSE]);
}

#[trace("TC-520", "FR-125-AC-8")]
#[test]
fn conformance_checks_the_one_admitted_key() {
    check_conformance(&[UNADMITTED_KEY]);
}

#[trace("TC-2532", "FR-896-AC-7")]
#[test]
fn conformance_checks_every_admitted_key() {
    check_conformance(&[SUBTYPE_ONLY, CREATED, UNADMITTED_ACROSS, TWO_POPULATIONS]);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-13", "FSpec-FR-361-AC-8")]
#[trace("TC-520", "FSpec-FR-361-AC-16")]
#[test]
fn conformance_names_why_there_is_no_instance() {
    check_conformance(&[
        EMPTY_UNIVERSE,
        ONLY_UNADMITTED,
        ORPHAN,
        NO_INITIAL,
        EMPTY_UNIVERSE_NO_INITIAL,
        ORPHAN_NO_INITIAL,
        NO_UNIVERSE,
    ]);
}

#[trace("TC-2862", "FR-1012-AC-8")]
#[test]
fn plan_policy_monitors_each_admitted_key() {
    check_plan_policies(&[SUBTYPE_ONLY, TWO_POPULATIONS]);
}

#[trace("TC-2862", "FR-1012-AC-8")]
#[test]
fn plan_policy_monitors_no_excluded_key() {
    check_plan_policies(&[UNADMITTED_KEY, UNADMITTED_ACROSS]);
}

/// Two populations hold the key `c`, typed `Cat` and `Dog`: the planner's
/// rules refuse the subject and monitor neither record, and so does the
/// context instance listing they search with.
#[trace("TC-520", "FR-1012-AC-14", "FR-125-AC-13", "FSpec-FR-361-AC-14")]
#[test]
fn plan_policy_refuses_conflicting_identity() {
    let case = CONFLICT;
    let library = case.library(
        "type Lengths = Int[0,1];\n\
         synthesis Reach using t0 grammar M::Animal domain Lengths satisfies { true };\n\
         temporal C using t0 over (x: M::Animal) clock \"model-steps\" on origin { always holds(x.age <= 9) }\n",
    );
    let system = ModelSystem::new(
        library.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &library.package.checked().temporal_clauses()[0];
    let synthesis = &library.package.checker_record().syntheses()[0];

    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let rules = CheckedPlanReader::new(&library.package, synthesis, &system, vec![node], &mut exec)
        .map(|_| ())
        .map_err(|error| format!("{error:?}"));
    let listed = system
        .instances_with_context(&node.clause().over().1, &exec)
        .map_err(|error| format!("{error:?}"));
    let rules = rules.expect_err("the plan rules refuse two types under one key");
    let listed = listed.expect_err("the context listing refuses two types under one key");
    for seen in [rules, listed] {
        assert!(
            seen.contains("ConflictingIdentity")
                && seen.contains("key: \"c\"")
                && seen.contains(&ident("Cat"))
                && seen.contains(&ident("Dog")),
            "{seen}"
        );
    }
}

/// Two member records give `c` two types, and only one of their populations
/// overlaps `over (x: M::Cat)`: every listing admits `c` as the `Cat` its
/// overlapping population holds, and writes that type.
#[trace("TC-520", "FR-125-AC-13", "FR-1012-AC-14", "FSpec-FR-361-AC-14")]
#[test]
fn a_conflict_outside_the_over_type_refuses_nothing() {
    let case = CONFLICT_OUTSIDE_OVER;
    let library = case.library(
        "type Lengths = Int[0,1];\n\
         synthesis Reach using t0 grammar M::Animal domain Lengths satisfies { true };\n\
         temporal C using t0 over (x: M::Cat) clock \"model-steps\" on origin { always holds(x.age <= 9) }\n",
    );
    let system = ModelSystem::new(
        library.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let node = &library.package.checked().temporal_clauses()[0];
    let synthesis = &library.package.checker_record().syntheses()[0];
    let over = &node.clause().over().1;
    let ValueType::Reference(declared) = over else {
        panic!("an object type: {over:?}");
    };

    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    CheckedPlanReader::new(&library.package, synthesis, &system, vec![node], &mut exec)
        .map(|_| ())
        .expect("the plan rules admit the subject");
    let listed = system
        .instances_with_context(over, &exec)
        .expect("the context listing admits the subject");
    let instances = system
        .instances(over, root.bounds(), exec.builder())
        .expect("the listing admits");
    assert_eq!(listed, instances);
    let [instance] = instances.as_slice() else {
        panic!("one instance: {instances:?}");
    };
    assert_eq!(instance.key, "c");
    let owner = declared
        .checked_owner_effective_type(exec.bounds(), exec.builder())
        .expect("the original type owner fits the bounds");
    let declared = filament_exact::EffectiveId::construct(
        owner.as_ref(),
        declared
            .owner_chain()
            .last()
            .expect("effective declaration")
            .clone(),
        exec.bounds(),
        exec.builder(),
    )
    .expect("the selected declared type fits the bounds");
    let written = system
        .written_reference(declared, instance, exec.bounds(), exec.builder())
        .expect("bounded written reference")
        .expect("the key is admitted");
    let admitted_type = written
        .object_type()
        .to_debug_text(exec.bounds(), exec.builder())
        .expect("the admitted type's spelling fits");
    assert!(admitted_type.contains(&ident("Cat")), "{admitted_type:?}");
    // Not row 7: the encoding refuses two populations listing one key under
    // `constant-name`, as for `TWO_POPULATIONS`.
    check_smt_temporal(&[(case, Some("ConstantName"))]);
    check_plan_policies(&[case]);
    check_route(Route::StateGraph, &[case]);
    check_route(Route::SingleExistential, &[case]);
    check_route(Route::ForallForall, &[case]);
}

#[trace("TC-900", "FR-315-AC-21", "FR-315-AC-62")]
#[test]
fn smt_temporal_refuses_in_its_table_order() {
    check_smt_temporal(&[
        (EMPTY_UNIVERSE, Some("NoInstance")),
        (ORPHAN, Some("NoInstance")),
        (NO_INITIAL, Some("NoInitialState")),
        (EMPTY_UNIVERSE_NO_INITIAL, Some("NoInitialState")),
        (ORPHAN_NO_INITIAL, Some("NoInitialState")),
        (CONFLICT, Some("conflicting-identity")),
        (UNADMITTED_KEY, Some("ObjectLifecycle")),
        (SUBTYPE_ONLY, None),
        (CREATED, Some("ObjectLifecycle")),
        (UNADMITTED_ACROSS, Some("ObjectLifecycle")),
        (TWO_POPULATIONS, Some("ConstantName")),
    ]);
}

/// A conflict found after the bound and initial-state outcomes is row 7 of
/// FR-315's table, with that row's `subject-admission` code, not row 4.
#[trace("TC-900", "FR-315-AC-62")]
#[test]
fn smt_temporal_conflicting_identity_is_row_seven() {
    let library = ANIMAL_AND_DOG.library(
        "temporal C using t0 over (x: M::Animal) clock \"model-steps\" on origin { always holds(x.age <= 9) }\n",
    );
    let refused = encode_temporal_smt_query(
        &library.subject(),
        library.package.checked().temporal_clauses()[0].clause(),
        SmtQueryKind::InductionBase { depth: 1 },
        &SmtEncodingLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("two types under one key");
    assert_eq!(
        (refused.code(), refused.row()),
        (Some("subject-admission"), 7),
        "{refused:?}"
    );
    let SmtEncodingRefusal::Refused(SmtRefusal::ConflictingIdentity(failure)) = &refused else {
        panic!("the conflict refusal: {refused:?}");
    };
    let AdmissionFailure::Refused(record) = failure.as_ref() else {
        panic!("an input refusal: {failure:?}");
    };
    assert_eq!(
        (record.catalog.code(), record.catalog.cause()),
        (Code::InvalidRuntimeInput.as_str(), "conflicting-identity"),
        "{record:?}"
    );
}

#[trace("TC-900", "FR-315-AC-62")]
#[test]
fn smt_temporal_refuses_no_instance_before_object_lifecycle() {
    check_smt_temporal(&[(ONLY_UNADMITTED, Some("NoInstance"))]);
}

#[trace("TC-900", "FR-315-AC-62")]
#[test]
fn smt_temporal_refuses_requires_bound_before_no_initial_state() {
    check_smt_temporal(&[(NO_UNIVERSE, Some("RequiresBound"))]);
}

#[trace("TC-900", "FR-315-AC-62")]
#[test]
fn smt_temporal_names_a_missing_universe_before_a_conflict() {
    check_smt_temporal(&[(CONFLICT_NO_UNIVERSE, Some("RequiresBound"))]);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-8", "FR-125-AC-13")]
#[trace("TC-520", "FR-125-AC-23")]
#[test]
fn package_temporal_matches_the_source_route() {
    let wrong = [INSTANCES, CAUSES, &[CONFLICT_NO_UNIVERSE]]
        .into_iter()
        .flat_map(|cases| route_findings(Subject::Package, Route::Temporal, cases))
        .collect();
    assert_clean(wrong);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-8", "FR-125-AC-13")]
#[trace("TC-520", "FR-125-AC-23")]
#[test]
fn package_liveness_matches_the_source_route() {
    let mut wrong = route_findings(Subject::Package, Route::Liveness, INSTANCES);
    for cases in [CAUSES, &[CONFLICT_NO_UNIVERSE]] {
        wrong.extend(route_findings(
            Subject::Package,
            Route::LivenessOrder,
            cases,
        ));
    }
    assert_clean(wrong);
}

#[trace("TC-520", "FR-125-AC-7", "FR-125-AC-8", "FR-125-AC-13")]
#[trace("TC-520", "FR-125-AC-23")]
#[test]
fn package_state_graph_matches_the_source_route() {
    let wrong = [INSTANCES, CAUSES, &[CONFLICT_NO_UNIVERSE]]
        .into_iter()
        .flat_map(|cases| route_findings(Subject::Package, Route::StateGraph, cases))
        .collect();
    assert_clean(wrong);
}

#[trace("TC-3219", "FR-125-AC-19", "FR-125-AC-21", "FR-940-AC-17")]
#[test]
fn package_hyper_matches_the_source_route() {
    let causes: &[Case] = &[
        EMPTY_UNIVERSE,
        ONLY_UNADMITTED,
        NO_INITIAL,
        EMPTY_UNIVERSE_NO_INITIAL,
        NO_UNIVERSE,
        CONFLICT_NO_UNIVERSE,
    ];
    let sets: [&[Case]; 5] = [
        &[UNADMITTED_KEY],
        &[SUBTYPE_ONLY],
        &[UNADMITTED_ACROSS],
        &[TWO_POPULATIONS],
        causes,
    ];
    let mut wrong = Vec::new();
    for route in [Route::ForallForall, Route::ForallExists] {
        for cases in sets {
            wrong.extend(route_findings(Subject::Package, route, cases));
        }
    }
    assert_clean(wrong);
}

#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-13")]
#[trace("TC-3241", "FR-203-AC-34")]
#[test]
fn package_exact_probabilistic_matches_the_source_route() {
    let causes: &[Case] = &[
        EMPTY_UNIVERSE,
        ONLY_UNADMITTED,
        NO_INITIAL,
        NO_UNIVERSE,
        CONFLICT,
    ];
    let mut wrong = Vec::new();
    let sets: [&[Case]; 2] = [&[UNADMITTED_KEY], causes];
    for cases in sets {
        wrong.extend(probabilistic_findings(
            Subject::Package,
            Probabilistic::Exact,
            cases,
        ));
    }
    assert_clean(wrong);
}
