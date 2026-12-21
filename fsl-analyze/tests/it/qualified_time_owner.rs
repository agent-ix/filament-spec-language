// SPDX-License-Identifier: AGPL-3.0-or-later
//! The time root of the shared Pair and Node model.

use crate::timed_world::{self, wire_field};
use filament_checked::key::DeclarationKey;
use filament_checked::node::NodeKind;
use fsl_eval::simulation::model::{ModelSystem, PopulationUniverse};
use fsl_foundation::diagnostic::Code;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::check::CheckCause;
use fsl_semantics::model::key::object_type_node_key;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const DENSE: &str =
    "dimension Time; unit ms : Time = rational(1,1);\ntime M::Pair dense unit ms;\n";

fn object(name: &str, clocks: &[&str], operation: &str, modifies: &str) -> Value {
    let mut writes = vec![modifies];
    if name == "Node" {
        writes.extend_from_slice(clocks);
    }
    let mut document: Value = serde_json::from_slice(&timed_world::scoped_document(
        clocks,
        &[(operation, &writes)],
    ))
    .unwrap();
    let fields = document["types"][1]["fields"].as_array_mut().unwrap();
    fields.retain(|field| {
        (name == "Pair" && field["name"] == "phase")
            || clocks.iter().any(|clock| field["name"] == *clock)
    });
    fields.push(wire_field(modifies, "ix://filament/native/Boolean"));
    serde_json::from_str(
        &document
            .to_string()
            .replace("Call", name)
            .replace("calls", &format!("{name}s")),
    )
    .unwrap()
}

pub(super) fn pair() -> Value {
    pair_with(&["x"], &[])
}

fn pair_with(pair_clocks: &[&str], node_clocks: &[&str]) -> Value {
    let mut model = object("Pair", pair_clocks, "G", "g");
    let node = object("Node", node_clocks, "fire", "hit");
    model["types"]
        .as_array_mut()
        .unwrap()
        .push(node["types"][1].clone());
    model["populations"]
        .as_array_mut()
        .unwrap()
        .push(node["populations"][0].clone());
    model
}

fn key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: timed_world::PACKAGE.into(),
        node: timed_world::ident(name),
    }
}

const OPERATIONS: &str = "pre Gfire using v on M::Node::fire { not self.hit }
post Pfire using v on M::Node::fire { self.hit = true }
pre GG using v on M::Pair::G { self.phase = 0 and self.g }
post PG using v on M::Pair::G { self.g = false }
";

fn assert_pair_actions(mut world: timed_world::World) {
    world.documents.snapshots.clear();
    let shared = json!({
        "key": "p", "type": timed_world::ident("Pair"),
        "fields": {"phase": {"integer": "0"}, "g": {"boolean": true}}
    });
    let nodes = ["n1", "n2"].map(|id| {
        json!({
            "key": id, "type": timed_world::ident("Node"), "fields": {"hit": {"boolean": false}}
        })
    });
    let populations = vec![
        json!({"population": timed_world::ident("Pairs"), "complete": true, "objects": [shared]}),
        json!({"population": timed_world::ident("Nodes"), "complete": true, "objects": nodes}),
    ];
    world.initial = vec![world
        .documents
        .write("shared", timed_world::PACKAGE, populations)];
    let mut request = world.request();
    request.universes = vec![
        PopulationUniverse {
            population: key("Pairs"),
            keys: vec!["p".into()],
        },
        PopulationUniverse {
            population: key("Nodes"),
            keys: vec!["n1".into(), "n2".into()],
        },
    ];
    let root = crate::route::TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let states = system.initial_states(&ctx).unwrap();
    let actions = system.actions(&states[0], &mut ctx).unwrap().unwrap();
    let mut identities = actions
        .iter()
        .map(|action| {
            let operation: Value = serde_json::from_str(&action.identity.operation).unwrap();
            (
                operation["node"].as_str().unwrap().to_owned(),
                action.identity.receiver.object().as_str(),
            )
        })
        .collect::<Vec<_>>();
    identities.sort();
    assert_eq!(
        identities,
        vec![
            (timed_world::ident("Node/fire"), "n1"),
            (timed_world::ident("Node/fire"), "n2"),
            (timed_world::ident("Pair/G"), "p")
        ]
    );
}

#[trace("TC-3205", "FR-230-AC-73", "FSpec-FR-415-AC-29")]
#[test]
fn qualified_pair_selects_its_checked_node_in_the_shared_world() {
    let mut model = pair();
    for _ in 0..2 {
        let document = serde_json::to_vec(&model).unwrap();
        let world = timed_world::world(&document, "", &format!("{DENSE}{OPERATIONS}"));
        let root = &world.package.checked().timed_models()[0];
        assert_eq!(root.model(), "M");
        assert_eq!(
            root.model_node(),
            &object_type_node_key(&key("Pair"), fixture_bounds(), fixture_storage()).unwrap()
        );
        assert_pair_actions(world);
        model["types"].as_array_mut().unwrap().reverse();
        model["populations"].as_array_mut().unwrap().reverse();
    }
}

fn refusal(model: &Value, body: &str, code: Code, tag: &str, locus: &str) {
    let document = serde_json::to_vec(model).unwrap();
    let errors = timed_world::refusals(&document, "", body);
    let unit = timed_world::unit_text(timed_world::PACKAGE, "", body);
    let [error] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    let CheckCause::Temporal(cause) = error.cause.as_ref() else {
        panic!("{error:?}")
    };
    assert_eq!(
        (error.cause.code(), error.cause.cause()),
        (code, Some(tag)),
        "{error:?}"
    );
    let span = cause.span();
    // The reference is in the body, after any same-spelled declaration.
    let start = unit.len() - body.len() + body.rfind(locus).unwrap();
    assert_eq!(
        (span.start, span.end),
        (start, start + locus.len()),
        "{unit}"
    );
}

#[trace("TC-3205", "FR-230-AC-38", "FR-230-AC-73")]
#[test]
fn bare_pair_world_is_ambiguous() {
    refusal(
        &pair(),
        &DENSE.replace("M::Pair", "M"),
        Code::AmbiguousDeclaration,
        "ambiguous-name",
        "M",
    );
}

#[trace("TC-1334", "FR-230-AC-74", "FSpec-FR-415-AC-30")]
#[test]
fn owner_refusals_point_at_the_bad_segment() {
    for name in ["Missing::Pair", "M::Missing"] {
        refusal(
            &pair(),
            &DENSE.replace("M::Pair", name),
            Code::MissingDeclaration,
            "missing-name",
            "Missing",
        );
    }
    refusal(
        &pair(),
        &DENSE.replace("Pair", "Phase"),
        Code::IllTyped,
        "type-mismatch",
        "Phase",
    );
}

const WAIT: &str = "time invariant Wait when { self.phase = 0 } { self.x <= 3 ms }";

#[trace("TC-1334", "FR-230-AC-75")]
#[test]
fn owner_state_uses_pair_population_and_keeps_node_reads() {
    let model = pair_with(&["x"], &["y"]);
    let document = serde_json::to_vec(&model).unwrap();
    let operations = OPERATIONS
        .replace("not self.hit", "not self.hit and self.y <= 5 ms")
        .replace("self.hit = true", "self.hit = true and self.y = 0 ms");
    let body = format!(
        "{DENSE}{operations}{WAIT}
        time invariant Other when {{ exists(n in M::Nodes : n.hit) }} {{ self.x <= 3 ms }}
        possible PO using v over (n: M::Node) {{ n.hit }}
    "
    );
    let world = timed_world::world(&document, "", &body);
    let timed = &world.package.checked().timed_models()[0];
    assert_eq!(timed.invariants().len(), 2);
    let effective = |name| {
        fsl_semantics::model::observation::declared_type_universe_for(
            world.package.checked().model_selections(),
            &world.documents.packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            &key(name),
            fixture_bounds(),
            fixture_storage(),
        )
        .unwrap()
        .unwrap()
        .0
    };
    let owner = effective("Pair");
    let node = effective("Node");
    for invariant in timed.invariants() {
        assert_eq!(invariant.context(), &owner);
        let predicate = invariant.alternatives()[0].predicate();
        assert_eq!(predicate.reads_self(), invariant.name() == "Wait");
        let mut pending = vec![predicate.body().unwrap().root()];
        let mut reads = Vec::new();
        while let Some(expression) = pending.pop() {
            if let NodeKind::NamedPopulation { population, .. } = expression.kind() {
                reads.push(population.clone());
            }
            pending.extend(expression.children());
        }
        if invariant.name() == "Other" {
            assert_eq!(reads, [key("Nodes")]);
        } else {
            assert!(reads.is_empty());
        }
    }
    assert_eq!(timed.clocks().len(), 2);
    assert!(timed
        .clocks()
        .iter()
        .any(|clock| clock.owner() == &node && clock.field() == &key("Node/y")));
    assert_eq!(timed.guards().len(), 1);
    assert_eq!(timed.resets().len(), 1);
    assert_eq!(timed.guards()[0].operation().declaring(), &node);
    assert_eq!(timed.resets()[0].operation().declaring(), &node);
    assert_pair_actions(world);
}

#[trace("TC-1334", "FR-230-AC-75")]
#[test]
fn owner_self_requires_one_covering_population_at_the_invariant() {
    let mut model = pair();
    let mut other = model["populations"][0].clone();
    other["identity"] = json!(timed_world::ident("More"));
    other["displayName"] = json!("More");
    other["origin"]["generated"]["generatorIdentity"] = json!(timed_world::ident("More"));
    other["origin"]["generated"]["inputIdentities"] = json!([timed_world::ident("More")]);
    model["populations"].as_array_mut().unwrap().push(other);
    let body = format!("{DENSE}{WAIT}");
    refusal(
        &model,
        &body,
        Code::AmbiguousDeclaration,
        "ambiguous-name",
        WAIT,
    );
    model["populations"] = json!([model["populations"][1]]);
    refusal(
        &model,
        &body,
        Code::MissingDeclaration,
        "missing-name",
        WAIT,
    );
}

#[trace("TC-1334", "FR-230-AC-76", "FSpec-FR-415-AC-31")]
#[test]
fn tick_anchor_must_belong_to_the_selected_owner() {
    let model = pair_with(&[], &[]);
    let tick = DENSE.replace("dense", "tick M::Pair::G period 1 ms");
    let world = timed_world::world(&serde_json::to_vec(&model).unwrap(), "", &tick);
    let source = &world.package.checker_record().time_sources()[0];
    assert_eq!(
        source.model_node,
        object_type_node_key(&key("Pair"), fixture_bounds(), fixture_storage()).unwrap()
    );
    assert_eq!(source.tick_operation_key, Some(key("Pair/G")));
    assert!(source.tick_operation_anchor.is_some());
    refusal(
        &model,
        &tick.replace("M::Pair::G", "M::Node::fire"),
        Code::MissingDeclaration,
        "missing-name",
        "M::Node::fire",
    );
    refusal(
        &pair_with(&[], &["y"]),
        &tick,
        Code::InvalidTimedModel,
        "clock-without-dense-time",
        "time M::Pair tick M::Pair::G period 1 ms unit ms;",
    );
}

#[trace("TC-1334", "FR-230-AC-76", "FSpec-FR-415-AC-31")]
#[test]
fn time_is_unique_per_selection_and_qualified_sources_need_an_alias() {
    let model = pair();
    for (declaration, alias) in [("", "M"), ("model Other = \"test/timed\";", "Other")] {
        let second = format!("time {alias}::Node dense unit ms;");
        refusal(
            &model,
            &format!("{declaration}{DENSE}{second}"),
            Code::InvalidTimedModel,
            "duplicate-time-source",
            &second,
        );
    }
    let model = pair_with(&[], &[]);
    let source = format!(
        "object SourceObject {{ population sources; }}\n{}",
        DENSE.replace("M::Pair", "SourceObject")
    );
    timed_world::try_refusals(&serde_json::to_vec(&model).unwrap(), "", &source).unwrap();
    refusal(
        &model,
        &source.replace("time SourceObject", "time SourceObject::Pair"),
        Code::MissingDeclaration,
        "missing-name",
        "SourceObject",
    );
}

#[trace("TC-1334", "FR-230-AC-65", "FR-230-AC-76")]
#[test]
fn single_unit_source_keeps_the_population_context_of_a_bare_time_member() {
    let model = pair_with(&[], &[]);
    let time = DENSE.replace("M::Pair", "O");
    let objects =
        "object O { population firsts; } object P { ready: Boolean; population seconds; }";
    let urgent = "urgent Now when { true };";
    refusal(
        &model,
        &format!("{objects}\n{time}{urgent}"),
        Code::AmbiguousDeclaration,
        "ambiguous-name",
        urgent,
    );
    let objects = objects.replace("population firsts;", "");
    let body = format!("{objects}\n{time}urgent Now when {{ self.ready }};");
    timed_world::try_refusals(&serde_json::to_vec(&model).unwrap(), "", &body).unwrap();
}

#[trace("TC-3205", "FR-230-AC-73", "FR-230-AC-76")]
#[test]
fn one_dense_root_covers_aliases_of_only_its_authenticated_selection() {
    let document = serde_json::to_vec(&pair()).unwrap();
    let other = "model Other = \"test/timed\";\n";
    for (before, after) in [(other, ""), ("", other)] {
        let world = timed_world::world(&document, before, &format!("{after}{DENSE}"));
        let [root] = world.package.checked().timed_models() else {
            panic!("one timed root")
        };
        assert_eq!(root.model(), "M");
        assert_eq!(
            root.model_node(),
            &object_type_node_key(&key("Pair"), fixture_bounds(), fixture_storage()).unwrap()
        );
        assert_eq!(root.clocks().len(), 1);
    }
    let foreign = timed_world::renamed_package(&document, "test/foreign");
    let Err(errors) = timed_world::refining(&foreign, &document, DENSE) else {
        panic!("foreign clock must remain untimed")
    };
    let [(code, tag, _)] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(
        (code.as_str(), tag.as_str()),
        ("invalid_timed_model", "clock-without-dense-time")
    );
}

#[trace("TC-1334", "FR-230-AC-75")]
#[test]
fn self_clock_evidence_is_limited_to_each_timed_owner() {
    let document = serde_json::to_vec(&pair()).unwrap();
    let invariant = "time invariant Bound when { true } { self.x <= 3 ms }";
    let body = format!("{DENSE}time A::Pair dense unit ms;\n{invariant}");
    let other = timed_world::renamed_package(
        &serde_json::to_vec(&pair_with(&["z"], &["x"])).unwrap(),
        "test/other",
    );
    let world = timed_world::refining(&other, &document, &body).unwrap();
    let models = world.package.checked().timed_models();
    let root = |alias| models.iter().find(|model| model.model() == alias).unwrap();
    assert_eq!(root("M").invariants()[0].name(), "Bound");
    assert!(root("A").invariants().is_empty());
    assert_eq!(root("A").clocks().len(), 2);

    let both = timed_world::renamed_package(&document, "test/other");
    let Err(errors) = timed_world::refining(&both, &document, &body) else {
        panic!("two roots declare x")
    };
    let [(code, tag, text)] = errors.as_slice() else {
        panic!("{errors:?}")
    };
    assert_eq!(text, invariant);
    assert_eq!(
        (code.as_str(), tag.as_str()),
        ("ambiguous_declaration", "ambiguous-name")
    );
}
