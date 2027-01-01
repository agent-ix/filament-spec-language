// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-216 (TC-661): protocol steps carry static read, write and enabling
//! footprints over model and protocol locations, from which independence and
//! visibility follow (ADR-027 §5 FT-1 to FT-5).
//!
//! A claim's reads are derived from its checked `holds` atoms: `always
//! holds(k.v <= 3)` read for `k` bound to `c` reads (`c`, `v`), and read for
//! `d`, the claim over `d.v`, reads (`d`, `v`).

use crate::fill::CellStarts as _;
use crate::protocol_footprint_support::commuting_pairs;
use crate::shared_world::ModelDocuments;
use std::collections::BTreeSet;

use filament_exact::{ObjectReference, ValueType};
use fsl_eval::automaton::translate;
use fsl_eval::model_subject::{ModelInstance, ProtocolSubject, RoleBinding};
use fsl_eval::simulation::model::{ModelSystem, PopulationUniverse};
use fsl_eval::simulation::protocol::{
    visible, AnchorName, ClaimReads, ParallelInstance, PositionAnchor, ProtocolLocation,
    ProtocolState, ProtocolSystem, ProtocolTransition, ReachRefusal, Sc, StepKind, ThreadPath,
};
use fsl_eval::simulation::{
    any_affects, independent, Footprint, Limit, Location, TransitionSystem,
};
use fsl_package::CheckedPackage;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;

use crate::fill::{
    attempt, contracts, document, fill_unit, instance, key, model_subject, package, package_over,
    protocol, reachable, sc_system, source_memory, Reached, PACKAGE,
};
use crate::protocol_compensation as compensation;
use crate::protocol_roles as roles;
use crate::protocol_system::touch;
use std::collections::BTreeMap;

/// A unit checked over cells `keys`, each from `v = 0` and `w = 0`.
struct Cells {
    documents: ModelDocuments,
    initial: Vec<DocumentRef>,
    checked: CheckedPackage,
    keys: Vec<&'static str>,
}

impl Cells {
    fn new(body: &str, keys: &[&'static str]) -> Self {
        let mut documents = crate::fill::documents();
        let objects: Vec<(&str, i64)> = keys.iter().map(|key| (*key, 0)).collect();
        let initial = vec![documents.start("s0", &objects)];
        Self {
            documents,
            initial,
            checked: package(body),
            keys: keys.to_vec(),
        }
    }

    /// The subject of protocol `name` with `k` bound to `c`.
    fn subject(&self, name: &str) -> ProtocolSubject<'_> {
        ProtocolSubject {
            model: model_subject(
                &self.checked,
                &self.documents,
                self.initial.clone(),
                &self.keys,
            ),
            protocol: name.to_owned(),
            over: instance("c"),
            roles: vec![RoleBinding {
                role: "w".to_owned(),
                model: PACKAGE.to_owned(),
            }],
            capacities: Vec::new(),
            memory: source_memory(&self.checked, name),
        }
    }
}

/// The reference of the cell `name`.
fn cell(system: &ProtocolSystem<'_, Sc>, name: &str) -> ObjectReference {
    let ValueType::Reference(cell) = &system.protocol().slots().scopes().binders()[0].value_type()
    else {
        panic!("`k` is a cell");
    };
    let owner = cell.checked_owner_effective_type(fixture_bounds(), fixture_storage())
        .expect("the cell type owner fits");
    let declared = filament_exact::EffectiveId::construct(
        owner.as_ref(),
        cell.original().clone(),
        fixture_bounds(),
        fixture_storage(),
    ).expect("the cell identity fits");
    system
        .model()
        .bound_reference(declared, &instance(name), fixture_bounds(), fixture_storage())
        .expect("the cell reference fits")
        .expect("a cell of the universe")
}

/// (`object`, `field`).
fn field(object: &ObjectReference, name: &str) -> Location {
    Location::Field {
        object: object.clone(),
        field: key(&format!("Cell/{name}")),
    }
}

/// The membership of `object` in `cells`.
fn member(object: &ObjectReference) -> Location {
    Location::Membership {
        population: key("cells"),
        object: object.clone(),
    }
}

fn ctl(thread: &ThreadPath) -> Location {
    Location::Protocol(ProtocolLocation::Control(thread.clone()))
}

fn root() -> ThreadPath {
    ThreadPath::root(0)
}

/// The branch `label` of `Main/Both`'s instance 0.
fn branch(label: &str) -> ThreadPath {
    root().child("Main/Both", label, 0)
}

/// `inst` of `Main/Both`'s instance 0.
fn both() -> Location {
    Location::Protocol(ProtocolLocation::Instance(ParallelInstance {
        parent: root(),
        node: "Main/Both".to_owned(),
        ordinal: 0,
    }))
}

/// The last segment of `transition`'s node.
fn last(transition: &ProtocolTransition) -> &str {
    transition
        .node()
        .and_then(|node| node.rsplit('/').next())
        .unwrap_or_default()
}

/// Each step of `reached[at]` of `kind` at the node named `node`, with its
/// footprint from that state and the state it reaches.
fn steps<'r>(
    system: &ProtocolSystem<'_, Sc>,
    reached: &'r [Reached],
    at: usize,
    kind: StepKind,
    node: &str,
) -> Vec<(&'r ProtocolTransition, Footprint, usize)> {
    reached[at]
        .steps
        .iter()
        .filter(|(transition, _)| transition.kind() == kind && last(transition) == node)
        .map(|(transition, next)| {
            let footprint = system
                .footprint(&reached[at].state, transition, &mut crate::route::TestRoot::new().exec())
                .expect("a footprint");
            (transition, footprint, *next)
        })
        .collect()
}

/// The one step of `reached[at]` of `kind` at `node`.
fn step<'r>(
    system: &ProtocolSystem<'_, Sc>,
    reached: &'r [Reached],
    at: usize,
    kind: StepKind,
    node: &str,
) -> (&'r ProtocolTransition, Footprint, usize) {
    let mut found = steps(system, reached, at, kind, node);
    assert_eq!(found.len(), 1, "one {kind:?} {node} from {at}");
    found.remove(0)
}

/// The state `fork(Both)` reaches from the initial state.
fn forked(system: &ProtocolSystem<'_, Sc>, reached: &[Reached]) -> usize {
    step(system, reached, 0, StepKind::Fork, "Both").2
}

/// The claim `always holds(k.v <= 3)` over a cell.
const BOUNDED: &str = "temporal Bounded using t0 over (k: M::Cell) clock \"model-steps\" \
                       on origin { always holds(k.v <= 3) }\n";

/// What `BOUNDED`'s atoms read for `k` bound to the cell `over` at
/// `state`, derived from its checked clause.
fn bounded(
    unit: &Cells,
    system: &ProtocolSystem<'_, Sc>,
    over: &str,
    state: &ProtocolState<Sc>,
) -> ClaimReads {
    let clause = &unit.checked.checked().temporal_clauses()[0];
    let atoms = translate(
        clause.clause(),
        1 << 20,
        filament_exact::Cancel::new(),
    )
    .expect("the clause translates")
    .atoms()
    .to_vec();
    system
        .claim_reads(
            clause,
            &atoms,
            &instance(over),
            state,
            &crate::route::TestRoot::new().exec(),
        )
        .expect("the atoms have footprints")
}

/// FR-216-AC-1: in ADR-027 §7, `attempt(A)` and `attempt(B)` at s1 both
/// write (`c`, `v`) and are dependent. Over cells `c` and `d`, `attempt(A)`
/// on `c` and `attempt(B)` applying `setTwo` to `d`, under receiver-scoped
/// frames, are independent; for a claim over `d.v` only, `attempt(A)` is
/// invisible and `attempt(B)` visible.
#[trace("TC-661", "FR-216-AC-1", "FR-216-AC-5")]
#[test]
fn attempts_on_one_cell_are_dependent_and_on_two_cells_independent() {
    let fill = Cells::new(&fill_unit("self.v = 0", ""), &["c"]);
    let subject = fill.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let s1 = forked(&system, &reached);
    let c = cell(&system, "c");
    let (_, a, _) = step(&system, &reached, s1, StepKind::Attempt, "A");
    let (_, b, _) = step(&system, &reached, s1, StepKind::Attempt, "B");
    assert!(a.writes.contains(&field(&c, "v")), "{a:?}");
    assert!(b.writes.contains(&field(&c, "v")), "{b:?}");
    assert!(!independent(&a, &b));

    let two = Cells::new(&(fill_unit("self.v = 0", "") + BOUNDED), &["c", "d"]);
    let subject = two.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let s1 = forked(&system, &reached);
    let (c, d) = (cell(&system, "c"), cell(&system, "d"));
    let on = |node: &str, object: &ObjectReference| {
        let mut found: Vec<(&ProtocolTransition, Footprint)> =
            steps(&system, &reached, s1, StepKind::Attempt, node)
                .into_iter()
                .filter(|(_, footprint, _)| footprint.writes.contains(&field(object, "v")))
                .map(|(transition, footprint, _)| (transition, footprint))
                .collect();
        assert_eq!(found.len(), 1, "one attempt {node} on {object:?}");
        found.remove(0)
    };
    let (a_on_c, a) = on("A", &c);
    let (b_on_d, b) = on("B", &d);
    assert!(!a.writes.contains(&field(&d, "v")), "{a:?}");
    assert!(!b.writes.contains(&field(&c, "v")), "{b:?}");
    assert!(independent(&a, &b), "{a:?} {b:?}");
    let over_d = bounded(&two, &system, "d", &reached[s1].state);
    assert_eq!(over_d.locations, BTreeSet::from([field(&d, "v")]));
    assert!(!visible(a_on_c, &a, &over_d));
    assert!(visible(b_on_d, &b, &over_d));

    let mixed_model_and_anchor = ClaimReads {
        locations: over_d.locations.clone(),
        anchors: BTreeSet::from([AnchorName::Operation(match a_on_c.anchor() {
            PositionAnchor::Operation(operation) => operation.to_owned(),
            _ => panic!("attempts carry operation anchors"),
        })]),
    };
    assert!(
        visible(a_on_c, &a, &mixed_model_and_anchor),
        "a model read must not hide a matching protocol-operation anchor"
    );
}

/// FR-162-AC-8 / TC-3303: the state-free protocol hook preserves the exact
/// checked writes and the disabled attempt's enabling footprint used by the
/// FR-156 candidate closure. The AC's exact model-field sets are asserted
/// separately from FR-216's protocol control, binder and receiver-membership
/// bookkeeping locations.
#[trace("TC-3303", "FR-162-AC-8", "FR-216-AC-5")]
#[test]
fn por_footprints_keep_the_disabled_attempts_exact_enabling_locations() {
    let run = format!(
        "sequence Main {{ parallel Both {{ \
        branch left sequence L {{ {} event DoneA by left as (doneA: Boolean) {{ true }}; }} \
         branch right sequence R {{ {} event DoneB by right as (doneB: Boolean) {{ true }}; }} \
         branch waiting sequence W {{ {} event DoneC by waiting as (doneC: Boolean) {{ true }}; }} }} \
         join all [left, right, waiting]; }}",
        "attempt A by left on M::ACell::inc contracts [APre, APost] as (a: Boolean) { true };",
        "attempt B by right on M::BCell::setTwo contracts [BPre, BPost] as (b: Boolean) { true };",
        "attempt C by waiting on M::ACell::touch contracts [CPre] as (c: Boolean) { true };",
    );
    let text = "pre APre using v on M::ACell::inc { self.w = 0 }\n".to_owned()
        + "post APost using v on M::ACell::inc { self.v - pre(self.v) = 1 }\n"
        + "pre BPre using v on M::BCell::setTwo { self.w = 1 }\n"
        + "post BPost using v on M::BCell::setTwo { self.v = 2 }\n"
        + "pre CPre using v on M::ACell::touch { self.v = 1 }\n"
        + &format!(
            "protocol P using pp over (k: M::ACell) on origin {{\n\
             role left on M::ACell; role right on M::BCell; role waiting on M::ACell;\n\
             run {run}\nfinish Done as (d: Boolean) {{ true }};\n}}\n"
        );
    // Separate checked receiver types give the production chooser one A and
    // one B identity while retaining the exact A(a.v)/B(b.v) AC footprints.
    let mut domain: serde_json::Value = serde_json::from_slice(&document()).expect("domain");
    let base_type = domain["types"]
        .as_array()
        .expect("types")
        .iter()
        .find(|ty| ty["identity"] == format!("ix://{PACKAGE}/Cell"))
        .expect("Cell type")
        .clone();
    let base_population = domain["populations"]
        .as_array()
        .expect("populations")
        .iter()
        .find(|population| population["identity"] == format!("ix://{PACKAGE}/cells"))
        .expect("cells population")
        .clone();
    fn replace_text(value: &mut serde_json::Value, from: &str, to: &str) {
        match value {
            serde_json::Value::String(text) => *text = text.replace(from, to),
            serde_json::Value::Array(values) => {
                values
                    .iter_mut()
                    .for_each(|value| replace_text(value, from, to));
            }
            serde_json::Value::Object(values) => {
                values
                    .values_mut()
                    .for_each(|value| replace_text(value, from, to));
            }
            _ => {}
        }
    }
    for (type_name, population_name) in [("ACell", "a_cells"), ("BCell", "b_cells")] {
        let mut ty = base_type.clone();
        replace_text(
            &mut ty,
            &format!("ix://{PACKAGE}/Cell"),
            &format!("ix://{PACKAGE}/{type_name}"),
        );
        domain["types"].as_array_mut().expect("types").push(ty);
        let mut population = base_population.clone();
        replace_text(
            &mut population,
            &format!("ix://{PACKAGE}/cells"),
            &format!("ix://{PACKAGE}/{population_name}"),
        );
        replace_text(
            &mut population,
            &format!("ix://{PACKAGE}/Cell"),
            &format!("ix://{PACKAGE}/{type_name}"),
        );
        domain["populations"]
            .as_array_mut()
            .expect("populations")
            .push(population);
    }
    let domain = serde_json::to_vec(&domain).expect("domain serializes");
    let mut documents = ModelDocuments {
        document: domain.clone(),
        packages: fsl_model_intake::package_input([domain.as_slice()], fixture_bounds(), fixture_storage())
            .expect("checked domain package"),
        snapshots: BTreeMap::new(),
    };
    let snapshot = serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "s0"},
        "observation": "current", "model": {"identity": PACKAGE},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [
            {"population": format!("ix://{PACKAGE}/a_cells"), "complete": true,
             "objects": [{"key": "c", "type": format!("ix://{PACKAGE}/ACell"),
               "fields": {"v": {"integer": "0"}, "w": {"integer": "0"}}}]},
            {"population": format!("ix://{PACKAGE}/b_cells"), "complete": true,
             "objects": [{"key": "d", "type": format!("ix://{PACKAGE}/BCell"),
               "fields": {"v": {"integer": "0"}, "w": {"integer": "1"}}}]},
            {"population": format!("ix://{PACKAGE}/idles"), "complete": true, "objects": []}
        ]
    });
    let snapshot = serde_json::to_vec(&snapshot).expect("snapshot serializes");
    let initial = fsl_semantics::model::observation::document_reference(&snapshot)
        .expect("snapshot reference");
    documents.snapshots.insert(initial.clone(), snapshot);
    let checked = package_over(domain, "package", "", &text);
    let mut model = model_subject(&checked, &documents, vec![initial], &[]);
    model.simulation.universes = vec![
        PopulationUniverse {
            population: key("a_cells"),
            keys: vec!["c".to_owned()],
        },
        PopulationUniverse {
            population: key("b_cells"),
            keys: vec!["d".to_owned()],
        },
        PopulationUniverse {
            population: key("idles"),
            keys: Vec::new(),
        },
    ];
    let subject = ProtocolSubject {
        model,
        protocol: "P".to_owned(),
        over: ModelInstance {
            population: key("a_cells"),
            key: "c".to_owned(),
        },
        roles: ["left", "right", "waiting"]
            .into_iter()
            .map(|role| RoleBinding {
                role: role.to_owned(),
                model: PACKAGE.to_owned(),
            })
            .collect(),
        capacities: Vec::new(),
        memory: source_memory(&checked, "P"),
    };
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let at = forked(&system, &reached);
    let (c, d) = (
        system
            .model()
            .object_reference(&key("ACell"), "c", &crate::route::TestRoot::new().exec())
            .expect("ACell receiver c"),
        system
            .model()
            .object_reference(&key("BCell"), "d", &crate::route::TestRoot::new().exec())
            .expect("BCell receiver d"),
    );
    let model_field = |object: &ObjectReference, ty: &str, name: &str| Location::Field {
        object: object.clone(),
        field: key(&format!("{ty}/{name}")),
    };
    let a_v = model_field(&c, "ACell", "v");
    let b_v = model_field(&d, "BCell", "v");
    let identities = system
        .transition_identities(&reached[at].state, &mut crate::route::TestRoot::new().exec())
        .expect("enabled and disabled identities");
    let field_locations = |locations: &BTreeSet<Location>| {
        locations
            .iter()
            .filter(|location| matches!(location, Location::Field { .. }))
            .cloned()
            .collect::<BTreeSet<_>>()
    };
    let footprint = |node: &str, writes: &BTreeSet<Location>| {
        let mut matching: Vec<_> = identities
            .iter()
            .filter(|identity| identity.node().is_some() && last(identity) == node)
            .filter_map(|identity| {
                let footprint = system.por_footprint(identity, &crate::route::TestRoot::new().exec()).expect("static footprint");
                (field_locations(&footprint.writes) == *writes).then_some(footprint)
            })
            .collect();
        assert_eq!(
            matching.len(),
            1,
            "one {node} with writes {writes:?}; identities={:?}",
            identities
                .iter()
                .map(|identity| (
                    identity.node(),
                    system.por_footprint(identity, &crate::route::TestRoot::new().exec()).expect("static footprint")
                ))
                .collect::<Vec<_>>()
        );
        matching.remove(0)
    };
    let a_writes = BTreeSet::from([a_v.clone()]);
    let b_writes = BTreeSet::from([b_v.clone()]);
    let a = footprint("A", &a_writes);
    let b = footprint("B", &b_writes);
    let mut c_matches: Vec<_> = identities
        .iter()
        .filter(|identity| identity.node().is_some_and(|_| last(identity) == "C"))
        .filter_map(|identity| {
            let footprint = system.por_footprint(identity, &crate::route::TestRoot::new().exec()).expect("static footprint");
            (footprint.enabling.contains(&a_v)).then_some((identity, footprint))
        })
        .collect();
    assert_eq!(c_matches.len(), 1, "one disabled C on c");
    let (c_identity, c_footprint) = c_matches.remove(0);
    let thread = c_identity.thread().expect("C has a thread");
    assert_eq!(
        field_locations(&c_footprint.enabling),
        BTreeSet::from([a_v.clone()])
    );
    assert_eq!(
        c_footprint
            .enabling
            .iter()
            .filter(|location| matches!(location, Location::Protocol(_)))
            .cloned()
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([ctl(thread)])
    );
    assert_eq!(
        c_footprint
            .enabling
            .iter()
            .filter(|location| matches!(location, Location::Membership { .. }))
            .cloned()
            .collect::<BTreeSet<_>>(),
        BTreeSet::from([Location::Membership {
            population: key("a_cells"),
            object: c.clone(),
        }])
    );
    assert!(any_affects(&a.writes, &c_footprint.enabling));
    assert!(!any_affects(&b.writes, &c_footprint.enabling));

    let mut enabled = reached[at]
        .steps
        .iter()
        .map(|(transition, _)| transition.clone())
        .collect::<Vec<_>>();
    enabled.sort();
    enabled.dedup();
    let selected = fsl_analyze::model_check::choose_protocol_ample_for_test(
        &system,
        &reached[at].state,
        &enabled,
        ClaimReads {
            locations: BTreeSet::from([a_v]),
            anchors: BTreeSet::new(),
        },
        &|_| true,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the production chooser forms an ample set");
    let identity_footprints = identities
        .iter()
        .map(|identity| {
            (
                identity,
                system.por_footprint(identity, &crate::route::TestRoot::new().exec()).expect("static footprint"),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        selected.iter().map(last).collect::<Vec<_>>(),
        ["B"],
        "fresh B is the selected proper ample set; A brings disabled C; enabled={enabled:?}; identities={identity_footprints:#?}"
    );
    let a_transition = enabled
        .iter()
        .find(|transition| transition.node().is_some_and(|node| node.ends_with("/A")))
        .expect("enabled attempt A");
    let a_operation = match a_transition.anchor() {
        PositionAnchor::Operation(operation) => operation.to_owned(),
        _ => panic!("attempt A carries an operation anchor"),
    };
    let mixed_claim_selection = fsl_analyze::model_check::choose_protocol_ample_for_test(
        &system,
        &reached[at].state,
        &enabled,
        ClaimReads {
            locations: BTreeSet::from([b_v]),
            anchors: BTreeSet::from([AnchorName::Operation(a_operation)]),
        },
        &|_| true,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the production chooser handles mixed model and anchor reads");
    assert_eq!(
        mixed_claim_selection.len(),
        enabled.len(),
        "mixed model and protocol-anchor reads make both matching transitions visible"
    );
}

/// FR-162-AC-8: an attempt followed by a guarded settling choice can either
/// end its branch or reach another step. Its state-free footprint must cover
/// the shared disposition effect of the ending arm, even though another arm
/// stops at an event.
#[trace("TC-3303", "FR-162-AC-8", "FR-216-AC-5")]
#[test]
fn por_footprint_is_global_when_conditional_settling_can_end() {
    let run = format!(
        "sequence Main {{ parallel Both {{ \
         branch work sequence Work {{ {} choice Decide by w visible () {{ \
         case end when {{ true }} sequence End {{ }} \
         case next when {{ false }} sequence Next {{ \
         event Done by w as (done: Boolean) {{ true }}; }} }} }} \
         branch other sequence Other {{ event OtherDone by w as (other: Boolean) {{ true }}; }} }} \
         join all [work, other]; }}",
        attempt("A", "inc", "IncPre, IncPost", "c", "true"),
    );
    let unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", "", &run, "true")),
        &["c"],
    );
    let system = sc_system(&unit.subject("P"));
    let reached = reachable(&system);
    let at = forked(&system, &reached);
    let identities = system
        .transition_identities(&reached[at].state, &mut crate::route::TestRoot::new().exec())
        .expect("attempt identity");
    let attempt = identities
        .iter()
        .find(|identity| identity.kind() == StepKind::Attempt && last(identity) == "A")
        .expect("enabled attempt A");

    let footprint = system.por_footprint(attempt, &crate::route::TestRoot::new().exec()).expect("static POR footprint");
    let global = Location::Protocol(ProtocolLocation::Global);
    assert!(footprint.writes.contains(&global), "{footprint:?}");
    assert!(footprint.reads.contains(&global), "{footprint:?}");
}

/// FR-216-AC-2: in ADR-027 §7, `fork(Both)` writes `ctl` of the root,
/// `left` and `right` and `inst` of `Both`; `join(Both)` reads `inst` of
/// `Both`; `fork`, `join` and `finish` are invisible to `always holds(k.v <=
/// 3)`. Two steps of one branch, at two states, are dependent.
#[trace("TC-661", "FR-216-AC-2")]
#[test]
fn control_steps_touch_only_protocol_locations_and_one_branch_is_dependent() {
    let fill = Cells::new(&(fill_unit("self.v = 0", "") + BOUNDED), &["c"]);
    let subject = fill.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let c = cell(&system, "c");
    let (fork, fork_footprint, s1) = step(&system, &reached, 0, StepKind::Fork, "Both");
    let expected: BTreeSet<Location> = [
        ctl(&root()),
        ctl(&branch("left")),
        ctl(&branch("right")),
        both(),
    ]
    .into_iter()
    .collect();
    assert_eq!(fork_footprint.writes, expected);
    // s3, then s4: `B` first, then `A`; s4 joins.
    let s3 = step(&system, &reached, s1, StepKind::Attempt, "B").2;
    let s4 = step(&system, &reached, s3, StepKind::Attempt, "A").2;
    let (join, join_footprint, s5) = step(&system, &reached, s4, StepKind::Join, "Both");
    assert!(join_footprint.reads.contains(&both()), "{join_footprint:?}");
    let (finish, finish_footprint, _) = step(&system, &reached, s5, StepKind::Finish, "Done");
    let claim = bounded(&fill, &system, "c", &reached[0].state);
    assert_eq!(claim.locations, BTreeSet::from([field(&c, "v")]));
    for (transition, footprint) in [
        (fork, &fork_footprint),
        (join, &join_footprint),
        (finish, &finish_footprint),
    ] {
        assert!(!visible(transition, footprint, &claim), "{transition:?}");
    }

    let run = format!(
        "sequence Main {{ parallel Both {{ branch left sequence L {{ {} {} }} branch right {} }} \
         join all [left, right]; }}",
        touch("TA"),
        touch("TB"),
        touch("TC"),
    );
    let two = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", "", &run, "d")),
        &["c"],
    );
    let subject = two.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let s1 = forked(&system, &reached);
    let (_, first, after) = step(&system, &reached, s1, StepKind::Attempt, "TA");
    let (_, second, _) = step(&system, &reached, after, StepKind::Attempt, "TB");
    assert!(first.writes.contains(&ctl(&branch("left"))));
    assert!(!independent(&first, &second));
    // A step of the other branch is independent of both.
    let (_, other, _) = step(&system, &reached, s1, StepKind::Attempt, "TC");
    assert!(independent(&first, &other) && independent(&second, &other));
}

/// The state of `reached` whose root waits at `join Both` with `a`
/// completed and `b` still at its attempt.
fn one_completed(system: &ProtocolSystem<'_, Sc>, reached: &[Reached]) -> usize {
    let s1 = forked(system, reached);
    step(system, reached, s1, StepKind::Attempt, "TA").2
}

/// FR-216-AC-3: under `join any [a, b] outstanding cancel` the join's write
/// footprint holds the `ctl` of every branch thread, under `outstanding
/// continue` none of theirs. A `receive`'s enabling footprint holds its
/// channel's `queue`; in FR-212's `Chatter` the `send` and `receive` on
/// `ch` are dependent, and `attempt(Done)` and `duplicate(ch, Tx)` are
/// independent. The `receive` is visible by its channel's anchor (FT-5),
/// and `join(Both)`, under `all`, reads both branches' `ctl` (FT-1). `Chatter` is built over this fixture's `Cell`, with `Done`
/// applying `inc` where FR-212's applies `set` to `flag`; its branches,
/// channel premises and nodes are FR-212's.
#[trace("TC-661", "FR-216-AC-3")]
#[test]
fn a_cancelling_join_writes_its_branches_and_a_queue_orders_its_steps() {
    let branches = [branch("a"), branch("b")];
    for (outstanding, cancels, expected_states) in [("cancel", true, 7), ("continue", false, 9)] {
        let run = format!(
            "sequence Main {{ parallel Both {{ branch a {} branch b {} }} \
             join any [a, b] outstanding {outstanding}; }}",
            touch("TA"),
            touch("TB"),
        );
        let unit = Cells::new(
            &(contracts("self.v = 0") + &protocol("P", "", &run, "d")),
            &["c"],
        );
        let subject = unit.subject("P");
        let system = sc_system(&subject);
        let reached = reachable(&system);
        assert_eq!(reached.len(), expected_states, "{outstanding}");
        let at = one_completed(&system, &reached);
        let (_, join, _) = step(&system, &reached, at, StepKind::Join, "Both");
        for thread in &branches {
            assert_eq!(
                join.writes.contains(&ctl(thread)),
                cancels,
                "{outstanding}: {join:?}"
            );
        }
    }

    let chatter = format!(
        "parallel Both {{ branch s sequence Sender {{ send Tx via ch as (tx: Boolean) {{ tx }}; {} }} \
         branch r receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; }} join all [s, r];",
        attempt("Done", "inc", "IncPre, IncPost", "done", "true"),
    );
    let members = "channel ch from w to w carries Boolean \
                   ordering unordered delivery unknown capacity 2 overflow block;";
    let unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("Chatter", members, &chatter, "d")),
        &["c"],
    );
    let subject = unit.subject("Chatter");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(reached.len(), 18);
    let s1 = forked(&system, &reached);
    let queue = Location::Protocol(ProtocolLocation::Queue {
        instance: 0,
        channel: "Chatter::ch".to_owned(),
    });
    let (_, send, sent) = step(&system, &reached, s1, StepKind::Send, "Tx");
    let (received, receive, after_receive) = step(&system, &reached, sent, StepKind::Receive, "Rx");
    assert!(receive.enabling.contains(&queue), "{receive:?}");
    assert!(!independent(&send, &receive));
    // FT-5: a `receive` is visible to an atom that reads its position's
    // anchor naming its channel, and invisible to one naming another.
    let naming = |channel: &str| ClaimReads {
        locations: BTreeSet::new(),
        anchors: BTreeSet::from([AnchorName::Channel(channel.to_owned())]),
    };
    assert!(visible(received, &receive, &naming("Chatter::ch")));
    assert!(!visible(received, &receive, &naming("Chatter::other")));
    // FT-1: a join under `all` reads the control of each branch it joins,
    // whose environments it copies.
    let finished = step(&system, &reached, after_receive, StepKind::Attempt, "Done").2;
    let (_, joined, _) = step(&system, &reached, finished, StepKind::Join, "Both");
    for label in ["s", "r"] {
        assert!(
            joined.reads.contains(&ctl(&root().child("Both", label, 0))),
            "{joined:?}"
        );
    }
    let (_, done, _) = step(&system, &reached, sent, StepKind::Attempt, "Done");
    let duplicates: Vec<Footprint> = reached[sent]
        .steps
        .iter()
        .filter(|(transition, _)| transition.kind() == StepKind::Duplicate)
        .map(|(transition, _)| {
            system
                .footprint(&reached[sent].state, transition, &mut crate::route::TestRoot::new().exec())
                .expect("a footprint")
        })
        .collect();
    assert_eq!(duplicates.len(), 1);
    assert!(
        independent(&done, &duplicates[0]),
        "{done:?} {duplicates:?}"
    );
}

/// FR-216-AC-8: under `join predicate(f) [c, a] outstanding cancel`,
/// `join(Both)` reads and enables on exactly `inst(Both)` and the owning
/// thread's `ctl`, and no model location, binder or branch `ctl`; it is
/// dependent with the `attempt` of `a`, which ends branch `a`, and writes
/// every branch's `ctl` as `join any … outstanding cancel` does.
#[trace("TC-661", "FR-216-AC-8")]
#[test]
fn a_predicate_join_reads_only_its_instance_and_owner() {
    let run = format!(
        "sequence Main {{ parallel Both {{ branch a {} branch b {} branch c {} }} \
         join predicate(f) [c, a] outstanding cancel; }}",
        touch("TA"),
        touch("TB"),
        touch("TC"),
    );
    let function = "function f using v(x: Boolean, y: Boolean): Boolean pure { x and not y }\n";
    let unit = Cells::new(
        &(contracts("self.v = 0") + function + &protocol("P", "", &run, "d")),
        &["c"],
    );
    let subject = unit.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let s1 = forked(&system, &reached);
    let (_, attempt_a, after_a) = step(&system, &reached, s1, StepKind::Attempt, "TA");
    let (_, join, _) = step(&system, &reached, after_a, StepKind::Join, "Both");
    let expected = BTreeSet::from([both(), ctl(&root())]);
    assert_eq!(join.reads, expected, "{join:?}");
    assert_eq!(join.enabling, expected, "{join:?}");
    // The writes are those of `join any … outstanding cancel` (FR-216-AC-3).
    let any_run = run.replace(
        "join predicate(f) [c, a] outstanding cancel",
        "join any [c, a] outstanding cancel",
    );
    let any_unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", "", &any_run, "d")),
        &["c"],
    );
    let any_subject = any_unit.subject("P");
    let any_system = sc_system(&any_subject);
    let any_reached = reachable(&any_system);
    let any_s1 = forked(&any_system, &any_reached);
    let after_any_a = step(&any_system, &any_reached, any_s1, StepKind::Attempt, "TA").2;
    let (_, any_join, _) = step(
        &any_system,
        &any_reached,
        after_any_a,
        StepKind::Join,
        "Both",
    );
    assert_eq!(join.writes, any_join.writes, "{join:?} {any_join:?}");
    assert!(!independent(&join, &attempt_a), "{join:?} {attempt_a:?}");
}

/// FR-216-AC-5: an attempt of `nudge(peer)`, the AC's `bump(by)` (`bump`
/// is this fixture's parameterless operation, and `by` is a keyword of the
/// attempt form), on receiver `c` with reference
/// argument `d`, whose precondition reads `c.v`, whose postcondition reads
/// `pre(d.w)` and whose binder constraint reads binder `a`, has an enabling
/// footprint of exactly (`c`, `v`), (`d`, `w`), the membership of `c` and of
/// `d`, `bind` of `a` and its own `ctl`; a `duplicate(ch, Tx)` step's
/// enabling footprint is exactly `queue(ch)` of its instance. Each protocol
/// location is a `Location::Protocol`.
#[trace("TC-661", "FR-216-AC-5")]
#[test]
fn an_enabling_footprint_holds_exactly_what_enables_the_step() {
    let bump = "pre ByPre using v on M::Cell::nudge { self.v < 3 }\n\
                post ByPost using v on M::Cell::nudge { self.v >= pre(peer.w) }\n";
    let run = "sequence Main { event E by w as (a: Boolean) { a }; \
               attempt X by w on M::Cell::nudge contracts [ByPre, ByPost] as (x: Boolean) { a }; }";
    let unit = Cells::new(
        &(contracts("self.v = 0") + bump + &protocol("P", "", run, "d")),
        &["c", "d"],
    );
    let subject = unit.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(reached.len(), 16);
    let (c, d) = (cell(&system, "c"), cell(&system, "d"));
    let bound = step(&system, &reached, 0, StepKind::Event, "E").2;
    // One identity, with one step per post-state of `c.v`.
    let on_c_with_d: Vec<(&ProtocolTransition, Footprint)> =
        steps(&system, &reached, bound, StepKind::Attempt, "X")
            .into_iter()
            .map(|(transition, footprint, _)| (transition, footprint))
            .filter(|(_, footprint)| {
                footprint.writes.contains(&field(&c, "v"))
                    && footprint.reads.contains(&field(&d, "w"))
            })
            .collect();
    let (identity, footprint) = on_c_with_d
        .first()
        .cloned()
        .expect("an attempt on c with d");
    assert!(
        on_c_with_d.iter().all(|(other, _)| **other == *identity),
        "{on_c_with_d:?}"
    );
    let binder = Location::Protocol(ProtocolLocation::Binder {
        node: "Main/E".to_owned(),
        thread: root(),
    });
    let expected: BTreeSet<Location> = [
        field(&c, "v"),
        field(&d, "w"),
        member(&c),
        member(&d),
        binder,
        ctl(&root()),
    ]
    .into_iter()
    .collect();
    assert_eq!(footprint.enabling, expected);

    let members = "channel ch from w to w carries Boolean \
                   ordering unordered delivery unknown capacity 2 overflow block;";
    let run = "sequence Main { send Tx via ch as (tx: Boolean) { tx }; }";
    let unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", members, run, "d")),
        &["c"],
    );
    let subject = unit.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(reached.len(), 5);
    let (send, sending, sent) = step(&system, &reached, 0, StepKind::Send, "Tx");
    let naming = |channel: &str| ClaimReads {
        locations: BTreeSet::new(),
        anchors: BTreeSet::from([AnchorName::Channel(channel.to_owned())]),
    };
    assert!(visible(send, &sending, &naming("P::ch")));
    assert!(!visible(send, &sending, &naming("P::other")));
    let duplicate: &ProtocolTransition = reached[sent]
        .steps
        .iter()
        .map(|(transition, _)| transition)
        .find(|transition| transition.kind() == StepKind::Duplicate)
        .expect("a duplicate step");
    let state: &ProtocolState<Sc> = &reached[sent].state;
    let footprint = system.footprint(state, duplicate, &mut crate::route::TestRoot::new().exec()).expect("a footprint");
    let queue = Location::Protocol(ProtocolLocation::Queue {
        instance: 0,
        channel: "P::ch".to_owned(),
    });
    assert_eq!(footprint.enabling, BTreeSet::from([queue]));
}

/// ADR-027 FT-1: the step that ends a branch writes that branch's
/// disposition in its parallel instance, so the ends of two sibling branches
/// are independent while each meets the join that reads the whole record;
/// the step that ends the last running branch of an instance whose join has
/// settled writes the whole record, which it removes; a step of a thread
/// the state does not hold has no footprint.
#[trace("TC-661")]
#[test]
fn a_branch_end_writes_its_own_disposition() {
    let fill = Cells::new(&fill_unit("self.v <= 1", ""), &["c"]);
    let subject = fill.subject("Fill");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let s1 = forked(&system, &reached);
    let (attempt_a, a, s2) = step(&system, &reached, s1, StepKind::Attempt, "A");
    let left = Location::Protocol(ProtocolLocation::Branch {
        instance: ParallelInstance {
            parent: root(),
            node: "Main/Both".to_owned(),
            ordinal: 0,
        },
        label: "left".to_owned(),
    });
    assert!(a.writes.contains(&left), "{a:?}");
    assert!(left.meets(&both()) && !left.meets(&ctl(&branch("left"))));
    // From s2, `A`'s thread has completed: its step is no step of s2.
    assert!(system.footprint(&reached[s2].state, attempt_a, &mut crate::route::TestRoot::new().exec()).is_err());

    // Under `outstanding continue`, the step that ends the last running
    // branch after the join has settled removes the instance, so it writes
    // the whole record.
    let run = format!(
        "sequence Main {{ parallel Both {{ branch a {} branch b {} }} \
         join any [a, b] outstanding continue; }}",
        touch("TA"),
        touch("TB"),
    );
    let unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", "", &run, "d")),
        &["c"],
    );
    let subject = unit.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let ended = one_completed(&system, &reached);
    let joined = step(&system, &reached, ended, StepKind::Join, "Both").2;
    let (_, last_branch, _) = step(&system, &reached, joined, StepKind::Attempt, "TB");
    assert!(last_branch.writes.contains(&both()), "{last_branch:?}");
    let (_, early, _) = step(&system, &reached, ended, StepKind::Attempt, "TB");
    assert!(!early.writes.contains(&both()), "{early:?}");
}

/// ADR-027 FT-1: an attempt's model reads are those of the clauses its
/// `contracts` select. `setTwo` with `TwoPre` reads (`c`, `v`); with only
/// `TwoPost`, whose post-state read of `v` lies inside its frame, it reads
/// `c`'s membership alone.
#[trace("TC-661")]
#[test]
fn an_attempt_reads_only_the_clauses_it_selects() {
    let reads = |selected: &str| {
        let run = format!(
            "sequence Main {{ {} }}",
            attempt("B", "setTwo", selected, "b", "true")
        );
        let unit = Cells::new(
            &(contracts("self.v = 0") + &protocol("P", "", &run, "d")),
            &["c"],
        );
        let subject = unit.subject("P");
        let system = sc_system(&subject);
        let reached = reachable(&system);
        let c = cell(&system, "c");
        let (_, footprint, _) = step(&system, &reached, 0, StepKind::Attempt, "B");
        let model: BTreeSet<Location> = footprint
            .reads
            .into_iter()
            .filter(|location| !matches!(location, Location::Protocol(_)))
            .collect();
        (model, c)
    };
    let (both_clauses, c) = reads("TwoPre, TwoPost");
    assert_eq!(both_clauses, BTreeSet::from([field(&c, "v"), member(&c)]));
    let (post_only, c) = reads("TwoPost");
    assert_eq!(post_only, BTreeSet::from([member(&c)]));
}

/// FR-216 and ADR-027 FT-4: over every protocol fixture of TC-661, every
/// pair of steps the footprints report independent commutes. Replicated
/// roles (an event `by` a role beside a branch that writes what an `until`
/// reads, and a `scope` role) and `activation on each` run beside them. Among them, a
/// `repeat` re-forks `parallel Both` while a branch of the earlier instance
/// still runs under `outstanding continue`: the fork's ordinal depends on
/// whether that branch has ended, so the fork reads the earlier instance.
/// Two more read binders through their environments (PS-5): a re-forked
/// branch reads its own copy of a binder its parent gained at an `all`
/// join, and a binder is copied up through two nested `all` joins to the
/// root while a sibling branch reads its own copy of the root's binder. One
/// more holds a `fence` in each branch. Three run ADR-027 §7.1's
/// compensation: a registration, its activation and its compensation
/// thread's `cattempt` and `cend`, beside a branch that keeps stepping.
#[trace("TC-661")]
#[test]
fn every_independent_pair_of_steps_commutes() {
    let parallel = |members: &str| format!("join any [a, b] outstanding {members}");
    let two_touch_left = format!(
        "sequence Main {{ parallel Both {{ branch left sequence L {{ {} {} }} branch right {} }} \
         join all [left, right]; }}",
        touch("TA"),
        touch("TB"),
        touch("TC"),
    );
    let join_any = |outstanding: &str| {
        format!(
            "sequence Main {{ parallel Both {{ branch a {} branch b {} }} {}; }}",
            touch("TA"),
            touch("TB"),
            parallel(outstanding),
        )
    };
    let refork = format!(
        "sequence Main {{ repeat Loop by w visible () max 2 while {{ true }} sequence Body {{ \
         parallel Both {{ branch a {} branch b sequence S {{ {} {} }} }} {}; }} \
         exhausted sequence Out {{ }} }}",
        touch("TA"),
        touch("TB"),
        touch("TC"),
        parallel("continue"),
    );
    let chatter = format!(
        "parallel Both {{ branch s sequence Sender {{ send Tx via ch as (tx: Boolean) {{ tx }}; {} }} \
         branch r receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; }} join all [s, r];",
        attempt("Done", "inc", "IncPre, IncPost", "done", "true"),
    );
    let channel = "channel ch from w to w carries Boolean \
                   ordering unordered delivery unknown capacity 2 overflow block;";
    // Binder environments (PS-5): each `u` of a re-forked `Q` reads its own
    // copy of `a`, which the root gained at `join(P)`.
    let environments = format!(
        "sequence Main {{ repeat Loop by w visible () max 2 while {{ true }} sequence Body {{ \
         parallel P {{ branch left event A1 by w as (a: Boolean) {{ true }}; branch right {} }} \
         join all [left, right]; \
         parallel Q {{ branch u sequence U {{ {} check Ck using v {{ a }}; }} branch v {} }} \
         join any [u, v] outstanding continue; }} exhausted sequence Out {{ }} }}",
        touch("B1"),
        touch("U1"),
        touch("V1"),
    );
    // An inner all-joined branch's binder, copied up by two joins and read
    // by the root, beside a sibling branch that reads its own copy of `f`.
    let nested = format!(
        "sequence Main {{ event F by w as (f: Boolean) {{ true }}; \
         parallel Both {{ branch left sequence L {{ parallel R {{ \
         branch x event X by w as (x: Boolean) {{ f }}; branch y {} }} join all [x, y]; {} }} \
         branch right {} }} join all [left, right]; {} }}",
        touch("Y"),
        touch("L2"),
        attempt("B", "touch", "TouchPre", "b", "f"),
        attempt("C", "touch", "TouchPre", "cc", "x or not x"),
    );
    // A fence in each branch (SE-5).
    let fenced = format!(
        "parallel Both {{ branch l sequence L {{ fence Fl ordering seq_cst; {} }} \
         branch r sequence R {{ fence Fr ordering acquire; {} }} }} join all [l, r];",
        touch("TA"),
        touch("TB"),
    );
    let role_run = format!(
        "parallel Both {{ branch a event E by r as (e: Boolean) {{ e }}; \
         branch b {} }} join all [a, b];",
        attempt("I", "inc", "IncPre, IncPost", "i", "true"),
    );
    let units: Vec<(String, &str, Vec<&'static str>)> = vec![
        (fill_unit("self.v = 0", ""), "Fill", vec!["c"]),
        (fill_unit("self.v = 0", ""), "Fill", vec!["c", "d"]),
        (fill_unit("self.v <= 1", ""), "Fill", vec!["c", "d"]),
        (
            contracts("self.v = 0") + &protocol("P", "", &two_touch_left, "d"),
            "P",
            vec!["c"],
        ),
        (
            contracts("self.v = 0") + &protocol("P", "", &join_any("cancel"), "d"),
            "P",
            vec!["c"],
        ),
        (
            contracts("self.v = 0") + &protocol("P", "", &join_any("continue"), "d"),
            "P",
            vec!["c"],
        ),
        (
            contracts("self.v = 0") + &protocol("P", "", &refork, "d"),
            "P",
            vec!["c"],
        ),
        (
            contracts("self.v = 0") + &protocol("Chatter", channel, &chatter, "d"),
            "Chatter",
            vec!["c"],
        ),
        (
            contracts("self.v = 0")
                + "pre ByPre using v on M::Cell::nudge { self.v < 3 }\n\
                   post ByPost using v on M::Cell::nudge { self.v >= pre(peer.w) }\n"
                + &protocol(
                    "P",
                    "",
                    &format!(
                        "parallel Both {{ branch a sequence A {{ event E by w as (a: Boolean) {{ a }}; \
                         attempt X by w on M::Cell::nudge contracts [ByPre, ByPost] as (x: Boolean) {{ a }}; }} \
                         branch b {} }} join all [a, b];",
                        touch("TB")
                    ),
                    "d",
                ),
            "P",
            vec!["c", "d"],
        ),
        (
            contracts("self.v = 0") + &protocol("P", "", &environments, "d"),
            "P",
            vec!["c"],
        ),
        (
            contracts("self.v = 0") + &protocol("P", "", &nested, "d"),
            "P",
            vec!["c"],
        ),
        (
            contracts("self.v = 0") + &protocol("P", "", &fenced, "d"),
            "P",
            vec!["c"],
        ),
        // ADR-027 §7.1's `Pay`; its effect and failure twice in a `repeat`,
        // so a second registration and activation race the first thread's
        // `cend`; and branch `settle` beside branch `pay`, whose `touch`
        // runs beside the compensation thread (CP-1 to CP-5, FT-1).
        (compensation::pay("true"), "Pay", vec!["c"]),
        (compensation::twice(), "Pay", vec!["c"]),
        (compensation::settled(&touch("TS")), "Pay", vec!["c"]),
        (compensation::crosswise(), "Pay", vec!["c"]),
        // Replicated roles: `E` is taken `by` an instance of `r` beside a
        // branch that writes what `until(p)` reads, under `until` and
        // `scope` lifetimes; and `activation on each`, whose `activate`
        // steps race the finish of the instances they leave room for.
        (
            roles::unit(
                roles::ORIGIN,
                &roles::role(2, "until(r.v >= 1)"),
                "",
                &role_run,
            ),
            "R",
            vec!["c", "d"],
        ),
        (
            roles::unit(roles::ORIGIN, &roles::role(2, "scope"), "", &role_run),
            "R",
            vec!["c", "d"],
        ),
        (
            roles::unit(
                roles::EACH,
                "",
                "",
                &format!("sequence Main {{ {} }}", touch("T")),
            ),
            "R",
            vec!["c"],
        ),
    ];
    let expected_states = [
        7, 18, 24, 9, 7, 9, 58, 18, 33, 136, 32, 12, 17, 202, 63, 1537, 45, 33, 27,
    ];
    assert_eq!(units.len(), expected_states.len());
    let mut total = 0;
    for (index, (body, name, keys)) in units.iter().enumerate() {
        let unit = Cells::new(body, keys);
        let subject = unit.subject(name);
        let system = sc_system(&subject);
        let reached = reachable(&system);
        assert_eq!(reached.len(), expected_states[index], "{body}");
        let pairs = commuting_pairs(&system, &reached);
        let checked = pairs.len();
        // Beside the compensation thread, its `cattempt` and `cend` commute
        // with the steps of another branch.
        if index == 14 {
            for kind in [StepKind::CAttempt, StepKind::CEnd] {
                assert!(
                    pairs
                        .iter()
                        .any(|(first, second)| *first == kind || *second == kind),
                    "{kind:?} in {pairs:?}"
                );
            }
        }
        // Replicated roles and activation have independent pairs of their
        // own: a step `by` a role beside the other branch, and an
        // `activate` beside the steps of a live instance.
        if index == 16 || index == 17 {
            assert!(
                pairs.iter().any(|(first, second)| {
                    [StepKind::Spawn, StepKind::Retire].contains(first)
                        || [StepKind::Spawn, StepKind::Retire].contains(second)
                }),
                "{pairs:?}"
            );
        }
        if index == 18 {
            assert!(
                pairs
                    .iter()
                    .any(|(first, second)| *first == StepKind::Activate
                        || *second == StepKind::Activate),
                "{pairs:?}"
            );
        }
        // The re-forking `repeat`, the environment fixtures and the
        // settled `Pay` have independent pairs of their own.
        assert!(
            ![6, 9, 10, 11, 14, 16, 17, 18].contains(&index) || checked > 0,
            "{body}"
        );
        total += checked;
    }
    assert!(total > 0);
}

/// ADR-027 FT-3 and PB-2: an `event` whose record type holds a reference
/// lists its records over the state's objects, so its enabling footprint
/// reads the membership of every population; a step's settling reads the
/// binders of the guards it passes, which do not enable it; and a `send`
/// and a `duplicate` are visible to an atom that reads their position's
/// anchor naming their channel, and a `send` invisible to one naming
/// another channel.
#[trace("TC-661")]
#[test]
fn records_guards_and_channel_anchors_are_read() {
    let run = format!(
        "sequence Main {{ event F by w as (f: Boolean) {{ true }}; event E by w as (e: M::Cell) {{ true }}; \
         {} choice Pick by w visible (f) {{ case yes when {{ f }} {} case no when {{ not f }} {} }} }}",
        touch("T"),
        touch("Y"),
        touch("N"),
    );
    let unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", "", &run, "d")),
        &["c"],
    );
    let subject = unit.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(reached.len(), 9);
    let bound = steps(&system, &reached, 0, StepKind::Event, "F")[0].2;
    let any_cell = Location::AnyMembership {
        population: key("cells"),
    };
    let (_, event, listed) = step(&system, &reached, bound, StepKind::Event, "E");
    assert!(event.enabling.contains(&any_cell), "{event:?}");
    let (_, touched, _) = step(&system, &reached, listed, StepKind::Attempt, "T");
    let guard = Location::Protocol(ProtocolLocation::Binder {
        node: "Main/F".to_owned(),
        thread: root(),
    });
    assert!(touched.reads.contains(&guard), "{touched:?}");
    assert!(!touched.enabling.contains(&guard), "{touched:?}");

    let members = "channel ch from w to w carries Boolean \
                   ordering unordered delivery unknown capacity 2 overflow block;";
    let run = "sequence Main { send Tx via ch as (tx: Boolean) { tx }; }";
    let unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", members, run, "d")),
        &["c"],
    );
    let subject = unit.subject("P");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(reached.len(), 5);
    let (send, sending, sent) = step(&system, &reached, 0, StepKind::Send, "Tx");
    let naming = |channel: &str| ClaimReads {
        locations: BTreeSet::new(),
        anchors: BTreeSet::from([AnchorName::Channel(channel.to_owned())]),
    };
    assert!(visible(send, &sending, &naming("P::ch")));
    assert!(!visible(send, &sending, &naming("P::other")));
    let (duplicate, _) = reached[sent]
        .steps
        .iter()
        .find(|(transition, _)| transition.kind() == StepKind::Duplicate)
        .expect("a duplicate step");
    let footprint = system
        .footprint(&reached[sent].state, duplicate, &mut crate::route::TestRoot::new().exec())
        .expect("a footprint");
    let mut claim = ClaimReads::default();
    assert!(!visible(duplicate, &footprint, &claim));
    claim
        .anchors
        .insert(AnchorName::Channel("P::ch".to_owned()));
    assert!(visible(duplicate, &footprint, &claim));
}

/// Concrete duplicate/lose loops retain fresh delivery indices. A direct
/// search refuses at its explicit state cap; the checker's cycle policy
/// closes the same fixture at its measured five canonical states.
#[trace("FR-126-AC-23", "FR-126-AC-24", "FR-1097-AC-16")]
#[test]
fn concrete_unknown_delivery_reachability_stops_at_its_state_budget() {
    let members = "channel ch from w to w carries Boolean \
                   ordering unordered delivery unknown capacity 2 overflow block;";
    let run = "sequence Main { send Tx via ch as (tx: Boolean) { tx }; }";
    let unit = Cells::new(
        &(contracts("self.v = 0") + &protocol("P", members, run, "d")),
        &["c"],
    );
    let subject = unit.subject("P");
    let model = ModelSystem::new(subject.model.simulation.clone(), &mut crate::route::TestRoot::new().exec()).expect("the subject admits");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let concrete =
        ProtocolSystem::new(model, &subject, Sc, &mut exec).expect("the concrete system builds");
    let initial = concrete
        .try_initial(&mut exec)
        .expect("initial states settle")
        .into_iter()
        .next()
        .expect("one initial state");
    let sent = concrete
        .successors(&initial, &mut exec)
        .expect("send expands")
        .successors
        .into_iter()
        .find(|(transition, _)| transition.kind() == StepKind::Send)
        .expect("the send is enabled")
        .1;
    let successors = concrete.successors(&sent, &mut exec).expect("the sent state expands");
    for kind in [StepKind::Duplicate, StepKind::Lose] {
        assert!(
            successors
                .successors
                .iter()
                .any(|(step, _)| step.kind() == kind),
            "{kind:?} is enabled"
        );
    }
    for worker_limit in [1, 4] {
        assert_eq!(
            concrete
                .reachable(
                    std::num::NonZeroUsize::new(worker_limit).expect("positive"),
                    16,
                    &|| root.exec(),
                )
                .err(),
            Some(ReachRefusal::Limit(Limit::States(16))),
            "{worker_limit} workers"
        );
    }
    let canonical = concrete.with_cycle_keys(BTreeSet::new());
    let serial = canonical
        .reachable(std::num::NonZeroUsize::MIN, 5, &|| root.exec())
        .expect("the serial graph fits exactly");
    assert_eq!(serial.states.len(), 5);
    assert_eq!(serial.workers, 1);
    assert!(serial
        .states
        .iter()
        .flat_map(|state| &state.steps)
        .any(|(step, _)| step.send_record().is_some()));
    for (index, state) in serial.states.iter().enumerate().skip(1) {
        let first_parent = serial.states[..index]
            .iter()
            .enumerate()
            .find_map(|(parent, source)| {
                source.steps.iter().find_map(|(step, target)| {
                    (*target == index).then(|| (parent, step.clone()))
                })
            });
        assert!(first_parent.is_some());
        assert_eq!(state.parent, first_parent);
    }
    for worker_limit in [1, 2, 4] {
        let workers = std::num::NonZeroUsize::new(worker_limit).expect("positive");
        let reached = canonical
            .reachable(workers, 5, &|| root.exec())
            .expect("the finite graph fits exactly");
        assert_eq!(reached.states.len(), serial.states.len());
        if worker_limit > 1 {
            assert!(reached.workers > 1, "the fixture has a parallel frontier");
        }
        for (actual, expected) in reached.states.iter().zip(&serial.states) {
            assert_eq!(actual.key, expected.key);
            assert_eq!(actual.steps, expected.steps);
            assert_eq!(actual.parent, expected.parent);
            for ((actual, _), (expected, _)) in actual.steps.iter().zip(&expected.steps) {
                assert_eq!(actual.send_record(), expected.send_record());
                assert_eq!(actual.delivery(), expected.delivery());
            }
        }
        assert_eq!(
            canonical.reachable(workers, 4, &|| root.exec()).err(),
            Some(ReachRefusal::Limit(Limit::States(4))),
            "{worker_limit} workers"
        );
    }
}

/// The footprint of the `kind` step of `reached[at]` that names `object`
/// (a `spawn` or `retire`), and the state it reaches.
fn role_step(
    system: &ProtocolSystem<'_, Sc>,
    reached: &[Reached],
    at: usize,
    kind: StepKind,
    object: &ObjectReference,
) -> (Footprint, usize) {
    let found: Vec<(Footprint, usize)> = reached[at]
        .steps
        .iter()
        .filter(|(step, _)| {
            step.kind() == kind
                && step
                    .role_instance()
                    .is_some_and(|(_, named, _)| named == object)
        })
        .map(|(step, next)| {
            (
                system
                    .footprint(&reached[at].state, step, &mut crate::route::TestRoot::new().exec())
                    .expect("a footprint"),
                *next,
            )
        })
        .collect();
    assert_eq!(found.len(), 1, "one {kind:?} from {at}");
    found.into_iter().next().expect("one step")
}

/// ADR-027 FT-3: a `retire` predicate reads the field on every object of the
/// subject's universe, among them `d`, which no state holds yet, so a write
/// of (`d`, `v`) by a transition on a later-created `d` is dependent with it.
#[trace("TC-661")]
#[test]
fn a_predicate_read_includes_a_universe_key_no_state_holds() {
    let body = roles::unit(
        roles::ORIGIN,
        &roles::role(1, "until(r.v >= 0)"),
        "",
        "sequence Main { event E by r as (e: Boolean) { true }; }",
    );
    let mut unit = Cells::new(&body, &["c"]);
    unit.keys.push("d");
    let subject = unit.subject("R");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let (c, d) = (cell(&system, "c"), cell(&system, "d"));
    let (_, spawned) = role_step(&system, &reached, 0, StepKind::Spawn, &c);
    let (retire, _) = role_step(&system, &reached, spawned, StepKind::Retire, &c);
    for expected in [field(&c, "v"), field(&d, "v")] {
        assert!(retire.reads.contains(&expected), "{expected:?}");
        assert!(retire.enabling.contains(&expected), "{expected:?}");
    }
    let writer = Footprint {
        reads: BTreeSet::new(),
        writes: BTreeSet::from([field(&d, "v")]),
        enabling: BTreeSet::new(),
    };
    assert!(!independent(&retire, &writer));
}

/// FR-216-AC-6 (TC-661): a `retire` predicate `r.v >= 0` over the replicated
/// role `r` of `Cell`, which declares `v`, with universe `{c, d}`, has a
/// read footprint holding (`c`, `v`), (`d`, `v`) and `role(r)`; a writer of
/// (`d`, `v`) is dependent with `retire(r, c)`; a predicate that also reads
/// `lookup<M::Cell>(M::cells, j)`, with `j` a protocol capture of type
/// `Reference<M::Cell>`, holds the membership of `cells`; a `send` from a
/// replicated role reads `role(r)` and is dependent with a `spawn` of that
/// role; an `activate` under the guard `x > 0` over a `Level` binder `x` has
/// an enabling footprint holding no model location.
///
/// Partial: Remaining work: QSL-968. One clause of FR-216-AC-6 is not tested
/// because it cannot run yet: a record-binder guard (record triggers refuse
/// `UnenumerableRecord`, so the binder here is the `Int` range `Level`). The
/// criterion id is therefore not cited; only the test case is.
#[trace("TC-661")]
#[test]
fn predicate_reads_are_the_fields_of_the_universe_and_a_role_read_orders_spawns() {
    let body = roles::unit(
        roles::ORIGIN,
        &roles::role(2, "until(r.v >= 0)"),
        "",
        "sequence Main { event E by r as (e: Boolean) { true }; }",
    );
    let unit = Cells::new(&body, &["c", "d"]);
    let subject = unit.subject("R");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let (c, d) = (cell(&system, "c"), cell(&system, "d"));
    let (_, spawned) = role_step(&system, &reached, 0, StepKind::Spawn, &c);
    let (retire, _) = role_step(&system, &reached, spawned, StepKind::Retire, &c);
    let role = Location::Protocol(ProtocolLocation::Role {
        instance: 0,
        role: "r".to_owned(),
    });
    for expected in [field(&c, "v"), field(&d, "v"), role.clone()] {
        assert!(retire.reads.contains(&expected), "{expected:?}");
    }
    let writer = Footprint {
        reads: BTreeSet::new(),
        writes: BTreeSet::from([field(&d, "v")]),
        enabling: BTreeSet::new(),
    };
    assert!(!independent(&retire, &writer));

    // The predicate's `lookup` over the named population `M::cells` reads
    // the membership of `cells`.
    let body = roles::with_captures(
        &roles::unit(
            roles::ORIGIN,
            &roles::role(
                2,
                "until(r.v >= 0 and present(lookup<M::Cell>(M::cells, j) absent empty))",
            ),
            "",
            "sequence Main { event E by r as (e: Boolean) { true }; }",
        ),
        "capture j: Reference<M::Cell> = k;",
    );
    let unit = Cells::new(&body, &["c", "d"]);
    let subject = unit.subject("R");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let c = cell(&system, "c");
    let (_, spawned) = role_step(&system, &reached, 0, StepKind::Spawn, &c);
    let (looked_up, _) = role_step(&system, &reached, spawned, StepKind::Retire, &c);
    let cells = key("cells");
    assert!(
        looked_up.reads.iter().any(|location| matches!(
            location,
            Location::Membership { population, .. } | Location::AnyMembership { population }
                if *population == cells
        )),
        "{:?}",
        looked_up.reads
    );

    // A `send` by an instance of `r` reads `role(r)`; a `spawn` of the other
    // cell writes it.
    let channel = "channel ch from r to w carries Boolean ordering unordered \
                   delivery exactly-once-premise capacity 1 overflow block;";
    let body = roles::unit(
        roles::ORIGIN,
        &roles::role(2, "workflow"),
        channel,
        "sequence Main { send Tx via ch as (tx: Boolean) { tx }; }",
    );
    let unit = Cells::new(&body, &["c", "d"]);
    let subject = unit.subject("R");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let (c, d) = (cell(&system, "c"), cell(&system, "d"));
    let (_, spawned) = role_step(&system, &reached, 0, StepKind::Spawn, &c);
    let (send, sending, _) = step(&system, &reached, spawned, StepKind::Send, "Tx");
    let _ = send;
    let (spawn, _) = role_step(&system, &reached, spawned, StepKind::Spawn, &d);
    assert!(sending.reads.contains(&role));
    assert!(!independent(&sending, &spawn));

    // The guard of an `activate` reads no model state. The fixture's record
    // types are not enumerable as triggers (`UnenumerableRecord`, Remaining
    // work: QSL-968), so the binder is the `Int` range `Level`.
    let body = roles::unit(
        "on each (x: M::Level) when (x > 0)",
        "",
        "",
        "sequence Main { event E by w as (e: Boolean) { true }; }",
    );
    let unit = Cells::new(&body, &["c"]);
    let subject = unit.subject("R");
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let (activate, _) = &reached[0].steps[0];
    assert_eq!(activate.kind(), StepKind::Activate);
    let activating = system
        .footprint(&reached[0].state, activate, &mut crate::route::TestRoot::new().exec())
        .expect("a footprint");
    assert!(
        activating
            .enabling
            .iter()
            .all(|location| matches!(location, Location::Protocol(_))),
        "{:?}",
        activating.enabling
    );
}
