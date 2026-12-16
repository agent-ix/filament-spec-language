// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock collection size over actual snapshot and successor shapes.

use super::*;
use filament_exact::{
    Cancel, Charge, ChargePoint, LimitKind, Meter, ReservationDenied, Value, WorkScope,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{GuardedStep, ModelKeyBudget, ModelRestoreBudget, ModelSimState};
use fsl_eval::simulation::StateKey;
use fsl_semantics::model::observation::{AdmissionFailure, PathStep};
use std::collections::BTreeSet;

const SIZE_OPERATIONS: [&str; 3] = ["work", "tick", "reply"];

struct CallerBudget {
    meter: Meter,
    remaining_bytes: usize,
}

impl CallerBudget {
    fn new(scope: &WorkScope) -> Self {
        Self {
            meter: scope.meter(),
            remaining_bytes: 4 * 1024 * 1024,
        }
    }
}

impl filament_exact::Reservation for CallerBudget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.remaining_bytes = self
            .remaining_bytes
            .checked_sub(bytes)
            .ok_or(ReservationDenied)?;
        Ok(())
    }
}

impl filament_exact::IntegerDecimalBudget for CallerBudget {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
            .map_err(|_| ReservationDenied)
    }
}

impl ModelKeyBudget for CallerBudget {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.meter
            .charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, value.magnitude_bits()),
            )
            .map_err(|_| ReservationDenied)
    }
}

impl ModelRestoreBudget for CallerBudget {
    fn meter(&mut self) -> &mut Meter {
        &mut self.meter
    }
}

fn with_routes<R: Eq + std::fmt::Debug>(
    world: &World,
    use_snapshot: bool,
    check: impl Fn(&ModelSystem<'_>, &mut CallerBudget, &Cancel) -> R,
) -> R {
    fn run<R>(
        mut request: ModelSimulationRequest<'_>,
        use_snapshot: bool,
        check: impl Fn(&ModelSystem<'_>, &mut CallerBudget, &Cancel) -> R,
    ) -> R {
        if !use_snapshot {
            request.initial.clear();
        }
        let scope = WorkScope::new(METER);
        let cancel = Cancel::new();
        let system = ModelSystem::new_with_work_scope(request, scope.clone(), &cancel)
            .expect("the clock-size subject admits");
        check(&system, &mut CallerBudget::new(&scope), &cancel)
    }
    let source = run(
        model_request(world, &["c"], 1_000_000, METER),
        use_snapshot,
        &check,
    );
    with_bare(world, |bare| {
        let input = fsl_eval::simulation::model::PackageModelInput::of(
            &bare,
            &world.packages,
            ModelNormalizationLimits::default(),
        )
        .expect("the strict package supplies the clock-size subject");
        let package = run(
            ModelSimulationRequest {
                input: input.input(),
                ..model_request(world, &["c"], 1_000_000, METER)
            },
            use_snapshot,
            &check,
        );
        assert_eq!(source, package);
    });
    source
}

fn checked_subject<'s, 'a>(system: &'s ModelSystem<'a>) -> TimedSystem<'s, 'a> {
    let [model] = system.input().timed_models else {
        panic!("one original timed model")
    };
    TimedSystem::new(system, model.model()).expect("the original timed subject admits")
}

fn guards(size: &str, presence: &str) -> String {
    let body = SIZE_OPERATIONS
        .iter()
        .enumerate()
        .map(|(count, op)| {
            format!("pre Size{count} using v on M::Call::{op} {{ {presence}{size} = {count} }}\n")
        })
        .collect::<String>();
    only(&SIZE_OPERATIONS, &body)
}

fn assert_operation(step: &GuardedStep, operation: &str) {
    assert!(
        step.operation().contains(&format!("Call/{operation}\"")),
        "expected {operation}, got {:?}",
        step.transition()
    );
    assert_eq!(step.receiver().object().as_str(), "c");
}

fn run_steps(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    budget: &mut CallerBudget,
    cancel: &Cancel,
) -> Result<Vec<(GuardedStep, TimedState)>, TimedStop> {
    let (steps, refusal) = timed
        .steps_with_budget_and_findings(state, IdentityLimits::default(), budget, cancel)
        .expect("original caller admission");
    assert!(refusal.is_none(), "the timed step is refused: {refusal:?}");
    steps.map(|steps| steps.expect("complete concrete steps"))
}

fn exact_size_step(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    count: usize,
    budget: &mut CallerBudget,
    cancel: &Cancel,
) -> (ModelTransition, StateKey) {
    let [(step, after)] = run_steps(timed, state, budget, cancel)
        .expect("clock size is defined")
        .try_into()
        .unwrap_or_else(|steps: Vec<_>| panic!("expected one step for size {count}: {steps:?}"));
    assert_operation(&step, SIZE_OPERATIONS[count]);
    let before_key = timed.state_key(state).unwrap();
    assert_eq!(timed.state_key(&after).unwrap(), before_key);
    (step.transition().clone(), before_key)
}

fn raw_clock() -> Json {
    json!({"tuple": {"type": CLOCK, "components": []}})
}

fn timer(n: usize, clocks: Option<usize>) -> Json {
    let mut record = json!({"record": {"type": ident("Timer"), "fields": {
        "n": {"integer": n.to_string()}
    }}});
    if let Some(length) = clocks {
        record["record"]["fields"]["ys"] = json!({"sequence": vec![raw_clock(); length]});
    }
    record
}

fn flat_collection_world(optional: bool) -> World {
    let mut document: Json = serde_json::from_slice(&cells_document(
        vec![],
        vec![("q", CLOCK.to_owned(), Some(shape(Some(2), true, false)))],
        &[],
        &[],
    ))
    .unwrap();
    if optional {
        let field = document["types"][1]["fields"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|field| field["name"] == "q")
            .unwrap();
        field["presence"] = json!("optional");
    }
    world_holding(
        ungranted(
            document.to_string().into_bytes(),
            &["phase", "inflight", "late", "x"],
        ),
        "",
        &guards("size(self.q)", ""),
        json!({"t": timer(0, None)}),
    )
}

#[test]
#[trace("FSpec-FR-772-AC-4")]
fn clock_size_counts_direct_and_optional_slots_on_source_and_strict_package() {
    for optional in [false, true] {
        let world = flat_collection_world(optional);
        with_routes(&world, true, |system, budget, cancel| {
            let timed = checked_subject(system);
            let initial = timed
                .initial_with_budget(IdentityLimits::default(), budget, cancel)
                .expect("the held slots");
            let mut readings = BTreeMap::new();
            for state in initial {
                let bits = if optional {
                    option_bits(&state)
                } else {
                    let Value::Integer(count) = field_of(&state, "c", "q") else {
                        panic!("the bare collection holds its cardinality");
                    };
                    vec![true; usize::try_from(count.to_u64().unwrap()).unwrap()]
                };
                assert_eq!(
                    timed.live_clocks(state.discrete()),
                    u64::try_from(3 + bits.iter().filter(|&&present| present).count()).unwrap()
                );
                let read = exact_size_step(&timed, &state, bits.len(), budget, cancel);
                assert!(readings.insert(bits, read).is_none());
            }
            let expected = if optional {
                // In particular [None, Some] has size 2 with only one live Clock.
                vec![
                    vec![],
                    vec![false],
                    vec![false, false],
                    vec![false, true],
                    vec![true],
                    vec![true, false],
                    vec![true, true],
                ]
            } else {
                vec![vec![], vec![true], vec![true, true]]
            };
            assert_eq!(readings.keys().cloned().collect::<Vec<_>>(), expected);
            assert_eq!(
                readings
                    .values()
                    .map(|(_, key)| key)
                    .collect::<BTreeSet<_>>()
                    .len(),
                expected.len()
            );
            readings
        });
    }
}

fn nested_document() -> Vec<u8> {
    ungranted(
        nested_clock_sequence_document(),
        &["phase", "inflight", "late", "x"],
    )
}

fn key_fields(key: &mut Json) -> &mut Vec<Json> {
    key.pointer_mut("/semantic/entries/0/value/entries/0/value/fields")
        .and_then(Json::as_array_mut)
        .expect("the canonical model key contains the single Call")
}

fn nested_key_fields(key: &mut Json) -> &mut Vec<Json> {
    key_fields(key)
        .iter_mut()
        .find(|field| field["name"] == "ts")
        .and_then(|field| field.pointer_mut("/value/elements"))
        .and_then(Json::as_array_mut)
        .expect("the canonical model key holds the Timer sequence")
}

fn assert_timer_key(row: &Json, n: usize, clock_count: usize) {
    let fields = row["fields"].as_array().expect("record field nodes");
    let get = |name| {
        &fields
            .iter()
            .find(|field| field["name"] == name)
            .unwrap_or_else(|| panic!("the record key omits {name}: {row}"))["value"]
    };
    assert_eq!(
        get("n"),
        &json!({"type": "integer", "value": n.to_string()})
    );
    assert_eq!(
        get("ys"),
        &json!({"type": "sequence", "elements": vec![clock_shell(); clock_count]})
    );
}

fn clock_shell() -> Json {
    json!({"components": [], "name": "Clock", "type": "tuple"})
}

#[test]
#[trace("FR-230-AC-67", "FR-230-AC-69", "FSpec-FR-772-AC-4")]
fn clock_size_reads_the_selected_record_shape_on_source_and_strict_package() {
    let body = guards("size(self.ts[0].ys)", "size(self.ts) >= 1 and ").replace(
        "size(self.ts[0].ys) = 2",
        "size(self.ts[0].ys) = 2 and self.ts[0].ys[1] <= 1 ms",
    );
    let mut keys = BTreeSet::new();
    for count in 0..=2 {
        let world = world_holding(
            nested_document(),
            "",
            &body,
            json!({"t": timer(0, None), "ts": {"sequence": [timer(1, Some(count))]}}),
        );
        let key = with_routes(&world, true, |system, budget, cancel| {
            let timed = checked_subject(system);
            let [state] = timed
                .initial_with_budget(IdentityLimits::default(), budget, cancel)
                .expect("the supplied shape admits")
                .try_into()
                .unwrap_or_else(|states: Vec<_>| panic!("one supplied state: {states:?}"));
            let (_, key) = exact_size_step(&timed, &state, count, budget, cancel);
            let mut discrete: Json =
                serde_json::from_slice(&model_key(system, state.discrete(), budget, cancel))
                    .unwrap();
            let [selected] = nested_key_fields(&mut discrete).as_slice() else {
                panic!("one selected Timer");
            };
            assert_timer_key(selected, 1, count);
            key
        });
        assert!(keys.insert(key));
    }
    assert_eq!(keys.len(), 3);
}

#[test]
#[trace("FR-230-AC-67", "FSpec-FR-772-AC-4")]
fn clock_size_preserves_the_outer_slot_presence_rule_on_both_routes() {
    use fsl_semantics::check::{CheckCause, Obligation};
    let refused = try_world_of_mode(
        nested_document(),
        "",
        &only(
            &["work"],
            "pre MissingOuter using v on M::Call::work { size(self.ts[0].ys) = 0 }",
        ),
        json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(json!({
            "t": timer(0, None), "ts": {"sequence": []}
        }))}]),
        CheckMode::Kernel,
    );
    assert!(
        matches!(refused, Err(refusals) if refusals.iter().any(|refusal| {
            matches!(*refusal.cause, CheckCause::Unproved(Obligation::Presence))
        }))
    );
    let world = world_holding(
        nested_document(), "", &only(&["work"],
            "pre PresentOuter using v on M::Call::work { size(self.ts) >= 1 and size(self.ts[0].ys) = 0 }"),
        json!({"t": timer(0, None), "ts": {"sequence": []}}),
    );
    with_routes(&world, true, |system, budget, cancel| {
        let timed = checked_subject(system);
        let [state] = timed
            .initial_with_budget(IdentityLimits::default(), budget, cancel)
            .expect("the empty outer sequence admits")
            .try_into()
            .unwrap_or_else(|states: Vec<_>| panic!("one supplied state: {states:?}"));
        assert!(run_steps(&timed, &state, budget, cancel)
            .unwrap()
            .is_empty());
    });
}

#[test]
#[trace("FR-106-AC-15", "FSpec-FR-772-AC-4")]
fn clock_size_missing_selected_record_shape_refuses_at_the_nested_member() {
    let world = world_holding(
        nested_document(),
        "",
        &guards("size(self.ts[0].ys)", "size(self.ts) >= 1 and "),
        json!({"t": timer(0, None), "ts": {"sequence": [timer(1, None)]}}),
    );
    fn assert_refusal(result: Result<ModelSystem<'_>, AdmissionFailure>) {
        let Err(AdmissionFailure::Refused(record)) = result else {
            panic!("the selected Timer.ys must be supplied");
        };
        assert_eq!(
            record.catalog,
            CatalogCode::new("invalid_runtime_input", "missing-member")
        );
        assert!(
            record.path.ends_with(&[
                PathStep::Field("ts".to_owned()),
                PathStep::Index(0),
                PathStep::Field("ys".to_owned()),
            ]),
            "typed path to Timer.ys: {:?}",
            record.path
        );
        assert_eq!(
            record.fields.get("path").map(String::as_str),
            Some("/populations/0/objects/0/fields/ts/sequence/0/record/fields")
        );
    }
    let cancel = Cancel::new();
    assert_refusal(ModelSystem::new_with_cancel(
        model_request(&world, &["c"], 1_000_000, METER),
        &cancel,
    ));
    with_bare(&world, |bare| {
        let input = fsl_eval::simulation::model::PackageModelInput::of(
            &bare,
            &world.packages,
            ModelNormalizationLimits::default(),
        )
        .expect("strict package admission precedes snapshot admission");
        assert_refusal(ModelSystem::new_with_cancel(
            ModelSimulationRequest {
                input: input.input(),
                ..model_request(&world, &["c"], 1_000_000, METER)
            },
            &cancel,
        ));
    });
}

fn map_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&rpc_document(true)).unwrap();
    let mut map = wire_type(
        &ident("ClockMap"),
        "unused",
        json!({"keys": "ix://filament/native/Text", "values": CLOCK, "bound": {"lower": 0, "upper": 2}}),
    );
    map["kind"] = json!("map");
    document["types"].as_array_mut().unwrap().push(map);
    document["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .push(wire_field("keyed", &ident("ClockMap")));
    ungranted(
        document.to_string().into_bytes(),
        &["phase", "inflight", "late", "x"],
    )
}

fn canonical(value: &Json) -> Vec<u8> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(1 << 20))
        .expect("canonical fixture key")
}

fn model_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    budget: &mut CallerBudget,
    cancel: &Cancel,
) -> Vec<u8> {
    system
        .state_key_bytes_with_budget(state, IdentityLimits::default(), budget, cancel)
        .expect("model key under caller admission")
}

#[test]
#[trace("FSpec-FR-772-AC-4")]
fn clock_size_counts_only_actual_map_keys_on_source_and_strict_package() {
    // Seed the unchanged owner row from a real model key. The canonical
    // restoration API supplies the typed map to each route under its caller.
    let base = world_over(
        ungranted(rpc_document(true), &["phase", "inflight", "late", "x"]),
        "",
        &only(&[], ""),
    );
    let held = system(&base);
    let scope = WorkScope::new(METER);
    let mut budget = CallerBudget::new(&scope);
    let cancel = Cancel::new();
    let timed = TimedSystem::new(&held, "M").unwrap();
    let state = timed
        .initial_with_budget(IdentityLimits::default(), &mut budget, &cancel)
        .unwrap()
        .remove(0);
    let base: Json =
        serde_json::from_slice(&model_key(&held, state.discrete(), &mut budget, &cancel))
            .expect("canonical owner row");
    let world = world_over(map_document(), "", &guards("size(self.keyed)", ""));
    with_routes(&world, false, |system, budget, cancel| {
        let missing = ModelSystem::new_with_cancel(
            ModelSimulationRequest {
                input: system.input().clone(),
                ..model_request(&world, &["c"], 1_000_000, METER)
            },
            cancel,
        );
        let Err(AdmissionFailure::Refused(missing)) = missing else {
            panic!("an omitted selected Map is missing input");
        };
        assert_eq!(
            missing.catalog,
            CatalogCode::new("invalid_runtime_input", "missing-member")
        );
        assert_eq!(
            missing.path.last(),
            Some(&PathStep::Field("keyed".to_owned()))
        );
        assert_eq!(
            missing.fields.get("path").map(String::as_str),
            Some("/populations/0/objects/0/fields/keyed")
        );

        let timed = checked_subject(system);
        let mut readings = Vec::new();
        for names in [&[][..], &["north"][..], &["north", "west"][..]] {
            let entries: Vec<_> = names
                .iter()
                .map(|name| json!({"key": {"type": "string", "value": name}, "value": clock_shell()}))
                .collect();
            let mut key = base.clone();
            key_fields(&mut key).push(json!({
                "name": "keyed", "value": {"type": "map", "entries": entries}
            }));
            let key = canonical(&key);
            let state = system
                .restore_state_key_with_budget(&key, IdentityLimits::default(), budget, cancel)
                .expect("the model's native Text keys and Clock shells restore");
            assert_eq!(model_key(system, &state, budget, cancel), key);
            let steps = timed
                .guarded_steps_with_budget(&state, IdentityLimits::default(), budget, cancel)
                .expect("original caller admission")
                .expect("the restored map's size is defined");
            let [step] = steps.as_slice() else {
                panic!("expected one guard for keys {names:?}: {steps:?}");
            };
            assert_operation(step, SIZE_OPERATIONS[names.len()]);
            assert_eq!(model_key(system, step.post(), budget, cancel), key);
            readings.push((step.transition().clone(), key));
        }
        let entry = |key| json!({"key": key, "value": clock_shell()});
        let lexical = |name| json!({"type": "string", "value": name});
        for entries in [
            vec![entry(json!({"type": "integer", "value": "1"}))],
            vec![entry(lexical("north")), entry(lexical("north"))],
            vec![
                entry(lexical("east")),
                entry(lexical("north")),
                entry(lexical("west")),
            ],
        ] {
            let mut key = base.clone();
            key_fields(&mut key).push(json!({
                "name": "keyed", "value": {"type": "map", "entries": entries}
            }));
            let result = system.restore_state_key_with_budget(
                &canonical(&key),
                IdentityLimits::default(),
                budget,
                cancel,
            );
            assert!(
                matches!(
                    result,
                    Err(fsl_eval::simulation::model::ModelRestoreError::Malformed(_))
                ),
                "invalid map shape must not restore: {result:?}"
            );
        }
        readings
    });
}

#[test]
#[trace("FSpec-FR-772-AC-4", "FR-120-AC-38")]
fn a_frame_granted_clock_map_requires_bound_on_both_routes() {
    use filament_semantic_value::bound::DomainKey;
    use fsl_foundation::bound::DomainKind;

    let mut document: Json = serde_json::from_slice(&map_document()).unwrap();
    let work = document["types"][1]["operations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|operation| operation["name"] == "work")
        .unwrap();
    work["frame"]["modifies"] = json!([ident("Call/keyed")]);
    let world = world_over(
        document.to_string().into_bytes(),
        "",
        &guards("size(self.keyed)", ""),
    );
    with_routes(&world, false, |system, _, _| {
        let Err(NotSimulated::RequiresBound(bound)) = check_model_bounds(system, BOUND_POSITIONS)
        else {
            panic!("a frame cannot generate a clock-bearing Map");
        };
        let owner = fsl_semantics::model::key::object_type_node_key(&clock_fixture_key("Call"))
            .expect("the original Call type");
        let domains = bound
            .domains
            .expect("the original Map member's collection domain");
        assert_eq!(domains.iter().count(), 1);
        assert!(domains.iter().any(|(key, kind)| {
            matches!(key, DomainKey::Node { node, path } if node == &owner && path.first() == Some(&0))
                && kind == DomainKind::Collection
        }));
    });
}

const FILTER_WRITE: &str = "self.ts = filter(e in pre(self.ts): e.n > 0)";

fn filter_body() -> String {
    only(
        &["reply", "work"],
        &format!(
            "pre Before using v on M::Call::reply {{ self.x <= 1 ms and size(self.ts) >= 3 and \
                 size(self.ts[0].ys) = 0 }}\n\
             post Filter using v on M::Call::reply {{ {FILTER_WRITE} }}\n\
             pre After using v on M::Call::work {{ self.x <= 1 ms and size(self.ts) >= 2 and \
                 size(self.ts) = 2 and size(self.ts[0].ys) = 2 and size(self.ts[1].ys) = 1 }}"
        ),
    )
}

fn filter_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&nested_document()).unwrap();
    let reply = document["types"][1]["operations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|operation| operation["name"] == "reply")
        .unwrap();
    reply["frame"]["modifies"] = json!([ident("Call/ts")]);
    document.to_string().into_bytes()
}

#[test]
#[trace("FR-230-AC-20", "FSpec-FR-415-AC-11", "FSpec-FR-772-AC-4")]
fn clock_size_follows_a_real_source_filter_into_its_exact_post_guard() {
    let world = world_holding(
        filter_document(),
        "",
        &filter_body(),
        json!({"t": timer(0, None), "ts": {"sequence": [
            timer(0, Some(0)), timer(1, Some(2)), timer(2, Some(1))
        ]}}),
    );
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let mut budget = CallerBudget::new(&scope);
    let system = ModelSystem::new_with_work_scope(
        model_request(&world, &["c"], 1_000_000, METER),
        scope,
        &cancel,
    )
    .expect("the source write subject admits");
    let timed = TimedSystem::new(&system, "M").expect("dense source");
    let [state] = timed
        .initial_with_budget(IdentityLimits::default(), &mut budget, &cancel)
        .expect("one supplied set of shapes")
        .try_into()
        .unwrap_or_else(|states: Vec<_>| panic!("one supplied state: {states:?}"));
    let source = model_key(&system, state.discrete(), &mut budget, &cancel);
    let mut expected: Json = serde_json::from_slice(&source).unwrap();
    let rows = nested_key_fields(&mut expected);
    assert_eq!(rows.len(), 3);
    for (row, (n, count)) in rows.iter().zip([(0, 0), (1, 2), (2, 1)]) {
        assert_timer_key(row, n, count);
    }
    rows.remove(0);
    let expansion = timed
        .guarded_expansion_with_budget(
            state.discrete(),
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .expect("the original caller funds the Source filter")
        .expect("the Source filter expansion completes");
    assert!(expansion.undefined.is_none() && expansion.refused.is_none());
    let step = expansion
        .steps
        .first()
        .expect("the Source filter is enabled");
    let expected = canonical(&expected);
    assert_eq!(
        model_key(&system, step.post(), &mut budget, &cancel),
        expected
    );
    let written = [fsl_eval::simulation::model::WrittenSlots {
        field: "ts".into(),
        provenance: [1, 2]
            .map(|slot| fsl_eval::value::Provenance::Carried {
                field: "ts".into(),
                slot,
            })
            .into(),
    }];
    assert_eq!(timed.live_clocks(state.discrete()), 12);
    for candidate in &expansion.steps {
        assert_operation(candidate, "reply");
        assert_eq!(candidate.post().reached_by().unwrap().written, written);
        assert_eq!(timed.live_clocks(candidate.post()), 10);
    }
    let after = timed
        .guarded_expansion_with_budget(step.post(), IdentityLimits::default(), &mut budget, &cancel)
        .unwrap()
        .unwrap();
    assert!(after.undefined.is_none() && after.refused.is_none());
    assert!(
        !after.steps.is_empty(),
        "work reads the exact successor shapes"
    );
    for work in &after.steps {
        assert_operation(work, "work");
    }
}

#[test]
#[trace("FSpec-FR-415-AC-25", "FSpec-FR-322-AC-267")]
fn clock_size_keeps_the_filter_write_excluded_from_the_package() {
    use fsl_semantics::check::{CheckCause, ExcludedClauseForm, TemporalCause};

    let document = filter_document();
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model M = \"{PACKAGE}\";\n{}",
        filter_body()
    );
    let result = World::check_unit(
        &unit,
        &UnitSource {
            authority: "test",
            identity: "clock-size",
            path: "clock-size.native",
        },
        &packages,
        CheckMode::Linked,
        false,
    );
    let Err(refusals) = result else {
        panic!("the collection write must refuse package production");
    };
    let (cause, span) = refusals
        .iter()
        .find_map(|refusal| {
            let CheckCause::Temporal(cause) = &*refusal.cause else {
                return None;
            };
            match &**cause {
                TemporalCause::ExcludedClauseForm {
                    form: ExcludedClauseForm::CollectionWrite,
                    span,
                    ..
                } => Some((cause, span)),
                _ => None,
            }
        })
        .unwrap_or_else(|| panic!("typed collection write refusal: {refusals:?}"));
    assert_eq!(
        (cause.code().as_str(), cause.tag()),
        ("unsupported_construct", "expression-form")
    );
    assert_eq!(&unit[span.start..span.end], FILTER_WRITE);
}

#[test]
#[trace("FR-230-AC-67", "FSpec-FR-772-AC-4", "TC-1270")]
fn clock_size_reads_the_frame_granted_successor_on_both_routes() {
    let world = world_holding(
        ungranted(
            cells_document(
                vec![],
                vec![("q", CLOCK.to_owned(), Some(shape(Some(2), true, false)))],
                &["q"],
                &[],
            ),
            &["phase", "inflight", "late", "x"],
        ),
        "",
        &only(
            &["work"],
            "pre Before using v on M::Call::work { size(self.q) = 1 }\n\
             post After using v on M::Call::work { size(self.q) = 2 }",
        ),
        json!({"t": timer(0, None)}),
    );
    with_routes(&world, true, |system, budget, cancel| {
        let timed = checked_subject(system);
        let initial = timed
            .initial_with_budget(IdentityLimits::default(), budget, cancel)
            .unwrap();
        let mut cardinalities = Vec::new();
        for state in &initial {
            let Value::Integer(before) = field_of(state, "c", "q") else {
                panic!("a bare clock count")
            };
            for (step, post) in run_steps(&timed, state, budget, cancel).unwrap() {
                assert_operation(&step, "work");
                let Value::Integer(after) = field_of(&post, "c", "q") else {
                    panic!("a bare clock count")
                };
                cardinalities.push((before.to_u64().unwrap(), after.to_u64().unwrap()));
            }
        }
        assert_eq!(cardinalities, [(1, 2)]);
        cardinalities
    });
}

#[test]
#[trace("FR-226-AC-13", "FSpec-FR-772-AC-4")]
fn clock_size_spends_the_original_meter_at_the_shape_lookup() {
    use filament_exact::ChargeAdmission;
    let world = world_holding(
        ungranted(
            cells_document(
                vec![],
                vec![("q", CLOCK.to_owned(), Some(shape(Some(2), true, false)))],
                &[],
                &[],
            ),
            &["phase", "inflight", "late", "x"],
        ),
        "",
        &only(
            &["work"],
            "pre ReadSlots using v on M::Call::work { self.x <= 1 ms and size(self.q) = 1 }",
        ),
        json!({"t": timer(0, None)}),
    );
    with_routes(&world, true, |system, budget, cancel| {
        let timed = checked_subject(system);
        let initial = timed
            .initial_with_budget(IdentityLimits::default(), budget, cancel)
            .unwrap();
        let state = initial.iter().find(|state| {
            matches!(field_of(state, "c", "q"), Value::Integer(count) if count.to_u64() == Some(1))
        }).expect("an existing one-slot state");
        let events = |limits, signal: &Cancel| {
            system.cancel_plan_with(signal);
            system.share_evaluation_meter(limits);
            system
                .evaluation_meter()
                .enable_charge_capture(16_384, 32_768);
            let result = timed.guarded_expansion(state.discrete());
            let events = system
                .evaluation_meter()
                .take_charge_capture()
                .unwrap()
                .unwrap();
            (result, events)
        };
        let (completed, charges) = events(METER, &Cancel::new());
        assert_eq!(completed.unwrap().steps.len(), 1);
        let before_lookup = charges
            .events()
            .iter()
            .take_while(|event| event.point != ChargePoint::CollectionVisit);
        let first = charges
            .events()
            .iter()
            .position(|event| event.point == ChargePoint::CollectionVisit)
            .expect("a metered clock shape lookup");
        let work_units: u64 = before_lookup
            .map(|event| event.work_units.to_u64().unwrap())
            .sum();
        let short = ScalarLimits {
            work_units,
            ..METER
        };
        let counting = Cancel::new();
        let count = counting.count_charges();
        let (limited, attempted) = events(short, &counting);
        let at_lookup = counting.charges();
        drop(count);
        assert!(
            limited.is_err()
                || limited
                    .as_ref()
                    .is_ok_and(|expansion| expansion.steps.is_empty())
        );
        assert_eq!(
            attempted.events()[first].point,
            ChargePoint::CollectionVisit
        );
        assert_eq!(attempted.events()[first].admission, ChargeAdmission::Denied);
        assert_eq!(&attempted.events()[..first], &charges.events()[..first]);

        let holder = std::sync::Arc::new(std::sync::OnceLock::<Cancel>::new());
        let observer = std::sync::Arc::downgrade(&holder);
        let signal = Cancel::observing(move || {
            let Some(holder) = observer.upgrade() else {
                return;
            };
            let Some(cancel) = holder.get() else { return };
            if cancel.charges() == at_lookup {
                cancel.cancel(filament_exact::CancelCause::Requested);
            }
        });
        assert!(holder.set(signal.clone()).is_ok());
        let _count = signal.count_charges();
        let (interrupted, attempted) = events(METER, &signal);
        assert!(
            interrupted.is_err()
                || interrupted
                    .as_ref()
                    .is_ok_and(|expansion| expansion.steps.is_empty())
        );
        assert_eq!(
            signal.tripped(),
            Some(filament_exact::CancelCause::Requested)
        );
        assert_eq!(
            attempted.events()[first].point,
            ChargePoint::CollectionVisit
        );
        assert_eq!(attempted.events()[first].admission, ChargeAdmission::Denied);
    });
}
