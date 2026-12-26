// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source and strict package protocol record enumeration under a candidate bound.

use super::{route, subject, system, with_payload, Fixture, OTHER_POPULATION, PACKAGE_NAME, TYPE};
use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc, SendOutcome, WaitCause};
use fsl_eval::simulation::{ExpansionFailure, SubjectSystem, TransitionSystem};
use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

const RECORDS: &str = r#"
record Seed { part: M::WorkIndex; }
record Payload { part: M::WorkIndex; workItems: M::WorkIndex; ok: Boolean; free: Boolean; }
"#;

fn bound_model_code(domain: &mut Json) {
    const INDEX: &str = "ix://acme/orders/WorkIndex";
    let kind = json!({"module": "acme/orders", "name": "value_type"});
    let origin = |identity: &str| {
        json!({"generated": {
            "generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity],
        }})
    };
    domain["constructs"].as_array_mut().unwrap().push(json!({
        "kind": kind, "moduleVersion": "1.0.0", "construct": {
            "identity": "none", "shape": "record", "members": {},
            "meaning": "filament.meaning.model.value-type/v1",
        }
    }));
    let types = domain["types"].as_array_mut().unwrap();
    let widget = types
        .iter_mut()
        .find(|row| row["displayName"] == "Widget")
        .expect("Widget");
    widget["fields"][0]["typeRef"] = json!(INDEX);
    let constraints = [("min", "0"), ("max", "3")].map(|(keyword, value)| {
        let identity = format!("{INDEX}/{keyword}");
        json!({"identity": identity, "origin": origin(&identity), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"),
        })
    });
    types.push(json!({
        "identity": INDEX, "displayName": "WorkIndex", "kind": kind,
        "roles": [], "origin": origin(INDEX), "extensions": [],
        "unknownPolicy": "reject", "scalar": "integer", "constraints": constraints,
    }));
    domain["populations"].as_array_mut().unwrap().push(json!({
        "identity": OTHER_POPULATION,
        "displayName": "otherGadgets",
        "kind": {"module": "acme/orders", "name": "population"},
        "members": [TYPE], "extent": "closed",
        "origin": origin(OTHER_POPULATION),
    }));
}

fn fixture(send: bool, constraint: &str, max_candidates: u64) -> Fixture {
    let target = if send {
        format!("send Target via Pay as (r: Payload) {{ {constraint} }};")
    } else {
        format!("event Target by Seller as (r: Payload) {{ {constraint} }};")
    };
    let run = format!(
        "sequence Main {{ event Bind by Seller as (seed: Seed) {{ seed.part = 2 }}; {target} }}"
    );
    let mut fixture = with_payload(
        "at-most-once",
        2,
        "block",
        &run,
        (RECORDS, "Payload", "m.part"),
        bound_model_code,
    );
    fixture.max_candidates = max_candidates;
    fixture
}

fn with_package<R>(fixture: &Fixture, read_system: impl FnOnce(&ProtocolSystem<'_, Sc>) -> R) -> R {
    let emission = fsl_package::emit(
        &fixture.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("emit fixture");
    let read = fsl_package::read_evaluation_emission(
        &fixture.package,
        &emission,
        fsl_semantics::library::LibraryName::new(PACKAGE_NAME).expect("library name"),
        &fixture.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("admit fixture");
    let (bounds, storage) =
        V2ReadLimits::fixture().execution_resources(&filament_exact::Cancel::new());
    let identities = fsl_package::identity_rows(&emission, read.admitted(), &bounds, &storage)
        .expect("identity witness");
    let equality = fsl_package::equality_witness(&emission, read.admitted(), &bounds, &storage)
        .expect("equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .expect("selected witnesses");
    let input = PackageModelInput::of_bounded(
        &bare,
        &fixture.packages,
        ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("package model input");
    let mut subject = subject(fixture);
    subject.model.simulation.input = input.input();
    subject.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named("P")
            .expect("read protocol")
            .expect("P"),
        &[],
    )
    .expect("package memory selection");
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut route::root(&route::bounds()),
    )
    .expect("package model subject");
    let system =
        ProtocolSystem::new_package(model, &subject, Sc, &mut route::root(&route::bounds()))
            .expect("package protocol subject");
    read_system(&system)
}

#[derive(Debug, PartialEq, Eq)]
struct TargetExpansion {
    successors: Vec<(Vec<u8>, Vec<u8>)>,
    undecided: Vec<(String, fsl_eval::temporal::UndefinedCause)>,
}

fn expand_target(system: &ProtocolSystem<'_, Sc>) -> Result<TargetExpansion, ExpansionFailure> {
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let roots = system.try_initial(&mut ctx).expect("initial states settle");
    let [root] = roots.as_slice() else {
        panic!("one root")
    };
    let bind = system
        .successors(root, &mut ctx)
        .expect("bind the earlier record");
    let [(_, state)] = bind.successors.as_slice() else {
        panic!("one seed record")
    };
    let expansion = system.successors(state, &mut ctx)?;
    let successors = expansion
        .successors
        .iter()
        .map(|(step, state)| {
            (
                system.transition_key(step).expect("step identity"),
                system.state_key(state, &ctx).expect("state identity").0,
            )
        })
        .collect();
    let undecided = expansion
        .findings
        .iter()
        .map(|finding| {
            finding
                .undefined_protocol_expression()
                .unwrap_or_else(|| panic!("unexpected finding {finding:?}"))
        })
        .collect();
    Ok(TargetExpansion {
        successors,
        undecided,
    })
}

#[test]
#[trace("FR-206-AC-14")]
fn narrowed_protocol_records_are_charged_before_the_residual_constraint() {
    let constraint =
        "r.part = input.code and r.part <= seed.part and r.workItems <= 1 and r.ok and r.workItems != 0";
    for send in [true, false] {
        let whole = fixture(send, &format!("not false and ({constraint})"), 64);
        let reference = expand_target(&system(&whole)).expect("whole domain");
        assert_eq!(reference.successors.len(), 2);
        assert!(reference.undecided.is_empty());

        let exact = fixture(send, constraint, 4);
        assert_eq!(
            expand_target(&system(&exact)).expect("four records"),
            reference
        );
        assert_eq!(
            with_package(&exact, expand_target).expect("four package records"),
            reference
        );

        let below = fixture(send, constraint, 3);
        let stop = expand_target(&system(&below)).expect_err("fourth candidate is stopped");
        let ExpansionFailure::Stopped(record) = &stop else {
            panic!("{stop:?}")
        };
        assert_eq!(record.setting, Some("expansion.max_candidates"));
        assert_eq!(record.bound, Some(3));
        assert_eq!(
            record.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(4))
        );
        assert_eq!(with_package(&below, expand_target), Err(stop));
    }
}

#[test]
#[trace("FR-206-AC-15")]
fn narrowed_protocol_records_preserve_findings_before_a_restriction() {
    let partial =
        "(if r.part = 0 then lookup<M::Gadget>(M::otherGadgets, input) absent undefined = input else true)";
    for send in [true, false] {
        let unsafe_first = fixture(send, &format!("{partial} and r.part = seed.part"), 64);
        let before =
            expand_target(&system(&unsafe_first)).expect("enumerate past the possible fault");
        assert_eq!(before.undecided.len(), 16);
        assert_eq!(
            with_package(&unsafe_first, expand_target).expect("package whole domain"),
            before
        );

        let safe_first = fixture(send, &format!("r.part = seed.part and {partial}"), 16);
        let after = expand_target(&system(&safe_first)).expect("exclude zero before lookup");
        assert!(after.undecided.is_empty());
        assert_eq!(after.successors, before.successors);
        assert_eq!(
            with_package(&safe_first, expand_target).expect("package narrowed domain"),
            after
        );
    }
}

fn waiting_send_fixture(residual: &str, max_candidates: u64) -> Fixture {
    let run = format!(
        "sequence Main {{
           send Fill via Pay as (filled: Payload) {{
             filled.part = input.code and filled.workItems = 0 and filled.ok and not filled.free
           }};
           send Target via Pay as (r: Payload) {{
             r.part = input.code and r.workItems <= 1 and r.ok and {residual}
           }};
         }}"
    );
    let mut fixture = with_payload(
        "exactly-once-premise",
        1,
        "block",
        &run,
        (RECORDS, "Payload", "m.part"),
        bound_model_code,
    );
    fixture.max_candidates = max_candidates;
    fixture
}

fn waiting_send_cause(system: &ProtocolSystem<'_, Sc>) -> Result<WaitCause, ExpansionFailure> {
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let roots = system.try_initial(&mut ctx).expect("initial states settle");
    let [root] = roots.as_slice() else {
        panic!("one root")
    };
    let fill = system.successors(root, &mut ctx).expect("fill the queue");
    let [(send, state)] = fill.successors.as_slice() else {
        panic!("one filling send")
    };
    assert_eq!(
        send.send_record().expect("filling send record").outcome(),
        SendOutcome::Accepted
    );
    let blocked = system.blocked(state, &[send], &mut ctx)?;
    let [waiting] = blocked.as_slice() else {
        panic!("one waiting send: {blocked:?}")
    };
    assert_eq!(waiting.rest_point.node.as_deref(), Some("Main/Target"));
    Ok(waiting.cause.clone())
}

#[test]
#[trace("FR-206-AC-17")]
fn narrowed_protocol_records_diagnose_waiting_sends_at_the_candidate_bound() {
    let cases = [
        (
            "r.workItems != 0",
            WaitCause::FullQueue {
                channel: "P::Pay".to_owned(),
            },
        ),
        ("r.workItems > 1", WaitCause::Constraint),
    ];
    for (residual, expected) in cases {
        let exact = waiting_send_fixture(residual, 4);
        assert_eq!(waiting_send_cause(&system(&exact)), Ok(expected.clone()));
        assert_eq!(with_package(&exact, waiting_send_cause), Ok(expected));

        let below = waiting_send_fixture(residual, 3);
        let stop = waiting_send_cause(&system(&below)).expect_err("fourth candidate is stopped");
        let ExpansionFailure::Stopped(record) = &stop else {
            panic!("{stop:?}")
        };
        assert_eq!(record.setting, Some("expansion.max_candidates"));
        assert_eq!(record.bound, Some(3));
        assert_eq!(
            record.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(4))
        );
        assert_eq!(with_package(&below, waiting_send_cause), Err(stop));
    }
}
