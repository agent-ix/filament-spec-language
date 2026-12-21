// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531, FR-940: the model-check input of a model system, built on the
//! source route from the source package and on the package route once from
//! a `BarePackage`'s admitted nodes and handoff supply.

use crate::counter::CounterStarts as _;
use crate::route::TestRoot;
use crate::shared_world::ModelDocuments;
use fsl_eval::simulation::model::{ModelCheckInput, ModelSystem, PackageModelInput};
use fsl_eval::simulation::TransitionSystem;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;

use crate::counter::{document, package_with_clauses, subject, CONTRACT};

const DIRECT_DENSE: &str =
    "dimension Time;\nunit ms : Time = rational(1, 1);\ntime M dense unit ms;\n";

fn fixture_output_admission() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 10_000_000,
        output_bytes: 16_777_216,
    })
}

/// FR-230-AC-63's model-union clock carrier, with `p.Armed` as a clock place.
fn phase_clock_document() -> Vec<u8> {
    use fsl_semantics::model::intake::meaning;
    use serde_json::{json, Value};

    let phase = crate::timed_world::ident("Phase");
    let variant = |name: &str, payload: bool| {
        let identity = crate::timed_world::ident(&format!("variant/Phase-{name}"));
        let mut value = json!({
            "identity": identity,
            "name": name,
            "origin": {"source": {"sourceIdentity": crate::timed_world::ident("spec"),
                "path": "phase.fspec", "startLine": 1, "startColumn": 1}},
        });
        if payload {
            value["payloadType"] = json!("ix://filament/native/Clock");
        }
        value
    };
    let mut document: Value =
        serde_json::from_slice(&crate::timed_world::document(&[], &[("arm", &["p"])]))
            .expect("domain document");
    let value_type = document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .iter_mut()
        .find(|construct| construct["kind"]["name"] == "value_type")
        .expect("value type construct");
    value_type["kind"]["name"] = json!("variant_type");
    value_type["construct"]["shape"] = json!("enumeration");
    value_type["construct"]["members"] = json!({"variants": "required"});
    value_type["construct"]["meaning"] = json!(meaning::VARIANT_TYPE);
    document["types"][0] = crate::timed_world::wire_type(
        &phase,
        "variant_type",
        json!({"variants": [variant("Armed", true), variant("Idle", false)]}),
    );
    let call_fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields");
    call_fields
        .iter_mut()
        .find(|field| field["name"] == "phase")
        .expect("legacy phase field")["typeRef"] = json!("ix://filament/native/Integer");
    call_fields.push(crate::timed_world::wire_field("p", &phase));
    document.to_string().into_bytes()
}

/// The package route joins a guarded union clock through its admitted model
/// union row, preserving its identity, predicate presence and reset value.
#[trace("TC-2958", "FR-940-AC-29", "FR-230-AC-63")]
#[test]
fn package_dense_union_clock_matches_source_guard_presence_and_reset() {
    use fsl_eval::simulation::model::TimedSystem;
    use serde_json::json;

    let document = phase_clock_document();
    let clauses = format!(
        "{DIRECT_DENSE}pre Armed using v on M::Call::arm {{ \
         present(self.p.Armed) and value(self.p.Armed) >= 1 ms }}\n\
         post Reset using v on M::Call::arm {{ \
         self.p = M::Phase::Armed(0 ms) }}\n"
    );
    let phase = crate::timed_world::ident("Phase");
    for (case, should_enable) in [("Idle", false), ("Armed", true)] {
        let initial_union = json!({"variant": {"type": phase, "case": case}});
        let world = crate::timed_world::world_holding(
            &document,
            "",
            &clauses,
            &json!({"p": initial_union}),
        );
        let request = world.request();
        let emission = fsl_package::emit(
            &world.package,
            &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
        )
        .expect("emit source checked package");
        let admitted = fsl_package::admit_checked_package(
            emission.package().bytes(),
            request.packages,
            V2ReadLimits::fixture(),
        )
        .expect("admit producer bytes");
        let identities = fsl_package::identity_rows(
            &emission,
            &admitted,
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("identity rows include the model-union join");
        let clock_union = emission
            .selected_model_union_rows()
            .iter()
            .find(|row| {
                row.cases.iter().any(|case| {
                    matches!(
                        &case.payload,
                        filament_contract_model::SelectedModelUnionPayload::Clock {
                            payload_type
                        } if payload_type.as_ref() == "ix://filament/native/Clock"
                    )
                })
            })
            .expect("the emitted identity table retains the union's Clock case");
        let equality = fsl_package::equality_witness(
            &emission,
            &admitted,
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("equality witness");
        let handoff = Handoff {
            admitted,
            identities,
            equality,
        };
        let package = bare(&handoff);
        let fixture = FixtureContext::new();
        let package_world = package
            .world(fixture.bounds(), fixture.storage())
            .expect("the admitted Clock union is reconstructed in the package type world");
        assert!(
            package_world
                .types()
                .composite(
                    &clock_union.type_handle,
                    fixture.bounds(),
                    fixture.storage()
                )
                .expect("the type lookup fits the fixture bounds")
                .is_some(),
            "the model-union identity row reconstructs Phase"
        );
        let input = PackageModelInput::of_bounded(
            &package,
            request.packages,
            ModelNormalizationLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("dense union clock tables and clauses are admitted");
        let source_system = world.system();
        let mut package_request = request.clone();
        package_request.input = input.input();
        let package_system = ModelSystem::new(package_request, &mut TestRoot::new().exec())
            .expect("package model system");
        let source = TimedSystem::new(&source_system, "M", &TestRoot::new().exec())
            .expect("source timed model");
        let package = TimedSystem::new(
            &package_system,
            crate::timed_world::PACKAGE,
            &TestRoot::new().exec(),
        )
        .expect("package timed model");

        assert_eq!(source.model().clocks(), package.model().clocks());
        assert_eq!(source.places().len(), 1);
        assert_eq!(package.places().len(), 1);
        assert_eq!(
            source.clock_place_identity(0),
            package.clock_place_identity(0),
            "the package joins the same Armed clock-place identity"
        );
        let source_initial_states = source
            .initial(&TestRoot::new().exec())
            .expect("the fixture native initial domain constructs");
        let [source_initial] = source_initial_states.as_slice() else {
            panic!("one source initial state")
        };
        let package_initial_states = package
            .initial(&TestRoot::new().exec())
            .expect("the fixture native initial domain constructs");
        let [package_initial] = package_initial_states.as_slice() else {
            panic!("one package initial state")
        };
        assert_eq!(source_initial.clocks(), package_initial.clocks());
        assert_eq!(
            source
                .system()
                .state_key(
                    source_initial.discrete(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &TestRoot::new().exec()
                )
                .expect("source state key"),
            package
                .system()
                .state_key(
                    package_initial.discrete(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &TestRoot::new().exec()
                )
                .expect("package state key"),
            "the clock remains in timed state, not a Value::Clock payload"
        );

        let delay = fixture_rational(1, 1);
        let source_delayed = source
            .delay(source_initial, &delay, &mut TestRoot::new().exec())
            .expect("source delay check")
            .expect("the clock remains in dense time");
        let package_delayed = package
            .delay(package_initial, &delay, &mut TestRoot::new().exec())
            .expect("package delay check")
            .expect("the clock remains in dense time");
        assert_eq!(source_delayed.clocks(), package_delayed.clocks());
        if should_enable {
            assert_eq!(
                source_delayed.clocks().values(),
                std::slice::from_ref(&delay)
            );
        }

        let arm = |timed: &TimedSystem<'_, '_>,
                   state: &fsl_eval::simulation::model::TimedState,
                   route: &str| {
            timed
                .steps(state, &mut TestRoot::new().exec())
                .unwrap_or_else(|stop| panic!("{route} guarded operation expansion: {stop:?}"))
                .into_iter()
                .find(|(step, _)| step.operation().contains("Call/arm"))
        };
        let source_step = arm(&source, &source_delayed, "source");
        let package_step = arm(&package, &package_delayed, "package");
        assert_eq!(
            source_step.is_some(),
            should_enable,
            "source guard for {case}"
        );
        assert_eq!(
            package_step.is_some(),
            should_enable,
            "package guard for {case}"
        );
        if should_enable {
            let (_, source_reset) = source_step.expect("Armed source guard is enabled");
            let (_, package_reset) = package_step.expect("Armed package guard is enabled");
            assert_eq!(source_reset.clocks(), package_reset.clocks());
            assert!(source_reset.clocks().values()[0].is_zero());
            assert_eq!(
                source
                    .system()
                    .state_key(
                        source_reset.discrete(),
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec()
                    )
                    .expect("source reset state key"),
                package
                    .system()
                    .state_key(
                        package_reset.discrete(),
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec()
                    )
                    .expect("package reset state key"),
                "reset selects the same Armed place at exactly 0 ms"
            );
        }
    }
}

mod mutation;
mod timed_atomic_families;
mod timed_bound_slots;
mod timed_family_carrier;
mod timed_forms;
mod timed_invariants;
mod timed_parameters;

/// Dense delay tables preserve the original clock identities and exact valuations.
#[trace("FR-940-AC-6")]
#[test]
fn package_direct_dense_clocks_preserve_initial_and_delay_identity() {
    use filament_exact::Rational;
    use fsl_eval::simulation::model::TimedSystem;
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["z", "a"], &[]),
        "",
        DIRECT_DENSE,
    );
    let request = world.request();
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("emit");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        request.packages,
        V2ReadLimits::fixture(),
    )
    .expect("admit bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("identities");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("equality");
    let handoff = Handoff {
        admitted,
        identities,
        equality,
    };
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        request.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("dense tables");
    let source = world.system();
    let mut bytes_request = request.clone();
    bytes_request.input = input.input();
    let bytes = ModelSystem::new(bytes_request, &mut TestRoot::new().exec()).expect("bytes system");
    let source = TimedSystem::new(&source, "M", &TestRoot::new().exec()).expect("source timed");
    let bytes =
        TimedSystem::new(&bytes, "test/timed", &TestRoot::new().exec()).expect("bytes timed");
    assert_eq!(source.places().len(), 2);
    let identities = |timed: &TimedSystem<'_, '_>| {
        (0..timed.places().len())
            .map(|place| {
                timed
                    .clock_place_identity(place)
                    .filter(|identity| !identity.is_empty())
                    .expect("each clock place has its original canonical identity")
            })
            .collect::<Vec<_>>()
    };
    let source_identities = identities(&source);
    let bytes_identities = identities(&bytes);
    assert_eq!(source_identities, bytes_identities);
    for identities in [&source_identities, &bytes_identities] {
        assert_eq!(
            identities
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            identities.len(),
            "the two original clock fields have distinct canonical identities"
        );
    }
    assert_eq!(source.model().clocks(), bytes.model().clocks());
    fn data_fields<'s>(
        timed: &TimedSystem<'s, '_>,
    ) -> Vec<&'s filament_semantic_value::declaration::FieldDeclaration> {
        let fixture = FixtureContext::new();
        let object = timed.model().clocks()[0].owner();
        let owner = object
            .checked_owner_effective_type(fixture.bounds(), fixture.storage())
            .expect("the fixture owner identity fits");
        let object = filament_exact::EffectiveId::construct(
            owner.as_ref(),
            object.original().clone(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the fixture object identity fits");
        timed
            .system()
            .input()
            .types
            .attributes(object)
            .expect("the timed object's complete data declaration")
            .iter()
            .map(|attribute| attribute.field())
            .collect::<Vec<_>>()
    }
    assert_eq!(
        data_fields(&source).len(),
        4,
        "phase and all three Boolean fields"
    );
    assert_eq!(data_fields(&source), data_fields(&bytes));
    for (source, bytes) in source.places().iter().zip(bytes.places()) {
        assert_eq!(source.object(), bytes.object());
        assert_eq!(source.clock(), bytes.clock());
    }
    let source_initial = source
        .initial(&TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    let bytes_initial = bytes
        .initial(&TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    assert_eq!(source_initial.len(), 1);
    assert_eq!(source_initial[0].clocks().values().len(), 2);
    assert!(source_initial[0]
        .clocks()
        .values()
        .iter()
        .all(Rational::is_zero));
    assert_eq!(source_initial[0].clocks(), bytes_initial[0].clocks());
    let delay = fixture_rational(3, 2);
    let source_delayed = source
        .delay(&source_initial[0], &delay, &mut TestRoot::new().exec())
        .expect("source delay")
        .expect("admissible");
    let bytes_delayed = bytes
        .delay(&bytes_initial[0], &delay, &mut TestRoot::new().exec())
        .expect("bytes delay")
        .expect("admissible");
    assert_eq!(
        source_delayed.clocks().values(),
        &[delay.fixture_copy(), delay]
    );
    assert_eq!(source_delayed.clocks(), bytes_delayed.clocks());
    // Evaluation's table holds the source-free reference of the package
    // reader's time source; spans and nominal nodes stay on the reader's.
    let (_, read_sources, _) = {
        let fixture = FixtureContext::new();
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            fixture.bounds(),
            fixture.storage(),
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        bare.direct_dense_tables(
            input.refinement_model(),
            input.input().operations,
            input.timed_model_nodes(),
            input.timed_model_keys(),
            &mut preparation,
        )
    }
    .expect("the admitted dense tables");
    let fixture = FixtureContext::new();
    assert_eq!(
        input.input().time_sources[0],
        read_sources[0]
            .checked_ref(fixture.bounds(), fixture.storage())
            .expect("time source copy")
    );
    assert_eq!(
        read_sources[0].span,
        world.package.checker_record().time_sources()[0].span
    );
    let original = &world.package.checker_record().time_sources()[0].nominal_nodes;
    assert_eq!(read_sources[0].nominal_nodes.len(), 2);
    for (read, original) in read_sources[0].nominal_nodes.iter().zip(original) {
        assert_eq!(read.key, original.key);
        assert_eq!(read.form, original.form);
        assert_eq!(read.origin, original.origin);
        assert_eq!(read.dependencies, original.dependencies);
        assert!(read.nominal_payload().is_some());
    }
}

/// `world`'s package emitted through its original operation, strictly
/// admitted, with its identity and equality supply.
fn direct_handoff(world: &crate::timed_world::World) -> Handoff {
    let request = world.request();
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("emit");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        request.packages,
        V2ReadLimits::fixture(),
    )
    .expect("admit bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("identities");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("equality");
    Handoff {
        admitted,
        identities,
        equality,
    }
}

/// The direct dense reader reads a derived time unit with its source-owned
/// conversion chain (QSL-4353). Over FR-230-AC-5's `ms`, `1/1000` of the root
/// `s`, the package route reconstructs the checker's time source, its `Time`,
/// `s` and `ms` nodes (`ms` naming `s` at factor `1/1000`), and the checker's
/// clock fields and clock places; the guard over `ms` is read, but checked
/// guards have no equality, so the FR-230-AC-32 tag covers the time source
/// and the clock places. A guard over a direct unit is read too, as the
/// package route's timed guards are.
#[trace("FR-230-AC-32")]
#[test]
fn package_direct_dense_reader_reads_derived_units_and_timed_guards() {
    use fsl_eval::simulation::model::TimedSystem;
    use fsl_semantics::value::nominal_payload::NominalPayload;
    let guard = "pre Guard using v on M::Call::send { self.x >= 1 ms }\n";
    let clock_document = crate::timed_world::document(&["x"], &[("send", &[])]);
    for (units, derived) in [(crate::timed_world::DENSE, true), (DIRECT_DENSE, false)] {
        let world = crate::timed_world::world(&clock_document, "", &format!("{units}{guard}"));
        let request = world.request();
        let handoff = direct_handoff(&world);
        let bare = bare(&handoff);
        let read = PackageModelInput::of_bounded(
            &bare,
            request.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        );
        assert!(
            PackageModelInput::of_timed_trace(
                &bare,
                request.packages,
                ModelNormalizationLimits::default(),
            )
            .is_ok(),
            "supplied timed traces preserve their wider admitted model boundary"
        );
        let input = read.expect("the unit and its guard are read");
        if !derived {
            continue;
        }
        // The package route's clock fields and clock places are the checker's
        // timed model's; its one guard is present (guards have no equality).
        let source_system = world.system();
        let mut bytes_request = request.clone();
        bytes_request.input = input.input();
        let bytes_system =
            ModelSystem::new(bytes_request, &mut TestRoot::new().exec()).expect("bytes system");
        let source =
            TimedSystem::new(&source_system, "M", &TestRoot::new().exec()).expect("source timed");
        let bytes = TimedSystem::new(&bytes_system, "test/timed", &TestRoot::new().exec())
            .expect("bytes timed");
        assert_eq!(source.model().clocks(), bytes.model().clocks());
        let identities = |timed: &TimedSystem<'_, '_>| {
            (0..timed.places().len())
                .map(|place| {
                    timed
                        .clock_place_identity(place)
                        .filter(|identity| !identity.is_empty())
                        .expect("each clock place has its original canonical identity")
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(source.places().len(), 1);
        assert_eq!(identities(&source), identities(&bytes));
        assert_eq!(source.model().guards().len(), 1);
        assert_eq!(bytes.model().guards().len(), 1);
        // The reader's time source is the checker's.
        let (_, read_sources, _) = {
            let fixture = FixtureContext::new();
            let mut preparation = fsl_package::input_preparation::InputPreparation::new(
                fixture.bounds(),
                fixture.storage(),
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "timed-model-input",
                },
            );
            bare.direct_dense_tables(
                input.refinement_model(),
                input.input().operations,
                input.timed_model_nodes(),
                input.timed_model_keys(),
                &mut preparation,
            )
            .expect("the derived unit's dense tables")
        };
        let original = &world.package.checker_record().time_sources()[0];
        // The checker's time source; only its model name differs, the source
        // alias `M` against the package identity the package route names.
        let read_source = &read_sources[0];
        let fixture = FixtureContext::new();
        assert_eq!(
            input.input().time_sources[0],
            read_source
                .checked_ref(fixture.bounds(), fixture.storage())
                .expect("time source copy")
        );
        assert_eq!(
            (original.model.as_str(), read_source.model.as_str()),
            ("M", "test/timed")
        );
        assert_eq!(read_source.model_node, original.model_node);
        assert_eq!(read_source.source, original.source);
        assert_eq!(read_source.tick_operation_key, original.tick_operation_key);
        assert_eq!(
            read_source.tick_operation_anchor,
            original.tick_operation_anchor
        );
        assert_eq!(
            (read_source.unit.as_str(), original.unit.as_str()),
            ("ms", "ms")
        );
        assert_eq!(read_source.unit_node, original.unit_node);
        assert_eq!(read_source.time_dimension, original.time_dimension);
        let nodes = &read_sources[0].nominal_nodes;
        // The checker's Time, s and ms nodes, base first; the reader's
        // payloads also carry their source owner.
        assert_eq!(nodes.len(), original.nominal_nodes.len());
        for (read, original) in nodes.iter().zip(&original.nominal_nodes) {
            assert_eq!(read.key, original.key);
            assert_eq!(read.form, original.form);
            assert_eq!(read.origin, original.origin);
            assert_eq!(read.dependencies, original.dependencies);
        }
        let ([time, s, ms], [_, original_s, _]) =
            (nodes.as_slice(), original.nominal_nodes.as_slice())
        else {
            panic!(
                "the dimension, the root s and the derived ms: {}",
                nodes.len()
            );
        };
        assert_eq!(time.key, original.time_dimension);
        assert_eq!(ms.key, original.unit_node);
        assert_eq!(s.dependencies, [time.key.clone()]);
        assert_eq!(ms.dependencies, [time.key.clone(), s.key.clone()]);
        fn unit(
            node: &fsl_semantics::check::TimeNominalNode,
        ) -> &fsl_semantics::value::nominal_payload::UnitPayload {
            match node.nominal_payload() {
                Some(NominalPayload::Unit(payload)) => payload,
                _ => panic!("{:?} carries its unit payload", node.key),
            }
        }
        let (root, checker_root) = (unit(s), unit(original_s));
        assert_eq!(root.target(), None);
        assert_eq!(root.target(), checker_root.target());
        assert_eq!(root.factor(), checker_root.factor());
        assert_eq!(root.offset(), checker_root.offset());
        let conversion = unit(ms);
        assert_eq!(conversion.target(), Some(&s.key));
        assert_eq!(conversion.factor(), &fixture_rational(1, 1000));
        assert!(conversion.offset().is_zero());
    }
}

/// Clock fields are represented by timed places, while terminal self uses
/// the authenticated object declaration rather than a data-only projection.
#[trace("FR-940-AC-75")]
#[test]
fn a_clockful_terminal_package_reaches_model_admission() {
    use fsl_eval::simulation::model::{TerminalClass, TimedSystem};

    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[]),
        "",
        &format!("{DIRECT_DENSE}terminal Done using v on M when {{ true }};\n"),
    );
    let request = world.request();
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the original source operation emits its checked package");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        request.packages,
        V2ReadLimits::fixture(),
    )
    .expect("strictly admit emitted bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("authentic identities");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("authentic equality");
    let handoff = Handoff {
        admitted,
        identities,
        equality,
    };
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        request.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("clockful terminal input admits");
    let mut package_request = request;
    package_request.input = input.input();
    let package = ModelSystem::new(package_request, &mut TestRoot::new().exec())
        .expect("package model system");
    let source = world.system();
    for (system, model) in [(&source, "M"), (&package, "test/timed")] {
        let timed = TimedSystem::new(system, model, &TestRoot::new().exec())
            .expect("clockful timed subject");
        assert_eq!(timed.places().len(), 1);
        let initial = system
            .try_initial(&mut TestRoot::new().exec())
            .expect("initial domain");
        assert_eq!(initial.len(), 1);
        assert_eq!(
            system
                .terminal_class(&initial[0], false, &mut TestRoot::new().exec())
                .expect("terminal classification"),
            TerminalClass::Intended
        );
    }
}

/// Empty and live bounded Timer slots retain the same timed state on both routes.
#[trace("FR-940-AC-78")]
#[test]
fn package_dense_reader_preserves_empty_and_live_clock_collection_slots() {
    use fsl_eval::simulation::model::TimedSystem;
    for live in [false, true] {
        let elements = if live {
            serde_json::json!([{"record": {"type": crate::timed_world::ident("Timer"), "fields": {"n": {"integer": "0"}}}}])
        } else {
            serde_json::json!([])
        };
        let world = crate::timed_world::world_holding(
            &crate::timed_world::timers_document(1, &[("send", &[])]),
            "",
            DIRECT_DENSE,
            &serde_json::json!({"ts": {"sequence": elements}}),
        );
        let handoff = direct_handoff(&world);
        let bare = bare(&handoff);
        let mut request = world.request();
        let input = PackageModelInput::of_bounded(
            &bare,
            request.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the bounded slot model is admitted");
        request.input = input.input();
        let package =
            ModelSystem::new(request, &mut TestRoot::new().exec()).expect("package system");
        let source = world.system();
        let source = TimedSystem::new(&source, "M", &TestRoot::new().exec()).expect("source timed");
        let package = TimedSystem::new(&package, "test/timed", &TestRoot::new().exec())
            .expect("package timed");
        assert_eq!(source.places().len(), 1);
        assert_eq!(
            source.clock_place_identity(0),
            package.clock_place_identity(0)
        );
        let outcomes = [&source, &package].map(|timed| {
            let initial = timed
                .initial(&TestRoot::new().exec())
                .expect("initial slot state");
            assert_eq!(initial.len(), 1);
            let next = timed
                .delay(
                    &initial[0],
                    &fixture_rational(1, 1),
                    &mut TestRoot::new().exec(),
                )
                .expect("delay check")
                .expect("unrestricted delay");
            assert_eq!(
                timed
                    .places()
                    .iter()
                    .filter(|place| timed
                        .live(place, next.discrete(), &TestRoot::new().exec())
                        .expect("live clock reads"))
                    .count(),
                usize::from(live)
            );
            if live {
                assert_eq!(next.clocks().values(), &[fixture_rational(1, 1)]);
            }
            timed
                .state_key(&next, &TestRoot::new().exec())
                .expect("canonical delayed state")
        });
        assert_eq!(outcomes[0], outcomes[1], "live slot: {live}");
    }
}

/// Real analyze model items select the timed engine on both intake routes.
#[trace("FR-850", "FR-940-AC-6")]
#[test]
fn package_direct_dense_model_items_match_source_cli_results() {
    use crate::analyze_cli_support::{analyze, label, package_selection, request_over, Workspace};
    use serde_json::json;
    let body =
        format!("{DIRECT_DENSE}possible Yes using v {{ true }}\npossible No using v {{ false }}\n");
    let world = crate::timed_world::world(&crate::timed_world::document(&["x"], &[]), "", &body);
    let ws = Workspace::new("package-direct-dense-items");
    let path = request_over(
        &ws,
        std::str::from_utf8(&world.extra.unit).expect("unit"),
        &world.documents.document,
        &world
            .documents
            .snapshots
            .values()
            .cloned()
            .collect::<Vec<_>>(),
        json!({"items": [{"claim": "Yes"}, {"claim": "No"}]}),
    );
    let source = analyze(&path);
    let document: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    let (selected, _) = package_selection(&ws, &document["request"]);
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": selected})
            .to_string()
            .as_bytes(),
    );
    let bytes = analyze(&package_path);
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_eq!(label(&source.item(1)), "refuted", "{}", source.document());
    for index in 0..2 {
        assert_eq!(
            bytes.item(index)["record"]["backend"],
            "en-6",
            "{}",
            bytes.document()
        );
        assert_eq!(
            label(&bytes.item(index)),
            label(&source.item(index)),
            "{}",
            bytes.document()
        );
        assert_eq!(
            bytes.item(index)["record"]["method"],
            source.item(index)["record"]["method"]
        );
    }
    assert_eq!(bytes.exit, source.exit);
}

/// Missing graph coverage cannot become a false-claim replay decision.
#[trace(
    "TC-721",
    "FR-940-AC-6",
    "FR-170-AC-4",
    "FR-245-AC-7",
    "FR-255-AC-49",
    "FSpec-FR-461-AC-16"
)]
#[test]
fn gap_a_graph_replay_rechecks_its_certificate_under_the_request_bounds() {
    use fsl_analyze::zone_check::{explore_timed_state_graph, ZoneCheckLimits};
    use fsl_eval::simulation::model::{TimedSystem, DEFAULT_MAX_CLOCKS};
    use fsl_replay::{GraphEvidence, ModelPath, ReplayRefusal, TrapClosure};
    use fsl_route::deadlock::{ItemObligation, ObligationKind};
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("send", &["phase"])]),
        "",
        &format!(
            "{DIRECT_DENSE}\
            pre Enabled using v on M::Call::send {{ self.phase = 0 }}\n\
            post SetPhase using v on M::Call::send {{ self.phase = 1 }}\n\
            possible Reach using v over (c: M::Call) {{ c.phase = 1 }}\n\
            possible Never using v over (c: M::Call) {{ c.phase = 2 }}\n"
        ),
    );
    let request = world.request();
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("emit");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        request.packages,
        V2ReadLimits::fixture(),
    )
    .expect("admit bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("identities");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("equality");
    let handoff = Handoff {
        admitted,
        identities,
        equality,
    };
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        request.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("dense tables and complete data declarations");
    let reach = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Reach")
        .expect("Reach");
    let fixture = FixtureContext::new();
    let read = input.state_graph_claim(
        reach.occurrence().expect("occurrence"),
        1000,
        fixture.bounds(),
        fixture.storage(),
    );
    assert!(
        read.is_ok(),
        "the package route reads a data-bearing state-graph predicate: {:?}",
        read.err()
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &TestRoot::new().exec()).expect("timed source");
    let graph = explore_timed_state_graph(
        &timed,
        ZoneCheckLimits::default(),
        &mut TestRoot::new().exec(),
    )
    .expect("closed graph");
    assert_eq!(graph.nodes.len(), 2, "phase 0 and phase 1");
    assert_eq!(graph.edges.len(), 1, "the actual phase-changing operation");
    let instance = fsl_eval::model_subject::ModelInstance {
        population: request.universes[0].population.clone(),
        key: "c".to_owned(),
    };
    let nodes = || {
        graph
            .nodes
            .iter()
            .map(|node| fsl_replay::StoredCertNode {
                state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(
                    system
                        .state_key(
                            &node.state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &TestRoot::new().exec(),
                        )
                        .expect("state key")
                        .0,
                ),
                automaton_state: 0,
                zone: fsl_replay::StoredZone::new(
                    2,
                    vec![
                        Some((fixture_integer_value(0), false)),
                        Some((fixture_integer_value(0), false)),
                        None,
                        Some((fixture_integer_value(0), false)),
                    ],
                )
                .expect("four bounds"),
                locked: false,
                product: None,
            })
            .collect::<Vec<_>>()
    };
    let edges = || {
        graph
            .edges
            .iter()
            .map(|edge| fsl_replay::CertEdge {
                from: edge.from,
                to: edge.to,
                transition: Some(edge.transition.clone()),
                part: Some(edge.part_index),
                task_transition: None,
                horizon: None,
                silent: None,
            })
            .collect::<Vec<_>>()
    };
    let certificate = |claim: &filament_checked::model::state_graph::CheckedStateGraphClaim| {
        fsl_replay::StoredZoneCertificate {
            obligation: ItemObligation {
                subject: (),
                kind: ObligationKind::StateGraphAuthored(
                    claim.occurrence().expect("occurrence").clone(),
                ),
                reductions: Default::default(),
            },
            scale: fixture_integer_value(1),
            lu_bounds: fsl_replay::LuBounds {
                lower: vec![None],
                upper: vec![None],
            },
            nodes: nodes(),
            edges: edges(),
            initials: graph.initials.clone(),
            components: None,
            non_zeno: None,
            divergence: None,
            admitted: None,
            state_graph: None,
            refinement: None,
            task_product: None,
        }
    };
    let replay = |claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
                  certificate,
                  bytes: Option<u64>| {
        let occurrence = claim.occurrence().expect("occurrence").clone();
        let obligation = fsl_package::ObligationIdentity::new(occurrence.node().clone(), None, 0);
        let fixture = FixtureContext::new();
        let envelope = fsl_replay::GraphEvidenceEnvelope::new(
            obligation.clone(),
            ItemObligation {
                subject: fsl_replay::SubjectIdentity::of(
                    &fsl_eval::model_subject::ModelSubject {
                        simulation: request.clone(),
                        proof_bounds: Vec::new(),
                    },
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("the subject identity fits the fixture bounds"),
                kind: fsl_route::deadlock::ObligationKind::StateGraphAuthored(occurrence.clone()),
                reductions: Default::default(),
            },
            occurrence.clone(),
            occurrence.node().clone(),
            Vec::new(),
            scalar_limits(),
            Vec::new(),
            fsl_foundation::BackendId::new("en-1"),
            crate::fixture_ids::evidence_document(
                &world.package,
                request.clone(),
                claim,
                &GraphEvidence::Trap {
                    stem: ModelPath {
                        initial: 0,
                        steps: Vec::new(),
                    },
                    closure: TrapClosure::StateGraph,
                    over: vec![instance.clone()],
                },
            ),
        )
        .with_zone_certificate(certificate);
        let mut wire = crate::model_settle_support::model_graph_request(
            &world.package,
            &world.documents.document,
            world.documents.snapshots.iter(),
            &world.extra.unit,
        );
        wire.obligation_identity = obligation;
        wire.backend = "en-1".to_owned();
        wire.value_limits = scalar_limits();
        wire.source = std::sync::Arc::new(fsl_replay::ReplaySource::ModelGraph(Box::new(envelope)));
        if let Some(bytes) = bytes {
            wire.stage_limits.insert(
                fsl_foundation::Setting::CertificateCheckMaxCertificateBytes
                    .name()
                    .to_owned(),
                bytes,
            );
        }
        crate::model_intake_support::replay_model_graph(
            wire,
            &world.package,
            &fsl_replay::ModelTraceSubject {
                timed: Some(fsl_replay::TimedReplay {
                    model: "M".to_owned(),
                    exploration: Default::default(),
                    max_clocks: DEFAULT_MAX_CLOCKS,
                    digital: false,
                }),
                initial: request.initial.clone(),
                universes: request.universes.clone(),
                expansion: request.limits.expansion,
                stutter_closure: false,
            },
            fsl_replay::ReplayLimits::default(),
        )
    };
    let reach = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Reach")
        .expect("Reach");
    let valid = certificate(reach);
    let object = reach.over().expect("over").object();
    let owner = object
        .checked_owner_effective_type(fixture.bounds(), fixture.storage())
        .expect("the fixture owner identity fits");
    let object = filament_exact::EffectiveId::construct(
        owner.as_ref(),
        object.original().clone(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the fixture object identity fits");
    let over = system
        .bound_reference(object, &instance, fixture.bounds(), fixture.storage())
        .expect("reference construction fits the fixture limits")
        .expect("bound c");
    assert!(matches!(
        fsl_replay::check_zone_certificate(
            fsl_replay::ZoneCertificateRequest {
                identity: system.identity_limits(),
                subject: fsl_replay::checked_subject(&request, Vec::new())
                    .expect("the zone subject names its package"),
                package_provision: Ok(Some(&crate::timed_world::package_provision(
                    &world.package,
                    request.limits.emit,
                ))),
                model: "M",
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: fsl_replay::CertifiedItem::StateGraph {
                    claim: reach,
                    over: Some(&over)
                },
            },
            &valid.obligation,
            &fsl_replay::read_stored_certificate(&valid, &TestRoot::new().exec())
                .expect("a matrix"),
            fsl_replay::CertificateCheckLimits::default(),
            &mut TestRoot::new().exec()
        )
        .expect("valid certificate checked"),
        fsl_replay::ZoneCertificateVerdict::Accepted
    ));
    // The package route has no checked source graph: its claim record holds
    // no declaration span, and the checker identifies it by the admitted
    // package's form alone.
    let package_request = fsl_eval::simulation::model::ModelSimulationRequest {
        input: input.input(),
        ..request.clone()
    };
    // The package route names a timed model by the alias its own table holds.
    let package_model = package_request
        .input
        .time_sources
        .first()
        .expect("the package's time source")
        .model()
        .to_owned();
    let package_check = |claim: &filament_checked::model::state_graph::CheckedStateGraphClaim| {
        let subject = fsl_replay::checked_subject(&package_request, Vec::new())
            .expect("the package subject names its owner");
        assert!(matches!(
            subject.package,
            fsl_replay::SubjectPackage::Package(_)
        ));
        fsl_replay::check_zone_certificate(
            fsl_replay::ZoneCertificateRequest {
                identity: system.identity_limits(),
                subject,
                package_provision: Ok(None),
                model: &package_model,
                max_clocks: DEFAULT_MAX_CLOCKS,
                item: fsl_replay::CertifiedItem::StateGraph {
                    claim,
                    over: Some(&over),
                },
            },
            &valid.obligation,
            &fsl_replay::read_stored_certificate(&valid, &TestRoot::new().exec())
                .expect("a matrix"),
            fsl_replay::CertificateCheckLimits::default(),
            &mut TestRoot::new().exec(),
        )
    };
    let rebuilt = input
        .state_graph_claim(
            reach.occurrence().expect("occurrence"),
            1000,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the package route rebuilds Reach");
    let checked = package_check(&rebuilt);
    assert!(
        matches!(checked, Ok(fsl_replay::ZoneCertificateVerdict::Accepted)),
        "{checked:?}"
    );
    let other = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Never")
        .expect("Never");
    let other = input
        .state_graph_claim(
            other.occurrence().expect("occurrence"),
            1000,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the package route rebuilds Never");
    assert!(matches!(
        package_check(&other),
        Err(fsl_replay::ZoneCertificateRefusal::IdentityMismatch { .. })
    ));
    let fsl_replay::ReplayResult::ModelGraph(actual) =
        replay(reach, certificate(reach), None).expect("intact coverage admits")
    else {
        panic!("graph result");
    };
    assert!(
        !matches!(
            actual.settlement,
            fsl_replay::GraphReplaySettlement::Reproduced
        ),
        "the reachable phase-1 target defeats the forged trap"
    );
    let mut missing_initial = certificate(reach);
    missing_initial.initials = vec![graph.edges[0].to];
    let mut missing_successor = valid;
    missing_successor.edges.clear();
    for tampered in [missing_initial, missing_successor] {
        assert!(
            matches!(
                replay(reach, tampered, None),
                Err(ReplayRefusal::ModelGraphMismatch {
                    member: "zone_certificate"
                })
            ),
            "coverage failure must refuse before deciding the claim"
        );
    }
    let never = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == "Never")
        .expect("Never");
    let fsl_replay::ReplayResult::ModelGraph(actual) =
        replay(never, certificate(never), None).expect("complete false-claim certificate admits")
    else {
        panic!("graph result");
    };
    assert!(
        matches!(
            actual.settlement,
            fsl_replay::GraphReplaySettlement::Reproduced
        ),
        "complete graph coverage still replays a genuine false claim"
    );

    let bounded = replay(never, certificate(never), Some(1))
        .expect("replay accepts the caller's certificate-check bound");
    let fsl_replay::ReplayResult::ModelGraph(bounded) = bounded else {
        panic!("graph result");
    };
    assert!(
        matches!(
            bounded.settlement,
            fsl_replay::GraphReplaySettlement::Stopped(fsl_replay::ReachedLimit {
                limit: fsl_replay::ModelCheckLimit::CertificateMaxBytes,
                value: 1,
            })
        ),
        "graph replay rechecks its certificate under the caller's byte limit"
    );
}

/// The Counter domain package with no operation.
fn still_document() -> Vec<u8> {
    crate::model_world::still_counter().document
}

/// The admitted bytes `package` was written to, with the identity and
/// equality rows of its handoff.
struct Handoff {
    admitted: fsl_package::CheckedPackageV2,
    identities: fsl_package::ReadIdentityRows,
    equality: fsl_package::ReadEqualityRows,
}

fn handoff(package: &CheckedPackage, documents: &ModelDocuments) -> Handoff {
    let emission = fsl_package::emit(
        package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the written bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("the identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
    )
    .expect("the equality rows");
    Handoff {
        admitted,
        identities,
        equality,
    }
}

fn bare(handoff: &Handoff) -> BarePackage<'_> {
    BarePackage::new(&handoff.admitted)
        .with_supply(
            BareSupply {
                identities: &handoff.identities,
                equality: Some(&handoff.equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds()),
        )
        .expect("the fixture budget admits the supply")
}

/// The state keys of `system`'s initial states, in order.
fn initial_keys(system: &ModelSystem<'_>) -> Vec<Vec<u8>> {
    system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .iter()
        .map(|state| {
            system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &TestRoot::new().exec(),
                )
                .expect("a state key")
                .0
        })
        .collect()
}

/// FR-940-AC-6 (model-check input half), FR-531: over a Counter package whose
/// model declares no operation, the package route builds the model-check
/// input once from the admitted bytes and handoff rows, and the model system
/// over it has the source route's populations, requires-bound roots and
/// initial state keys.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn the_package_route_input_builds_the_source_route_model_system() {
    let model = still_document();
    let (package, _) = package_with_clauses(&model, "", &[]);
    let mut documents = ModelDocuments::new(model);
    let start = documents.start("start", &[("a", 1), ("b", 2)]);
    let source = subject(&package, &documents, vec![start], &["a", "b"]);
    let handoff = handoff(&package, &documents);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads every form");
    let mut request = source.simulation.clone();
    request.input = input.input();
    assert!(request.source_package().is_none());
    assert!(source.simulation.source_package().is_some());

    let over_source = ModelSystem::new(source.simulation.clone(), &mut TestRoot::new().exec())
        .expect("the source admits");
    let over_bytes =
        ModelSystem::new(request, &mut TestRoot::new().exec()).expect("the package route admits");
    assert_eq!(
        format!("{:?}", over_source.populations()),
        format!("{:?}", over_bytes.populations())
    );
    assert_eq!(
        over_source.rooted_domains(&TestRoot::new().exec()),
        over_bytes.rooted_domains(&TestRoot::new().exec())
    );
    assert_eq!(initial_keys(&over_source), initial_keys(&over_bytes));
    assert_eq!(initial_keys(&over_bytes).len(), 1);
    assert!(over_bytes.source_package().is_none());
}

/// An operation parameter resolves its unit from authenticated source declarations.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn package_operation_parameters_read_admitted_unit_names() {
    let mut model: serde_json::Value = serde_json::from_slice(&document(true)).expect("model JSON");
    let counter = model["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|node| node["identity"] == "ix://test/counter/Counter")
        .expect("Counter");
    let set_to = counter["operations"]
        .as_array_mut()
        .expect("operations")
        .iter_mut()
        .find(|operation| operation["name"] == "setTo")
        .expect("setTo");
    set_to["params"][0]["typeRef"] = serde_json::json!("ix://filament/unit/ms");
    let model = serde_json::to_vec(&model).expect("model bytes");
    let (package, _) = package_with_clauses(
        &model,
        "dimension Time;\nunit ms : Time = rational(1, 1);\n",
        &[],
    );
    let documents = ModelDocuments::new(model);
    let handoff = handoff(&package, &documents);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the admitted unit names rebuild quantity-parameter operations");
    let source = ModelCheckInput::source(&package);
    assert_eq!(input.input().operations, source.operations);
    let parameter = source
        .types
        .object_types()
        .flat_map(|object| source.operations.declared_by(object.key()).iter())
        .find(|operation| operation.name() == "setTo")
        .expect("setTo remains declared");
    assert!(
        matches!(
            &parameter.parameters()[0].1,
            filament_exact::ValueType::Quantity(_)
        ),
        "{parameter:?}"
    );
}

/// The class of each state `system` reaches from its initial states, in
/// breadth-first order.
fn terminal_classes(
    system: &ModelSystem<'_>,
) -> Vec<(Vec<u8>, fsl_eval::simulation::model::TerminalClass)> {
    let mut queue: std::collections::VecDeque<_> = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .collect();
    let mut seen: Vec<Vec<u8>> = Vec::new();
    let mut classes = Vec::new();
    while let Some(state) = queue.pop_front() {
        let key = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("a state key")
            .0;
        if seen.contains(&key) {
            continue;
        }
        seen.push(key.clone());
        let expansion = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("expands");
        let class = system
            .terminal_class(
                &state,
                !expansion.successors.is_empty(),
                &mut TestRoot::new().exec(),
            )
            .expect("the class reads");
        classes.push((key, class));
        queue.extend(expansion.successors.into_iter().map(|(_, next)| next));
    }
    classes
}

#[trace("TC-519", "FR-124-AC-5", "FR-124-AC-8", "TC-1076", "FR-391-AC-9")]
#[test]
fn terminal_when_population_and_self_classify_equally_on_both_routes() {
    use fsl_eval::simulation::model::TerminalClass;
    for (predicate, empty) in [
        ("self.value = 3", TerminalClass::Intended),
        (
            "forall(c in M::counters : c.value = 3)",
            TerminalClass::Intended,
        ),
        (
            "exists(c in M::counters : c.value = 3)",
            TerminalClass::Deadlocked,
        ),
    ] {
        for (objects, expected) in [
            (vec![("a", 3), ("b", 3)], TerminalClass::Intended),
            (vec![("a", 1), ("b", 2)], TerminalClass::Deadlocked),
            (vec![], empty),
        ] {
            let model = still_document();
            let body = format!("terminal Done using v on M when {{ {predicate} }};\n");
            let (package, _) = package_with_clauses(&model, &body, &[]);
            let mut documents = ModelDocuments::new(model);
            let start = documents.start("start", &objects);
            let keys: Vec<_> = objects.iter().map(|(key, _)| *key).collect();
            let source = subject(&package, &documents, vec![start], &keys);
            let handoff = handoff(&package, &documents);
            let bare = bare(&handoff);
            let input = PackageModelInput::of_bounded(
                &bare,
                &documents.packages,
                ModelNormalizationLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("package input");
            let mut request = source.simulation.clone();
            request.input = input.input();
            for system in [
                ModelSystem::new(source.simulation, &mut TestRoot::new().exec())
                    .expect("source system"),
                ModelSystem::new(request, &mut TestRoot::new().exec()).expect("package system"),
            ] {
                let states = terminal_classes(&system);
                assert_eq!(states.len(), 1);
                assert_eq!(states[0].1, expected, "{predicate}, {objects:?}");
            }
        }
    }
}

/// FR-411, FR-940, FR-124: a package holding a `terminal` declaration builds
/// the package-route input, which reads the declaration from its admitted
/// terminal row and classifies every reachable state as the source route does
/// for `terminal any`, `terminal when` over `self`, and no declaration.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_route_input_reads_a_terminal_declaration_as_the_source_does() {
    use fsl_eval::simulation::model::TerminalClass;
    for (declaration, expect_intended) in [
        ("", false),
        ("terminal Halt using v on M any;\n", true),
        (
            "terminal Done using v on M when { self.value = 3 };\n",
            true,
        ),
        (
            "terminal Done using v on M when { self.value = 2 };\n",
            false,
        ),
    ] {
        let model = document(false);
        let body = format!("{CONTRACT}{declaration}");
        let (package, _) = package_with_clauses(&model, &body, &[]);
        let mut documents = ModelDocuments::new(model);
        let start = documents.start("start", &[("a", 0)]);
        let source = subject(&package, &documents, vec![start], &["a"]);
        let handoff = handoff(&package, &documents);
        let bare = bare(&handoff);
        let input = PackageModelInput::of_bounded(
            &bare,
            &documents.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package route reads the terminal declaration");
        let mut request = source.simulation.clone();
        request.input = input.input();
        let over_bytes = ModelSystem::new(request, &mut TestRoot::new().exec())
            .expect("the package route admits");
        let over_source = ModelSystem::new(source.simulation, &mut TestRoot::new().exec())
            .expect("the source admits");
        let (from_bytes, from_source) = (
            terminal_classes(&over_bytes),
            terminal_classes(&over_source),
        );
        assert_eq!(from_bytes, from_source, "{declaration}");
        let source_keys = ModelCheckInput::source(&package).terminal_keys();
        let package_keys = input.input().terminal_keys();
        assert_eq!(
            source_keys.mismatch(&package_keys),
            None,
            "{declaration}: the declarations join by selection identity"
        );
        assert_eq!(source_keys, package_keys, "{declaration}");
        assert_eq!(
            from_source
                .iter()
                .any(|(_, class)| *class == TerminalClass::Intended),
            expect_intended,
            "{declaration}"
        );
    }
}

/// The canonical keys of every state `system` reaches from its initial
/// states, in breadth-first order, with each state's successor keys.
fn reachable(system: &ModelSystem<'_>) -> Vec<(Vec<u8>, Vec<Vec<u8>>)> {
    let key = |state: &<ModelSystem<'_> as TransitionSystem>::State| {
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("a state key")
            .0
    };
    let mut queue: std::collections::VecDeque<_> = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .collect();
    let mut seen = Vec::new();
    while let Some(state) = queue.pop_front() {
        let at = key(&state);
        if seen.iter().any(|(known, _)| *known == at) {
            continue;
        }
        let expansion = system
            .successors(&state, &mut TestRoot::new().exec())
            .expect("expands");
        let next: Vec<_> = expansion
            .successors
            .into_iter()
            .map(|(_, next)| next)
            .collect();
        seen.push((at, next.iter().map(key).collect()));
        queue.extend(next);
    }
    seen
}

/// FR-940, FR-850: a model whose domain package declares operations is built
/// over a package-route input with the operation table S3 declares for its
/// selected domain packages, so its steps reach the source route's states
/// with the source route's successors, rather than being refused.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_route_system_steps_the_operations_of_its_domain_packages() {
    let model = document(false);
    let (package, _) = package_with_clauses(&model, "", &[]);
    let mut documents = ModelDocuments::new(model);
    let start = documents.start("start", &[("a", 1)]);
    let source = subject(&package, &documents, vec![start], &["a"]);
    let handoff = handoff(&package, &documents);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package holds no unread node");
    assert_eq!(
        input.input().operations,
        package.checked().scope().operations(),
        "the package route declares the source route's operations"
    );
    assert_ne!(
        *package.checked().scope().operations(),
        filament_checked::model::operation::OperationTable::default(),
        "the Counter declares operations"
    );
    let mut request = source.simulation.clone();
    request.input = input.input();
    let over_bytes = ModelSystem::new(request, &mut TestRoot::new().exec())
        .expect("the package route admits operations");
    let over_source = ModelSystem::new(source.simulation, &mut TestRoot::new().exec())
        .expect("the source admits");
    let (from_bytes, from_source) = (reachable(&over_bytes), reachable(&over_source));
    assert_eq!(from_bytes, from_source);
    assert!(
        from_source.iter().any(|(_, next)| !next.is_empty()),
        "the operations step the counter"
    );
}

/// FR-531: the source route's input reads the source package's tables and
/// evaluates through the source package.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn the_source_route_input_reads_the_source_package() {
    let model = document(false);
    let (package, _) = package_with_clauses(&model, CONTRACT, &[]);
    let input = ModelCheckInput::source(&package);
    let graph = package.checker_record();
    let scope = package.checked().scope();
    assert!(std::ptr::eq(input.types, scope.types()));
    assert!(std::ptr::eq(input.operations, scope.operations()));
    let names: Vec<&str> = input
        .state_clauses
        .iter()
        .map(|clause| clause.name.as_str())
        .collect();
    let checked: Vec<&str> = graph
        .checked()
        .state_clauses()
        .iter()
        .map(|clause| clause.name())
        .collect();
    assert_eq!(names, checked);
    assert_eq!(names.len(), 2);
    assert!(input
        .source_package()
        .is_some_and(|source| std::ptr::eq(source, package.as_ref())));
}

/// FR-940, FR-850 (QSL-2425): over a Counter package whose domain package
/// declares its operations, EN-1 checks the package form of each temporal
/// clause, read from the package route's admitted bytes by its node key,
/// through letters that evaluate its `holds` atoms keyed by node, and gives
/// the source route's outcome: `Bounded` proved and `AtMostTwo` refuted with
/// the same counterexample.
#[trace("TC-2958", "FR-940-AC-6")]
#[trace("TC-2410", "FR-850-AC-2")]
#[test]
fn the_model_checker_decides_a_package_form_clause_as_its_source_form() {
    use fsl_analyze::model_check::{check_model, ModelCheckRequest};
    use fsl_replay::{ModelCheckItem, ModelCheckLimits};
    let model = document(false);
    let (package, _) = package_with_clauses(
        &model,
        "",
        &[
            ("Bounded", "", "always holds(c.value <= 3)"),
            ("AtMostTwo", "", "always holds(c.value <= 2)"),
        ],
    );
    let mut documents = ModelDocuments::new(model);
    let start = documents.start("start", &[("a", 0)]);
    let source = subject(&package, &documents, vec![start], &["a"]);
    let handoff = handoff(&package, &documents);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package holds no unread node");
    let mut over_bytes = source.simulation.clone();
    over_bytes.input = input.input();
    let source_system = ModelSystem::new(source.simulation.clone(), &mut TestRoot::new().exec())
        .expect("the source admits");
    let package_system = ModelSystem::new(over_bytes.clone(), &mut TestRoot::new().exec())
        .expect("the package route admits");
    fn run(
        simulation: &fsl_eval::simulation::model::ModelSimulationRequest<'_>,
        item: ModelCheckItem<'_>,
    ) -> Result<String, String> {
        check_model(
            ModelCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation: simulation.clone(),
                    proof_bounds: Vec::new(),
                },
                item,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
                reductions: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .map(|outcome| format!("{outcome:?}"))
        .map_err(|refusal| format!("{refusal:?}"))
    }
    let mut verdicts = Vec::new();
    for node in package.checked().temporal_clauses() {
        let key = node.identity();
        let (package_source_clause, _package_evaluator_clause) = input
            .temporal_clause_with_source(
                &filament_semantic_value::provenance::OccurrenceKey::new(
                    key.clone(),
                    node.claim().clone(),
                ),
                filament_semantic_value::checking::CheckingLimits::default().nodes(),
                TestRoot::new().bounds(),
                TestRoot::new().exec().builder(),
            )
            .unwrap_or_else(|refusal| panic!("{}: {refusal}", node.clause().name()));
        let source_letters = source_system
            .clause_letters(node, &TestRoot::new().exec())
            .expect("source letters");
        let package_letters = package_system
            .package_clause_letters(&package_source_clause, &key, &TestRoot::new().exec())
            .expect("package letters");
        let from_source = run(
            &source.simulation,
            ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &source_letters,
            },
        );
        let from_package = run(
            &over_bytes,
            ModelCheckItem::Clause {
                clause: &package_source_clause,
                letters: &package_letters,
            },
        );
        assert_eq!(from_package, from_source, "{}", node.clause().name());
        verdicts.push(from_package.expect("checked").starts_with("Holds"));
    }
    assert_eq!(verdicts, [true, false], "Bounded holds, AtMostTwo does not");
}

/// FR-940-AC-6 (deadlock-freedom, QSL-2403's engine half): EN-1 decides the
/// derived deadlock-freedom item over the package route's model system with
/// the source route's outcome, for a Counter whose operations stay enabled
/// and for one whose model declares none, which deadlocks at its start.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn the_model_checker_decides_deadlock_freedom_over_the_package_route_as_over_source() {
    use fsl_analyze::model_check::{check_model, ModelCheckRequest};
    use fsl_replay::{ModelCheckItem, ModelCheckLimits};
    let mut verdicts = Vec::new();
    for model in [document(false), still_document()] {
        let (package, _) = package_with_clauses(&model, "", &[]);
        let mut documents = ModelDocuments::new(model);
        let start = documents.start("start", &[("a", 0)]);
        let source = subject(&package, &documents, vec![start], &["a"]);
        let handoff = handoff(&package, &documents);
        let bare = bare(&handoff);
        let input = PackageModelInput::of_bounded(
            &bare,
            &documents.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package holds no unread node");
        let mut over_bytes = source.simulation.clone();
        over_bytes.input = input.input();
        let run = |simulation: fsl_eval::simulation::model::ModelSimulationRequest<'_>| {
            check_model(
                ModelCheckRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    workers: 1,
                    temporal_clock_selections: &[],
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation,
                        proof_bounds: Vec::new(),
                    },
                    item: ModelCheckItem::DeadlockFreedom,
                    max_depth: None,
                    limits: ModelCheckLimits::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                    reductions: Default::default(),
                },
                &mut TestRoot::new().exec(),
            )
            .map(|outcome| format!("{outcome:?}"))
            .map_err(|refusal| format!("{refusal:?}"))
        };
        let from_source = run(source.simulation.clone());
        let from_package = run(over_bytes);
        assert_eq!(from_package, from_source);
        verdicts.push(from_package.expect("checked").starts_with("Holds"));
    }
    assert_eq!(verdicts, [true, false], "the still Counter deadlocks");
}

/// FR-850-AC-2, FR-940-AC-6 (deadlock-freedom, QSL-2403): over a Counter
/// world whose model declares no operation, so it deadlocks at its start,
/// the derived deadlock-freedom item settles through `derived_model_item`
/// with the same record on the package route as on the source route, its
/// anchor and terminal declarations joined against the admitted package;
/// and the counterexample replays from the package bytes and the handoff
/// files with the source replay's settlement.
#[trace("TC-2410", "FR-850-AC-2")]
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_route_deadlock_settles_and_replays_as_the_source_deadlock() {
    use crate::model_world::{still_counter, Clause, World, INFINITE};
    let world = World::new(
        still_counter(),
        "",
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 3)",
        }],
        &[("c", serde_json::json!({"value": {"integer": "0"}}))],
    );
    let replayed = deadlock_parity(&world, true);
    assert!(matches!(
        replayed,
        Some(fsl_replay::ModelTraceValue::Truth(false))
    ));
}

/// FR-411, FR-940, FR-128-AC-6: under `terminal when q(3 - self.value) = 0`
/// (`q` divides 6 by its argument, a Kernel function), the deadlock item is
/// refuted by an undefined evaluation at the terminal predicate, and the
/// package route settles it, and replays it through the terminal locus its
/// admitted node names, as the source route does.
#[trace("TC-2958", "FR-940-AC-6")]
#[trace("TC-539", "FR-128-AC-6")]
#[test]
fn a_package_route_undefined_terminal_replays_as_the_source_undefined_terminal() {
    use crate::model_world::{counter, Clause, World, INFINITE};
    let world = World::with_kernel_functions(
        counter(),
        &format!("{CONTRACT}terminal Done using v on M when {{ q(3 - self.value) = 0 }};\n"),
        "function q using v(x: Integer): Integer pure { 6 mod x }\n",
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 3)",
        }],
        &[("c", serde_json::json!({"value": {"integer": "0"}}))],
    );
    let replayed = deadlock_parity(&world, true);
    assert!(matches!(
        replayed,
        Some(fsl_replay::ModelTraceValue::Undefined(_))
    ));
}

/// The deadlock-freedom item over `world`, settled and replayed on both
/// routes, which must agree; the source replay's settlement.
fn deadlock_parity(
    world: &crate::model_world::World,
    expects_refuted: bool,
) -> Option<fsl_replay::ModelTraceValue> {
    deadlock_parity_with_terminal_variant(world, expects_refuted, None)
}

/// FSpec TC-523's typed ModelTrace oracle: preserve the full counterexample,
/// replay it against a model whose terminal predicate names value 3, and
/// replay a truncated prefix that stops while `inc` remains enabled.
#[trace("FSpec-TC-523", "FR-071-AC-34", "FR-128-AC-19")]
#[test]
fn typed_model_subject_replays_deadlock_and_detects_enabled_inc_parity() {
    let base = counter_with(CONTRACT);
    let terminal = counter_with(&format!(
        "{CONTRACT}terminal Done using v on M when {{ self.value = 3 }};\n"
    ));
    let result = deadlock_parity_with_terminal_variant(&base, true, Some(&terminal));
    assert!(matches!(
        result,
        Some(fsl_replay::ModelTraceValue::Truth(false))
    ));
}

fn deadlock_parity_with_terminal_variant(
    world: &crate::model_world::World,
    expects_refuted: bool,
    terminal_variant: Option<&crate::model_world::World>,
) -> Option<fsl_replay::ModelTraceValue> {
    use crate::derived_request_support::derived_model_item;
    use filament_exact::Cancel;
    use fsl_analyze::analyze::DeadlineSupply;
    use fsl_analyze::analyze::{
        analyze_items, deadlock_model_item, AnalyzeLimits, Engine, Engines, PackageDeadlockSubject,
        RunInput, TemporalItem,
    };
    use fsl_route::request::{DerivedLimits, ItemKind};
    let subject = world.subject(&["c"]);
    let context = crate::derived_request_support::subject_context(&subject);
    let written =
        crate::derived_request_support::written(&subject, &context, &DerivedLimits::default());
    let derived = &written.items()[1];
    assert_eq!(derived.item_kind(), Some(ItemKind::DeadlockFreedom));
    let obligation = crate::derived_request_support::model_obligation(
        written.obligation(derived.index()).expect("its obligation"),
        &subject,
    );
    let form = TemporalItem {
        item_kind: ItemKind::DeadlockFreedom,
        ..TemporalItem::default()
    };
    let run = RunInput::source(&world.package);
    let source_item = || {
        deadlock_model_item(
            &run,
            &world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &world.extra.provision,
            derived.occurrence(),
            &form,
            &TestRoot::new().exec(),
        )
        .expect("the fixture subject fits")
        .expect("the derived target is formed")
    };
    let handoff = world.handoff();
    let bare = handoff.bare();
    let input = PackageModelInput::of_bounded(
        &bare,
        world.binding(&["c"]).packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads every form");
    let package_item = || {
        PackageDeadlockSubject::new(
            &input,
            &handoff.bytes,
            handoff.supply(),
            world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            derived.occurrence(),
            &form,
            &TestRoot::new().exec(),
        )
        .expect("the fixture package subject fits")
        .model_item()
    };

    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
        .expect("one engine");
    let settled = |item: fsl_analyze::analyze::ModelItem<'_>| {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = derived_model_item(derived, &obligation, item).expect("the join admits");
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let mut records = analyze_items(
            &engines,
            vec![item],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request");
        records.remove(0)
    };
    let from_source = settled(source_item());
    let from_package = settled(package_item());
    let (Some(source_terminal), Some(package_terminal)) =
        (from_source.terminal(), from_package.terminal())
    else {
        panic!("source and package routes both produce terminal records");
    };
    assert_eq!(
        source_terminal.request_index(),
        package_terminal.request_index()
    );
    assert_eq!(
        matches!(source_terminal.value(), fsl_replay::TerminalValue::Refuted),
        expects_refuted
    );
    assert_eq!(
        matches!(package_terminal.value(), fsl_replay::TerminalValue::Refuted),
        expects_refuted
    );
    assert_eq!(
        matches!(
            source_terminal.value(),
            fsl_replay::TerminalValue::Proved { .. }
        ),
        !expects_refuted
    );
    assert_eq!(
        matches!(
            package_terminal.value(),
            fsl_replay::TerminalValue::Proved { .. }
        ),
        !expects_refuted
    );
    assert_eq!(source_terminal.backend(), package_terminal.backend());
    assert_eq!(source_terminal.diagnostic(), package_terminal.diagnostic());
    let (Some(source_check), Some(package_check)) = (
        from_source.model_check.as_deref(),
        from_package.model_check.as_deref(),
    ) else {
        panic!("source and package routes both retain their model-check records");
    };
    assert_eq!(
        matches!(&source_check.value(), fsl_replay::TerminalValue::Refuted),
        expects_refuted
    );
    assert_eq!(
        matches!(&package_check.value(), fsl_replay::TerminalValue::Refuted),
        expects_refuted
    );
    assert_eq!(
        matches!(
            &source_check.value(),
            fsl_replay::TerminalValue::Proved { .. }
        ),
        !expects_refuted
    );
    assert_eq!(
        matches!(
            &package_check.value(),
            fsl_replay::TerminalValue::Proved { .. }
        ),
        !expects_refuted
    );
    assert_eq!(source_check.label(), package_check.label());
    assert_eq!(source_check.basis(), package_check.basis());
    assert_eq!(source_check.execution(), package_check.execution());
    assert_eq!(source_check.truth(), package_check.truth());
    assert_eq!(source_check.method(), package_check.method());
    assert_eq!(source_check.depth(), package_check.depth());
    assert_eq!(source_check.limits(), package_check.limits());
    assert_eq!(source_check.limit_reached(), package_check.limit_reached());
    assert_eq!(
        source_check.counterexample(),
        package_check.counterexample()
    );
    assert_eq!(source_check.exploration(), package_check.exploration());

    let outcome =
        fsl_analyze::model_check::check_model(source_item().request, &mut TestRoot::new().exec())
            .expect("checked");
    let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        assert!(
            !expects_refuted && matches!(outcome, fsl_replay::ModelCheckOutcome::Holds { .. }),
            "outcome disagrees with the expected route disposition: {outcome:?}"
        );
        return None;
    };
    let replay_cancel = filament_exact::Cancel::new();
    let mut source_output_owner = fixture_output_admission();
    let source_replay = crate::model_settle_support::replay_model_item(
        source_item(),
        &counterexample,
        &replay_cancel,
        &mut source_output_owner,
    )
    .expect("the source replays");
    let mut package_output_owner = fixture_output_admission();
    let package_replay = crate::model_settle_support::replay_model_item(
        package_item(),
        &counterexample,
        &replay_cancel,
        &mut package_output_owner,
    )
    .expect("the bytes replay");
    let (
        fsl_replay::ModelTraceObservation::Reproduced {
            value: source_value,
            trace_position: source_position,
        },
        fsl_replay::ModelTraceObservation::Reproduced {
            value: package_value,
            trace_position: package_position,
        },
    ) = (source_replay.settlement(), package_replay.settlement())
    else {
        panic!(
            "source and package replays settle as reproduced: {:?} vs {:?}",
            source_replay.settlement(),
            package_replay.settlement()
        );
    };
    assert_eq!(source_value, package_value);
    assert_eq!(source_position, package_position);
    assert_eq!(package_replay.hints(), source_replay.hints());
    assert_eq!(
        source_replay
            .terminals()
            .mismatch(package_replay.terminals()),
        None
    );
    if let Some(terminal_world) = terminal_variant {
        assert!(matches!(
            source_replay.settlement(),
            fsl_replay::ModelTraceObservation::Reproduced {
                value: fsl_replay::ModelTraceValue::Truth(false),
                ..
            }
        ));

        let terminal_handoff = terminal_world.handoff();
        let terminal_bare = terminal_handoff.bare();
        let terminal_input = PackageModelInput::of_bounded(
            &terminal_bare,
            terminal_world.binding(&["c"]).packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the terminal variant is admissible");
        let terminal_item = PackageDeadlockSubject::new(
            &terminal_input,
            &terminal_handoff.bytes,
            terminal_handoff.supply(),
            terminal_world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            derived.occurrence(),
            &form,
            &TestRoot::new().exec(),
        )
        .expect("the fixture terminal subject fits")
        .model_item();
        let mut terminal_output_owner = fixture_output_admission();
        let terminal_replay = crate::model_settle_support::replay_model_item(
            terminal_item,
            &counterexample,
            &replay_cancel,
            &mut terminal_output_owner,
        )
        .expect("the typed package route replays the same model trace");
        let violated = fsl_replay::ReplayResultVerdict::from_category(
            filament_semantic_value::catalog::Category::Violation,
        );
        let success = fsl_replay::ReplayResultVerdict::from_category(
            filament_semantic_value::catalog::Category::Success,
        );
        assert!(matches!(
            terminal_replay.into_observations().0,
            fsl_replay::ModelTraceObservation::Inconclusive(
                fsl_replay::DisagreementCause::Verdicts {
                    proved,
                    replayed,
                }
            ) if proved == violated && replayed == success
        ));

        let mut enabled_inc = counterexample.fixture_copy();
        enabled_inc
            .prefix
            .pop()
            .expect("the deadlock trace reaches terminal value 3 via inc");
        let mut source_output_owner = fixture_output_admission();
        let source_prefix = crate::model_settle_support::replay_model_item(
            source_item(),
            &enabled_inc,
            &replay_cancel,
            &mut source_output_owner,
        )
        .expect("the source prefix replays");
        let mut package_output_owner = fixture_output_admission();
        let package_prefix = crate::model_settle_support::replay_model_item(
            package_item(),
            &enabled_inc,
            &replay_cancel,
            &mut package_output_owner,
        )
        .expect("the package prefix replays");
        for replay in [source_prefix, package_prefix] {
            assert!(matches!(
                replay.into_observations().0,
                fsl_replay::ModelTraceObservation::Inconclusive(
                    fsl_replay::DisagreementCause::Verdicts {
                        proved,
                        replayed,
                    }
                ) if proved == violated && replayed == success
            ));
        }
    }
    let fsl_replay::ModelTraceObservation::Reproduced { value, .. } =
        source_replay.into_observations().0
    else {
        panic!("the source replay reproduces its counterexample");
    };
    Some(value)
}

/// The Counter world under `body`, with one clause and one counter at 0.
fn counter_with(body: &str) -> crate::model_world::World {
    use crate::model_world::{counter, Clause, World, INFINITE};
    World::new(
        counter(),
        body,
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 3)",
        }],
        &[("c", serde_json::json!({"value": {"integer": "0"}}))],
    )
}

/// FR-411 "Deadlock-freedom verdict join", FR-940: a derived deadlock-freedom
/// item over the Counter unit with `terminal when { self.value = 3 }` is not
/// refused `TerminalDeclaration` on the package route: the declarations are
/// keyed by their model's selection identity on both routes, and the item
/// settles, and replays, equal on both.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_route_deadlock_item_joins_a_terminal_declaration_as_the_source_does() {
    // With `terminal any` there is no derived item (FR-411), so the item is
    // written over the `when` declaration; `terminal any` joins by its keys
    // (the terminal-class parity test above).
    let world = counter_with(&format!(
        "{CONTRACT}terminal Done using v on M when {{ self.value = 3 }};\n"
    ));
    deadlock_parity(&world, false);
}

/// FR-411-AC-5 (package route): for a derived deadlock-freedom item written
/// over the `when` package, an EN-1 run over the package route's no-declaration
/// package is refused `TerminalDeclaration` (`stale_dependency`/
/// `content-mismatch`), naming the model's selection identity, the `when`
/// terminal node key and none; over the `when` package itself the join admits.
#[trace("TC-1142", "FR-411-AC-5")]
#[test]
fn a_package_route_run_over_another_terminal_declaration_is_refused_as_the_source_is() {
    use crate::derived_request_support::derived_model_item;
    use fsl_analyze::analyze::DeadlineSupply;
    use fsl_analyze::analyze::DerivedItemMismatch;
    use fsl_analyze::analyze::{AnalyzeLimits, PackageDeadlockSubject, TemporalItem};
    use fsl_route::request::{DerivedLimits, ItemKind};

    let when = counter_with(&format!(
        "{CONTRACT}terminal Done using v on M when {{ self.value = 3 }};\n"
    ));
    let none = counter_with(CONTRACT);
    let subject = when.subject(&["c"]);
    let context = crate::derived_request_support::subject_context(&subject);
    let written =
        crate::derived_request_support::written(&subject, &context, &DerivedLimits::default());
    let derived = &written.items()[1];
    assert_eq!(derived.item_kind(), Some(ItemKind::DeadlockFreedom));
    let obligation = crate::derived_request_support::model_obligation(
        written.obligation(derived.index()).expect("its obligation"),
        &subject,
    );
    let form = TemporalItem {
        item_kind: ItemKind::DeadlockFreedom,
        ..TemporalItem::default()
    };
    let join = |world: &crate::model_world::World| {
        let handoff = world.handoff();
        let bare = handoff.bare();
        let input = PackageModelInput::of_bounded(
            &bare,
            world.binding(&["c"]).packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package route reads the unit");
        let item = PackageDeadlockSubject::new(
            &input,
            &handoff.bytes,
            handoff.supply(),
            world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            derived.occurrence(),
            &form,
            &TestRoot::new().exec(),
        )
        .expect("the fixture subject fits")
        .model_item();
        derived_model_item(derived, &obligation, item).err()
    };
    assert_eq!(join(&when), None, "the written package joins");
    let when_keys = when.package.checked().terminal_keys();
    let refused = join(&none);
    let Some(DerivedItemMismatch::TerminalDeclaration { mismatch, .. }) = refused else {
        panic!("a run over the no-declaration package is refused: {refused:?}");
    };
    assert_eq!(mismatch.model, "test/counter");
    assert_eq!(mismatch.recompiled, None);
    assert_eq!(
        when_keys.mismatch(&none.package.checked().terminal_keys()),
        Some(mismatch),
        "the package route names what the source route names"
    );
}

/// FR-411, FR-940: the package route finds the `terminal when` declaration
/// whose predicate is at a locus, as the source route does: the locus of the
/// source predicate's body names the same model, by selection identity, on
/// both routes, and a locus of no terminal names none. This is the lookup the
/// state-graph replay of an undefined terminal predicate resolves its locus
/// through.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_route_finds_the_terminal_whose_predicate_is_at_a_locus() {
    let model = document(false);
    let body = format!("{CONTRACT}terminal Done using v on M when {{ self.value = 3 }};\n");
    let (package, _) = package_with_clauses(&model, &body, &[]);
    let documents = ModelDocuments::new(model);
    let handoff = handoff(&package, &documents);
    let bare = bare(&handoff);
    let input = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads the terminal");
    let terminals = fsl_package::resolve_terminals(&package).expect("the terminals resolve");
    let [terminal] = terminals.as_slice() else {
        panic!("one terminal: {terminals:?}");
    };
    let fsl_package::PackageTerminalDeclaration::When(predicate) = terminal.declaration else {
        panic!("a `when` declaration");
    };
    let locus = predicate.body().location().clone();
    let source = ModelCheckInput::source(&package);
    let over_bytes = input.input();
    let from_source = source.terminal_at(&locus).expect("resolves");
    let from_bytes = over_bytes.terminal_at(&locus).expect("resolves");
    assert_eq!(from_bytes, from_source);
    let found = from_bytes.expect("the locus names the terminal");
    assert_eq!(found.identity(), "test/counter");
    assert_eq!(
        found.label(),
        "test/counter",
        "the package route has no alias"
    );
    assert_eq!(source.terminal_at(&locus).unwrap().unwrap().label(), "M");
    let elsewhere = filament_semantic_value::location::ExpressionLocation::root(
        filament_semantic_value::location::ExpressionOwner::Expression,
    );
    assert_eq!(over_bytes.terminal_at(&elsewhere).expect("resolves"), None);
    assert_eq!(source.terminal_at(&elsewhere).expect("resolves"), None);
}

/// FR-124, FR-411, FR-940: on a model of several object types, `self` of a
/// `terminal when` ranges over the one canonical member type of the model's
/// populations, on the package route as on the source route. Here `Aaa`,
/// `Counter` and `Zeta` are object types and the one population holds
/// `Counter` and `Zeta`: its canonical member `Counter` (the least) is the
/// terminal object, not the least object type `Aaa`. A predicate that reads `self`
/// is refused at assembly unless the populations cover one object type, so
/// the predicate here reads nothing; the context type is still the one the
/// source lowering names.
#[trace("TC-2958", "FR-940-AC-6")]
#[test]
fn a_package_route_terminal_self_is_the_populations_canonical_member() {
    use fsl_eval::simulation::model::TerminalClass;
    use fsl_package::BareTerminalDeclaration;
    let mut model: serde_json::Value =
        serde_json::from_slice(&still_document()).expect("model JSON");
    let counter = model["types"]
        .as_array()
        .expect("types")
        .iter()
        .find(|node| node["identity"] == "ix://test/counter/Counter")
        .expect("Counter")
        .to_string();
    for name in ["Aaa", "Zeta"] {
        let node: serde_json::Value =
            serde_json::from_str(&counter.replace("Counter", name)).expect("the renamed type");
        model["types"].as_array_mut().expect("types").push(node);
    }
    model["populations"][0]["members"] =
        serde_json::json!(["ix://test/counter/Counter", "ix://test/counter/Zeta"]);
    let model = serde_json::to_vec(&model).expect("model bytes");

    let body = "terminal Done using v on M when { true };\n";
    let (package, _) = package_with_clauses(&model, body, &[]);
    let mut documents = ModelDocuments::new(model);
    let start = documents.start("start", &[("a", 3), ("b", 1)]);
    let source = subject(&package, &documents, vec![start], &["a", "b"]);
    let handoff = handoff(&package, &documents);
    let bare = bare(&handoff);

    let terminals = bare
        .terminal_declarations(TestRoot::new().bounds(), TestRoot::new().exec().builder())
        .expect("the terminal rows read");
    let [terminal] = terminals.as_slice() else {
        panic!("one terminal declaration");
    };
    let BareTerminalDeclaration::When(predicate) = &terminal.declaration else {
        panic!("a `when` declaration");
    };
    let context = format!("{:?}", predicate.context());
    assert!(context.contains("/Counter"), "{context}");

    let input = PackageModelInput::of_bounded(
        &bare,
        &documents.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package route reads the terminal");
    let mut request = source.simulation.clone();
    request.input = input.input();
    let over_bytes =
        ModelSystem::new(request, &mut TestRoot::new().exec()).expect("the package route admits");
    let over_source = ModelSystem::new(source.simulation, &mut TestRoot::new().exec())
        .expect("the source admits");
    let classes = |system: &ModelSystem<'_>| {
        terminal_classes(system)
            .into_iter()
            .map(|(_, class)| class)
            .collect::<Vec<_>>()
    };
    assert_eq!(classes(&over_bytes), classes(&over_source));
    assert!(classes(&over_source).contains(&TerminalClass::Intended));
}

/// Digital-clock replay refuses the two state-graph forms its integer-clock
/// graph does not preserve (FSL FR-243), whatever evidence it is given, and
/// still reads `possible`.
#[trace("TC-2412", "FR-243-AC-6")]
#[test]
fn digital_replay_refuses_always_possible_and_unique_path() {
    use fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS;
    use fsl_replay::ModelTraceRefusal;
    use fsl_replay::{
        GraphEvidence, ModelPath, NotDigitisable, NotDigitisableRule, ReplayRefusal, TrapClosure,
    };
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("send", &["phase"])]),
        "",
        &format!(
            "{DIRECT_DENSE}\
            pre Enabled using v on M::Call::send {{ self.phase = 0 }}\n\
            post SetPhase using v on M::Call::send {{ self.phase = 1 }}\n\
            possible Reach using v over (c: M::Call) {{ c.phase = 1 }}\n\
            always possible Back using v over (c: M::Call) {{ c.phase = 0 }}\n\
            unique path Only using v over (c: M::Call) from (c.phase = 0) to (c.phase = 1);\n"
        ),
    );
    let request = world.request();
    let instance = fsl_eval::model_subject::ModelInstance {
        population: request.universes[0].population.clone(),
        key: "c".to_owned(),
    };
    let replay = |name: &str| {
        let claim = world
            .package
            .checked()
            .state_graph_claims()
            .iter()
            .find(|claim| claim.name() == name)
            .expect("claim");
        let occurrence = claim.occurrence().expect("occurrence").clone();
        let obligation = fsl_package::ObligationIdentity::new(occurrence.node().clone(), None, 0);
        let fixture = FixtureContext::new();
        let envelope = fsl_replay::GraphEvidenceEnvelope::new(
            obligation.clone(),
            fsl_route::deadlock::ItemObligation {
                subject: fsl_replay::SubjectIdentity::of(
                    &fsl_eval::model_subject::ModelSubject {
                        simulation: request.clone(),
                        proof_bounds: Vec::new(),
                    },
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("the subject identity fits the fixture bounds"),
                kind: fsl_route::deadlock::ObligationKind::StateGraphAuthored(occurrence.clone()),
                reductions: Default::default(),
            },
            occurrence.clone(),
            occurrence.node().clone(),
            Vec::new(),
            scalar_limits(),
            Vec::new(),
            fsl_foundation::BackendId::new("en-1"),
            crate::fixture_ids::evidence_document(
                &world.package,
                request.clone(),
                claim,
                &GraphEvidence::Trap {
                    stem: ModelPath {
                        initial: 0,
                        steps: Vec::new(),
                    },
                    closure: TrapClosure::StateGraph,
                    over: vec![instance.clone()],
                },
            ),
        );
        let mut wire = crate::model_settle_support::model_graph_request(
            &world.package,
            &world.documents.document,
            world.documents.snapshots.iter(),
            &world.extra.unit,
        );
        wire.obligation_identity = obligation;
        wire.backend = "en-1".to_owned();
        wire.value_limits = scalar_limits();
        wire.source = std::sync::Arc::new(fsl_replay::ReplaySource::ModelGraph(Box::new(envelope)));
        let replayed = crate::model_intake_support::replay_model_graph(
            wire,
            &world.package,
            &fsl_replay::ModelTraceSubject {
                timed: Some(fsl_replay::TimedReplay {
                    model: "M".to_owned(),
                    exploration: Default::default(),
                    max_clocks: DEFAULT_MAX_CLOCKS,
                    digital: true,
                }),
                initial: request.initial.clone(),
                universes: request.universes.clone(),
                expansion: request.limits.expansion,
                stutter_closure: false,
            },
            fsl_replay::ReplayLimits::default(),
        );
        (
            crate::fixture_ids::state_graph_span(world.package.checker_record(), claim),
            replayed,
        )
    };
    for (name, rule) in [
        ("Back", NotDigitisableRule::AlwaysPossible),
        ("Only", NotDigitisableRule::UniquePath),
    ] {
        let (span, replayed) = replay(name);
        let expected = NotDigitisable { rule, span };
        assert!(
            matches!(
                &replayed,
                Err(ReplayRefusal::ModelTrace(refusal))
                    if matches!(**refusal, ModelTraceRefusal::NotDigitisable(declined)
                        if declined == expected)
            ),
            "{name}: {replayed:?}"
        );
    }
    let (_, replayed) = replay("Reach");
    assert!(
        !matches!(
            &replayed,
            Err(ReplayRefusal::ModelTrace(refusal))
                if matches!(**refusal, ModelTraceRefusal::NotDigitisable(_))
        ),
        "`possible` is read under digital timing: {replayed:?}"
    );
}
