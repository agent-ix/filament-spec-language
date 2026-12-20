// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-8 over the records `fr400_parity`'s row-empty fixtures leave
//! unwritten: refinement body rows, a protocol abstract subject with its
//! internal list, a dependency-owned class, memory classes, a dependency
//! reference leaf, operation frames, every clock configuration and every
//! execution point. Each fixture is checked to hold what it is here for, then
//! its package and omitted nodes, or its refusals, are recorded.
//!
//! A refinement row's own term is a literal or a local `reference`: an
//! imported call lowers to an application node, so its `dependency_reference`
//! leaf is written in that node's body, never as the row term.
//!
//! Set `FR400_PARITY_CAPTURE_PATH` to a directory to write the digest file and
//! the full text each digest covers.

use ix_trace_rs::trace;

use super::fr400_parity::Recording;
use super::*;

const EXPECTED: &str = include_str!("fr400_emission_parity.expected");

fn record_emission(recording: &mut Recording, name: &str, emission: &Emission) {
    let bytes = emission.package().bytes();
    recording.section(
        &format!("{name}|bytes={}", bytes.len()),
        &[String::from_utf8_lossy(bytes).into_owned()],
    );
    let omitted = emission
        .omitted()
        .iter()
        .map(|node| format!("{node:?}"))
        .collect::<Vec<_>>();
    recording.section(&format!("{name}|omitted"), &omitted);
}

/// The refinement node bodies of `emission`, by node order.
fn refinement_bodies(emission: &Emission) -> Vec<Value> {
    nodes(&wire(emission))
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "refinement")
        .map(|node| node["body"].clone())
        .collect()
}

fn length(value: &Value) -> usize {
    value.as_array().map_or(0, Vec::len)
}

/// [`rows_refinement`]'s two models, each with a second object type `Twin`
/// and its population, so population, object and history rows have an order.
fn twin_rows(rows: &str) -> (String, Vec<Vec<u8>>) {
    let (unit, documents) = rows_refinement_with(
        rows,
        &["attemptUpdate", "rollback"],
        RowsModel {
            flag: true,
            epoch: true,
        },
    );
    let twin = |value: &Value| -> Value {
        let text = value
            .to_string()
            .replace("ConfigVersion", "Twin")
            .replace("config_history", "twin_history");
        serde_json::from_str(&text).expect("the copy parses")
    };
    let documents = documents
        .iter()
        .map(|bytes| {
            let mut document: Value = serde_json::from_slice(bytes).expect("the model is JSON");
            for (list, name) in [
                ("types", "ConfigVersion"),
                ("populations", "config_history"),
            ] {
                let entries = document[list].as_array_mut().expect("a list");
                let copy = entries
                    .iter()
                    .find(|entry| {
                        entry["identity"]
                            .as_str()
                            .is_some_and(|identity| identity.ends_with(&format!("/{name}")))
                    })
                    .map(twin)
                    .unwrap_or_else(|| panic!("{name} in {list}"));
                entries.push(copy);
            }
            crate::emit::tests::wire_bytes(&document).expect("the model serializes")
        })
        .collect();
    (unit, documents)
}

/// Population, object, step and fairness rows of a proof-eligible owner, then
/// the same with history rows and an `any` step.
fn body_rows(recording: &mut Recording) {
    let maps = "population A::twin_history from C::twin_history;\n\
        population A::config_history from C::config_history;\n\
        object A::Twin from C::Twin { versionNumber = self.versionNumber; epoch = self.versionNumber; }\n\
        object A::ConfigVersion from C::ConfigVersion { versionNumber = self.versionNumber; \
        epoch = self.epoch; }";
    let fairness = "assume fair strong C::Twin::rollback;\n\
        assume fair weak each C::ConfigVersion::rollback;\n\
        assume fair strong each C::ConfigVersion::attemptUpdate;\n\
        assume fair weak C::ConfigVersion::attemptUpdate;\n\
        assume fair weak each C::ConfigVersion::attemptUpdate;\n\
        ensure fair weak each A::Twin::attemptUpdate;\n\
        ensure fair strong A::ConfigVersion::attemptUpdate;\n\
        ensure fair weak each A::ConfigVersion::attemptUpdate;";
    let steps = "step C::ConfigVersion::attemptUpdate -> \
        A::ConfigVersion::attemptUpdate(self, flag);\n\
        step C::ConfigVersion::rollback -> A::ConfigVersion::rollback(self, _);\n\
        step C::Twin::attemptUpdate -> A::Twin::attemptUpdate(self, true);\n\
        step C::Twin::rollback -> stutter;";
    let histories = "history C::Twin.last : Boolean = false \
        { on C::Twin::attemptUpdate : flag; }\n\
        history C::ConfigVersion.last : Int[0, 1] = 0 \
        { on C::ConfigVersion::rollback : 0; on C::ConfigVersion::attemptUpdate : self.last; }\n\
        history C::ConfigVersion.first : Option<Int[0, 1]> = 0 \
        { on C::ConfigVersion::attemptUpdate : none; }";
    let any = steps.replace(
        "step C::Twin::rollback -> stutter;",
        "step C::Twin::rollback -> any;",
    );
    for (name, rows) in [
        ("BodyRows", format!("{maps}\n{steps}\n{fairness}")),
        (
            "HistoryRows",
            format!("{maps}\n{any}\n{histories}\n{fairness}"),
        ),
    ] {
        let (unit, documents) = twin_rows(&rows);
        let package = modelled_with_documents(&unit, &documents, Vec::new());
        let emission = emit_checked(&package).expect("the rows emit");
        let [body] = &refinement_bodies(&emission)[..] else {
            panic!("one refinement");
        };
        assert_eq!(length(&body["populations"]), 2, "{body}");
        assert_eq!(length(&body["objects"]), 2, "{body}");
        assert_eq!(length(&body["steps"]), 4, "{body}");
        assert_eq!(length(&body["assume"]), 5, "{body}");
        assert_eq!(length(&body["ensure"]), 3, "{body}");
        let history_rows = if name == "HistoryRows" { 3 } else { 0 };
        assert_eq!(length(&body["histories"]), history_rows, "{body}");
        record_emission(recording, name, &emission);
    }
}

/// A protocol abstract subject with an internal list, and a concrete protocol
/// whose parallels give a drain class per memory model and a flush class.
fn protocol_and_memory(recording: &mut Recording) {
    let (unit, documents) = protocol_subject();
    let package = package_with_internals(
        &unit,
        &documents,
        Some(json!([{"refinement": "R", "internal": ["lose A::Local::ch", "A::Local::Done"]}])),
    );
    let emission = emit_checked(&package).expect("the protocol subject emits");
    let [body] = &refinement_bodies(&emission)[..] else {
        panic!("one refinement");
    };
    assert!(body.get("protocol").is_some(), "{body}");
    assert_eq!(length(&body["abstract_internal"]), 2, "{body}");
    record_emission(recording, "ProtocolInternal", &emission);

    let parallel = |name: &str, memory: &str| {
        format!(
            "parallel {name} memory {memory} {{ branch a sequence {name}A {{ }} \
             branch b sequence {name}B {{ }} }} join all [a, b];"
        )
    };
    let run = format!(
        "sequence Main {{ {} {} {} }}",
        parallel("Sc", "sc"),
        parallel("Tso", "tso"),
        parallel("Ra", "ra"),
    );
    let mut rows: Vec<String> = PROTOCOL_ROWS.iter().map(|row| (*row).to_owned()).collect();
    for name in ["Sc", "Tso", "Ra"] {
        rows.push(format!("step fork C::Impl::{name} -> stutter;"));
        rows.push(format!("step join C::Impl::{name} -> stutter;"));
    }
    rows.push("step memory drain -> stutter;".to_owned());
    rows.push("step memory flush -> stutter;".to_owned());
    let rows: Vec<&str> = rows.iter().map(String::as_str).collect();
    let emitted = memory_emission(&run, &rows);
    let [body] = &refinement_bodies(&emitted.emission)[..] else {
        panic!("one refinement");
    };
    let memory = body["class_catalog"]["concrete"]
        .as_array()
        .expect("a concrete catalog")
        .iter()
        .filter(|entry| entry.get("node").is_none())
        .count();
    assert_eq!(memory, 4, "{body}");
    record_emission(recording, "MemoryClasses", &emitted.emission);
}

/// `package`'s dependency linked under `unit`'s importer.
fn link_importer(dependency: ProtocolDependency, internals: Option<Value>) -> (Emission, Emission) {
    let ProtocolDependency {
        library,
        package,
        emission,
        mut importer,
        ..
    } = dependency;
    if let Some(value) = internals {
        importer = importer.with_refinement_internals(value);
    }
    let root = crate::link_with(
        importer
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("the importer checks: {refusals:?}")),
        vec![crate::checked::Import {
            identity: library,
            package,
        }],
        crate::EmitLimits::fixture(),
    )
    .expect("the dependency graph links");
    let root = emit_checked(&root).expect("the root emits");
    (emission, root)
}

/// A refinement of a protocol a dependency declares: its abstract root,
/// clause and classes are that package's.
fn dependency_classes(recording: &mut Recording) {
    let (local_unit, documents) = protocol_subject();
    let dependency_unit = local_unit
        .replace(
            "refinement R using inf abstract A::Local concrete C {}\n",
            "",
        )
        .replace("model C = \"example/refinement-concrete\";\n", "")
        .replace(
            "model A = \"example/refinement-abstract\";",
            "model Spec = \"example/refinement-abstract\";",
        )
        .replace("protocol Local", "protocol Twice")
        .replace("A::Widget", "Spec::Widget");
    let unit = format!(
        "{COMPLETE_V1_HEADER}profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         import \"test/protocol-dependency\" as lib;\n\
         model Spec = \"example/refinement-abstract\";\n\
         model C = \"example/refinement-concrete\";\n\
         refinement R using inf abstract Spec::Twice concrete C {{}}\n"
    );
    let (dependency, root) = link_importer(
        import_protocol_dependency(&dependency_unit, &documents[..1], &unit, &documents),
        Some(json!([{"refinement": "R", "internal": ["Spec::Twice::Done"]}])),
    );
    let [body] = &refinement_bodies(&root)[..] else {
        panic!("one refinement");
    };
    assert_eq!(
        body["class_catalog"]["abstract"][0]["node"]["package"], "test/protocol-dependency",
        "{body}"
    );
    assert_eq!(
        body["protocol"]["package"], "test/protocol-dependency",
        "{body}"
    );
    record_emission(recording, "DependencyClassesLibrary", &dependency);
    record_emission(recording, "DependencyClasses", &root);
}

/// An imported call, whose callee is a `dependency_reference` leaf, read by a
/// function of the importer.
fn dependency_reference(recording: &mut Recording) {
    let documents = [state_machine_document("example/refinement-abstract")];
    let dependency_unit =
        format!("{COMPLETE_V1_HEADER}function same using v(a: Boolean): Boolean pure {{ a }}\n");
    let unit = format!(
        "{COMPLETE_V1_HEADER}import \"test/protocol-dependency\" as lib;\n\
         function call using v(a: Boolean): Boolean pure {{ lib::same(a) }}\n"
    );
    let (dependency, root) = link_importer(
        import_protocol_dependency(&dependency_unit, &[], &unit, &documents[..0]),
        None,
    );
    assert!(
        String::from_utf8_lossy(root.package().bytes())
            .contains("\"term\":\"dependency_reference\""),
        "the call writes a dependency reference"
    );
    record_emission(recording, "DependencyReferenceLibrary", &dependency);
    record_emission(recording, "DependencyReference", &root);
}

/// Operation frames: receiver and every-object writes, a relationship write,
/// creates, deletes, and receiver and parameter deletions.
fn operation_frames(recording: &mut Recording) {
    use super::super::operation_effects::{document, OPERATIONS};
    use super::super::receiver_frames::fixture;

    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {package:?};\n\
         {clauses}",
        package = fixture::PACKAGE,
        clauses = fixture::posts(&OPERATIONS),
    );
    let bytes = crate::emit::tests::wire_bytes(&document(&OPERATIONS, false))
        .expect("the fixture serializes");
    let package = modelled_with_documents(&unit, &[bytes], Vec::new());
    let emission = emit_checked(&package).expect("the frames emit");
    let wire = wire(&emission);
    let rows = wire["operation_effects"]
        .as_array()
        .expect("the operation_effects member");
    assert_eq!(rows.len(), OPERATIONS.len());
    let text = wire["operation_effects"].to_string();
    for needle in ["receiver", "every-object", "relationship", "parameter"] {
        assert!(text.contains(needle), "{needle}: {text}");
    }
    for member in ["creates", "deletes"] {
        assert!(
            rows.iter().any(|row| length(&row["effect"][member]) > 0),
            "{member}: {text}"
        );
    }
    record_emission(recording, "OperationFrames", &emission);
}

/// Frames declared by an object type, a process and a state machine: the rows
/// order by the declaring node's structural id, whose path leads with the
/// form, not by the declaring declaration's name.
fn operation_frame_order(recording: &mut Recording) {
    use super::super::operation_effects::frame;
    use super::super::receiver_frames::fixture::base as k2;

    let mut document = k2::k2();
    frame(
        &mut document,
        "Order",
        "settle",
        json!({"modifies": [], "creates": [], "deletes": [],
               "modifies_receiver": [k2::id("Order/total")]}),
    );
    frame(
        &mut document,
        "Fulfilment",
        "run",
        json!({"modifies": [k2::id("Fulfilment/correlation_id")],
               "creates": [k2::id("Order")], "deletes": []}),
    );
    frame(
        &mut document,
        "OrderLifecycle",
        "place",
        json!({"modifies": [k2::id("OrderLifecycle/placed")], "creates": [], "deletes": []}),
    );
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model M = {:?};\n\
         post Settled using v on M::Order::settle {{ true }}\n\
         post Ran using v on M::Fulfilment::run {{ true }}\n\
         post Placed using v on M::OrderLifecycle::place {{ true }}\n\
         post Cancelled using v on M::OrderLifecycle::cancel {{ true }}\n",
        super::super::receiver_frames::fixture::PACKAGE,
    );
    let bytes = crate::emit::tests::wire_bytes(&document).expect("the fixture serializes");
    let package = modelled_with_documents(&unit, &[bytes], Vec::new());
    let emission = emit_checked(&package).expect("the frames emit");
    let wire = wire(&emission);
    let declared: Vec<&str> = wire["operation_effects"]
        .as_array()
        .expect("the operation_effects member")
        .iter()
        .map(|row| {
            row["provenance"]["member"]
                .as_str()
                .expect("a member identity")
        })
        .collect();
    let mut by_name = declared.clone();
    by_name.sort_unstable();
    assert_ne!(declared, by_name, "the two orders differ");
    record_emission(recording, "OperationFrameOrder", &emission);
}

/// A state clause under each of the four execution points a request selects.
fn execution_points(recording: &mut Recording) {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_contract_model::{AnchorName, ExecutionPoint, ExecutionPointName};

    let name = |text: &str| -> ExecutionPointName {
        AnchorName::new(text).expect("an anchor name").into()
    };
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = \"example/config-version\";\n\
         invariant I using v on Config::ConfigVersion at current { self.versionNumber >= 0 }\n\
         pre P using v on Config::ConfigVersion::attemptUpdate { self.versionNumber >= 0 }\n\
         post Q using v on Config::ConfigVersion::attemptUpdate { self.versionNumber >= 1 }\n";
    for (label, point) in [
        (
            "PointInitialization",
            ExecutionPoint::Initialization {
                name: name("start"),
            },
        ),
        (
            "PointHandler",
            ExecutionPoint::Handler {
                name: name("start"),
            },
        ),
    ] {
        let points = std::collections::BTreeMap::from([
            ("I".to_owned(), point),
            (
                "P".to_owned(),
                ExecutionPoint::Pre {
                    operation: name("attemptUpdate"),
                },
            ),
            (
                "Q".to_owned(),
                ExecutionPoint::Post {
                    operation: name("attemptUpdate"),
                },
            ),
        ]);
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("agent-ix", "test:execution-points"),
            "program.native",
            unit.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("the unit parses");
        let built = fsl_forms::build_unit(&parsed).expect("the unit form");
        let packages =
            crate::emit::tests::model_input([config_version_unit::DOMAIN_PACKAGE.as_bytes()])
                .expect("the model package");
        let models = fsl_semantics::model::intake::admit_unit(
            &built.selections().models,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            &bounds,
            &storage,
        )
        .expect("the model is admitted");
        let graph = PackageDeclarations::assemble_with_execution_points_and_cancel(
            parsed.source().reference().clone(),
            "pkg".to_owned(),
            built,
            models,
            Vec::new(),
            Default::default(),
            fsl_semantics::check::AssemblyRun {
                bounds: &crate::emit::tests::execution().0,
                storage: &crate::emit::tests::execution().1,
                execution_points: points
                    .into_iter()
                    .map(|(clause, point)| {
                        (clause, fsl_semantics::value::AcceptedPoint::new(point))
                    })
                    .collect(),
            },
        )
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("{label}: {refusals:?}"));
        let emission = emit_checked(&CheckedPackage::link(graph)).expect("the points emit");
        record_emission(recording, label, &emission);
    }
}

/// Every clock configuration: the three positional kinds selected at
/// emission, a timestamped clock the checker reads its unit from, a timed
/// role clock the checker binds, and the refusal naming each other kind
/// supplied to that role.
fn clock_configurations(recording: &mut Recording) {
    use super::super::temporal_clause::{compile, declared, emit_selected, unit, EVENT};
    use filament_contract_model::ClockConfiguration;

    for (label, profile) in [
        ("ClockEventPosition", EVENT),
        (
            "ClockFixedSample",
            "filament.temporal.fixed-sample.false-extension/v1",
        ),
        (
            "ClockTimestamped",
            "filament.temporal.timestamped-event.finite-window/v1",
        ),
    ] {
        let compiled = compile(&unit(
            profile,
            &declared("Due", "always[0,3] holds(c.versionNumber >= 1)"),
        ));
        record_emission(recording, label, &compiled.emission);
    }

    let window = super::super::temporal_aggregate::package_window(
        "",
        "past[0 Config::s, 300000 Config::ms]",
    );
    let wire = super::super::temporal_aggregate::emit_with_clock(
        &window,
        "ix://example/config-version/unit/ms",
    )
    .expect("the window checks")
    .expect("the window emits");
    recording.section("ClockTimestampedUnit|wire", &[wire.to_string()]);

    // A role clock binds over a record trace subject.
    let text = unit(
        "filament.temporal.timed/v1",
        "dimension Time;\nunit ms : Time = rational(1, 1);\nrecord Sample { v: Int[0, 9]; }\n\
         temporal Bound using t over (e: Sample) clock \"wall\" on origin \
         { always [0 ms, 5 ms] holds(e.v = 2) }",
    );
    let packages =
        crate::emit::tests::model_input([config_version_unit::DOMAIN_PACKAGE.as_bytes()]).unwrap();
    let declarations = |clock: &ClockConfiguration| {
        assemble_with_models(text.as_bytes(), &packages)
            .expect("the unit assembles")
            .with_clock_configurations(&std::collections::BTreeMap::from([(
                "wall".to_owned(),
                clock.clone(),
            )]))
    };
    let timed = ClockConfiguration::Timed { unit: "ms".into() };
    let mut owner =
        crate::UseEmissionBudget::new(EmitLimits::fixture(), &filament_exact::Cancel::new());
    let graph = owner
        .check_source(
            declarations(&timed),
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            false,
        )
        .unwrap_or_else(|refusal| panic!("the timed role clock checks: {refusal:?}"));
    let [temporal] = graph.checked().temporal_clauses() else {
        panic!("one clause");
    };
    let selections = [crate::emit::temporal_clock_selection(
        graph.source().clone(),
        crate::emit::tests::temporal_span(&graph, temporal),
        timed,
    )];
    let emission = emit_selected(
        &crate::link_prepared(graph, owner).expect("the source owner links"),
        &selections,
        crate::EmitLimits::fixture(),
    )
    .expect("the timed role clock emits");
    record_emission(recording, "ClockTimed", &emission);

    for (label, clock) in [
        (
            "TimedGivenEventPosition",
            super::super::temporal_clause::fixture_clock(
                filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension,
            ),
        ),
        (
            "TimedGivenFixedSample",
            super::super::temporal_clause::fixture_clock(
                filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension,
            ),
        ),
        (
            "TimedGivenTimestamped",
            super::super::temporal_clause::fixture_clock(
                filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow,
            ),
        ),
    ] {
        let refusals = declarations(&clock.expect("a configured profile"))
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .map(|_| ())
            .expect_err("another kind of clock refuses");
        recording.refusals(label, &refusals);
    }
}

/// FR-400-AC-8: the bytes of every record named above stay the same when the
/// code that builds them moves.
#[test]
#[trace("FR-400-AC-8")]
fn refinement_and_operation_records_publish_the_recorded_bytes() {
    let mut recording = Recording::default();
    body_rows(&mut recording);
    protocol_and_memory(&mut recording);
    dependency_classes(&mut recording);
    dependency_reference(&mut recording);
    operation_frames(&mut recording);
    operation_frame_order(&mut recording);
    execution_points(&mut recording);
    clock_configurations(&mut recording);
    recording.compare("fr400_emission_parity", EXPECTED);
}
