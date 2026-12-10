// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531 and FR-532 (TC-1331, TC-1332): the evaluation entry over a checked
//! package read from its bytes alone, `BarePackage` and
//! `EvidencePackage::from_package`, against the two routes that hold a source.

use filament_contract_model::CheckedPackageV2;
use fsl_eval::temporal::evidence::{ActivationState, EvidencePackage, Truth};
use fsl_package::{BarePackage, IdentityFileRefusal, IdentityMember, ReadIdentityRows};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::checked_handoff::{admitted, request, tree, KINDS};
use super::temporal_package_route::{
    clause_ids, event_clauses, event_clauses_over, recipe, recipe_naming,
    request as evidence_request, run,
};
use fsl_command::checked_handoff::{evidence, write, Corpus};

#[trace("TC-2624", "FR-944-AC-10")]
#[test]
fn bare_reader_route_keeps_the_exact_admitted_package_bytes() {
    let built = recipe("fixed_sample");
    let read = built.read(&built.emission);
    let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());

    assert_eq!(bare.package().name(), read.admitted().name());
    assert_eq!(
        bare.canonical_bytes(),
        Some(built.emission.package().bytes())
    );
    assert!(BarePackage::new(read.admitted())
        .canonical_bytes()
        .is_none());
}

use super::bare_equality::tc1070 as population_fixture;

/// The requests of the matrix: one per truth outcome, activation state and
/// `Incomplete` counter of FR-523, over `clause`.
fn matrix(
    package: &EvidencePackage<'_>,
    clause: &filament_contract_model::CheckedNodeId,
) -> Vec<(String, fsl_eval::temporal::evidence::EvidenceRequest)> {
    use fsl_eval::temporal::evidence::{EvidenceCounter, TemporalEvidenceLimits};
    use fsl_eval::temporal::Valuation;
    let base = evidence_request(package, clause, None, 3);
    let mut requests = vec![("true".to_owned(), base.clone())];
    let mut falsified = base.clone();
    for position in &mut falsified.positions {
        for valuation in position.valuations.values_mut() {
            *valuation = Valuation::False;
        }
    }
    requests.push(("false".to_owned(), falsified));
    let mut pending = base.clone();
    pending.decision_progress = Some(0);
    pending.decision_closure = Some(fsl_eval::temporal::ProgressClosure::Open);
    pending.surrounding_progress = Some(0);
    pending.surrounding_closure = Some(fsl_eval::temporal::ProgressClosure::Open);
    pending.positions.truncate(1);
    requests.push(("pending".to_owned(), pending));
    let mut inactive = base.clone();
    inactive.origins.clear();
    inactive.trigger = None;
    requests.push(("inactive".to_owned(), inactive));
    let mut unavailable = base.clone();
    unavailable.anchor = None;
    requests.push(("unavailable".to_owned(), unavailable));
    let usage = run(package, clause, &base)
        .0
        .expect("the base request evaluates")
        .result()
        .usage;
    for (counter, value) in usage.entries() {
        if value == 0 {
            continue;
        }
        let mut limited = base.clone();
        limited.limits =
            TemporalEvidenceLimits::default().with_ceiling(counter, value.saturating_sub(1));
        requests.push((format!("incomplete:{counter:?}"), limited));
    }
    let _ = EvidenceCounter::FormulaNodes;
    requests
}

/// FR-532-AC-1 (TC-1332): over each of R's four clocked clauses of its three
/// packages, the result of every request of the matrix (each truth outcome,
/// activation state and `Incomplete` counter) is equal over the three routes,
/// field by field, with the charge log and `result_identity`.
#[trace("FR-532-AC-1", "FR-516-AC-18", "TC-1332", "FR-944-AC-10")]
#[test]
fn the_bare_route_gives_the_results_and_charges_of_the_two_source_routes() {
    let mut clauses = std::collections::BTreeSet::new();
    let mut seen = std::collections::BTreeSet::new();
    for kind in KINDS {
        let built = recipe(kind);
        let read = built.read(&built.emission);
        let emitted = EvidencePackage::from_emission(
            &built.emission,
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("emission");
        let back = EvidencePackage::from_read(
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("read");
        let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
        let bytes = EvidencePackage::from_package(
            &bare,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("bare");
        assert_eq!(emitted.rows(), bytes.rows());
        for clause in clause_ids(&emitted) {
            let subject = emitted.subject(&clause, None).expect("reads");
            let name = subject.facts.name().to_owned();
            // FR-944-AC-10: the owner selects the package and its clock scale from
            // these members, so the bare route with its bytes selects what the
            // source route does.
            let bare_subject = bytes.subject(&clause, None).expect("bare reads");
            assert_eq!(subject.package_identity, bare_subject.package_identity);
            assert_eq!(
                subject.canonical_package_bytes,
                bare_subject.canonical_package_bytes
            );
            assert!(subject.canonical_package_bytes.is_some());
            assert_eq!(
                subject.time_unit_scale, bare_subject.time_unit_scale,
                "{kind}"
            );
            if !matches!(
                name.as_str(),
                "Due" | "DueLate" | "DueSample" | "DueTimestamp"
            ) {
                continue;
            }
            clauses.insert(name);
            for (what, asked) in matrix(&emitted, &clause) {
                let (left, left_charges) = run(&emitted, &clause, &asked);
                let (middle, middle_charges) = run(&back, &clause, &asked);
                let (right, right_charges) = run(&bytes, &clause, &asked);
                let (left, middle, right) = (
                    left.unwrap_or_else(|failure| panic!("{what}: {failure:?}")),
                    middle.unwrap_or_else(|failure| panic!("{what}: {failure:?}")),
                    right.unwrap_or_else(|failure| panic!("{what}: {failure:?}")),
                );
                for other in [&middle, &right] {
                    assert_eq!(
                        left.result().activation,
                        other.result().activation,
                        "{what}"
                    );
                    assert_eq!(left.result().truth, other.result().truth, "{what}");
                    assert_eq!(
                        left.result().settlement,
                        other.result().settlement,
                        "{what}"
                    );
                    assert_eq!(left.result().non_value, other.result().non_value, "{what}");
                    assert_eq!(
                        format!("{:?}", left.result().incomplete),
                        format!("{:?}", other.result().incomplete),
                        "{what}"
                    );
                    assert_eq!(left.result().support, other.result().support, "{what}");
                    assert_eq!(left.result().usage, other.result().usage, "{what}");
                    assert_eq!(
                        left.result().result_identity,
                        other.result().result_identity,
                        "{what}"
                    );
                    assert_eq!(format!("{left:?}"), format!("{other:?}"), "{what}");
                }
                assert_eq!(left_charges, middle_charges, "{what}");
                assert_eq!(left_charges, right_charges, "{what}");
                seen.insert(format!(
                    "{what:.10}/{:?}/{:?}",
                    right.result().activation,
                    right.result().truth
                ));
            }
            // The facts the evaluator reads are one value on every route.
            let one = emitted.subject(&clause, None).expect("reads");
            let two = back.subject(&clause, None).expect("reads");
            let three = bytes.subject(&clause, None).expect("reads");
            assert_eq!(one.facts, three.facts);
            assert_eq!(two.facts, three.facts);
            assert_eq!(one.instance_bound, three.instance_bound);
        }
    }
    assert_eq!(clauses.len(), 4, "{clauses:?}");
    for outcome in ["Some(True)", "Some(False)", "Some(Pending)"] {
        assert!(
            seen.iter().any(|row| row.ends_with(outcome)),
            "{outcome}: {seen:?}"
        );
    }
    for state in ["Active", "Inactive", "Unavailable"] {
        assert!(
            seen.iter().any(|row| row.contains(&format!("/{state}/"))),
            "{state}: {seen:?}"
        );
    }
    assert!(
        seen.iter().any(|row| row.starts_with("incomplete")),
        "{seen:?}"
    );
}

/// FR-532-AC-5: the package component of a progress binding is
/// `package.name()` on every route.
#[trace("FR-532-AC-5", "TC-1332")]
#[test]
fn the_progress_binding_names_the_package_and_no_source_label() {
    let built = recipe("event_position");
    let read = built.read(&built.emission);
    let emitted = EvidencePackage::from_emission(
        &built.emission,
        &read,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("emission");
    let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
    let bytes = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    for clause in clause_ids(&bytes) {
        let left = emitted.subject(&clause, None).expect("reads");
        let right = bytes.subject(&clause, None).expect("reads");
        assert_eq!(right.progress.package, read.admitted().name());
        assert_eq!(left.progress, right.progress);
        assert_eq!(right.progress.clock, right.facts.clock());
        assert!(!right.progress.clock.is_empty());
    }
}

/// FR-532-AC-10, FR-532-AC-4: one shared `holds` node used twice is one atom.
#[trace("FR-532-AC-10", "TC-1332")]
#[test]
fn a_shared_holds_node_is_one_atom_on_every_route() {
    let shared = event_clauses(
        "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
         always[0,3] (holds(c.versionNumber >= 1) and holds(c.versionNumber >= 1)) }",
        &[("Due", "authority")],
    );
    let single = event_clauses(
        "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
         always[0,3] holds(c.versionNumber >= 1) }",
        &[("Due", "authority")],
    );
    let usage = |built: &super::temporal_package_route::Built| {
        let read = built.read(&built.emission);
        let emitted = EvidencePackage::from_emission(
            &built.emission,
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("emission");
        let back = EvidencePackage::from_read(
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("read");
        let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
        let bytes = EvidencePackage::from_package(
            &bare,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("bare");
        let [clause] = clause_ids(&bytes).try_into().expect("one clause");
        let mut outcomes = Vec::new();
        for package in [&emitted, &back, &bytes] {
            let subject = package.subject(&clause, None).expect("reads");
            assert_eq!(subject.facts.formula().atom_count(), 1, "one atom");
            let asked = evidence_request(package, &clause, None, 4);
            let (result, charges) = run(package, &clause, &asked);
            let result = result.expect("a result, no missing valuation of atom 0");
            assert_eq!(result.result().truth, Some(Truth::True));
            assert!(result.result().non_value.is_none());
            outcomes.push((result.result().usage, charges));
        }
        assert_eq!(outcomes[0], outcomes[1]);
        assert_eq!(outcomes[0], outcomes[2]);
        outcomes.remove(0)
    };
    let (shared_usage, _) = usage(&shared);
    let (single_usage, _) = usage(&single);
    // The shared clause has one more node, its `and`, which is one visit and
    // one formula node; a repeated operand adds no lookup, no valuation and
    // no step.
    let counter = |usage: &fsl_eval::temporal::evidence::EvidenceUsage, name: &str| {
        usage
            .entries()
            .iter()
            .find(|(counter, _)| format!("{counter:?}").to_lowercase().replace('_', "") == name)
            .map(|(_, value)| *value)
            .expect("a counter")
    };
    assert_eq!(counter(&shared_usage, "formulanodes"), 3);
    assert_eq!(counter(&single_usage, "formulanodes"), 2);
    for name in ["valuations", "support", "evaluationsteps", "positions"] {
        assert_eq!(
            counter(&shared_usage, name),
            counter(&single_usage, name),
            "{name}"
        );
    }
    assert_eq!(
        counter(&shared_usage, "visited"),
        counter(&single_usage, "visited") + 1
    );
}

/// The package of `kind`'s handoff directory, read from its bytes alone, with
/// the directory's files.
fn directory(
    kind: &str,
) -> (
    tempfile::TempDir,
    std::collections::BTreeMap<String, Vec<u8>>,
    Box<CheckedPackageV2>,
) {
    let holder = tempfile::tempdir().expect("temporary directory");
    let out = holder.path().join("handoff");
    let asked = request(kind, Corpus::None);
    write(&asked, &out).expect("the handoff is written");
    let files = tree(&out);
    let package = admitted(
        &files["checked-package.json"],
        &evidence(&asked).expect("evidence"),
    );
    (holder, files, package)
}

/// FR-531-AC-1, FR-531-AC-3, FR-531-AC-8: the package read from the handoff
/// directory gives a `BarePackage` and a temporal call that returns a result;
/// `identities.json` is the format's file, written deterministically.
#[trace("FR-531-AC-8", "FR-517-AC-1", "TC-1331")]
#[test]
fn a_handoff_directory_gives_a_bare_package_and_an_identity_file() {
    let (_holder, files, package) = directory("event_position");
    let bare = BarePackage::new(&package).with_canonical_bytes(&files["checked-package.json"]);
    let evaluation = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    let due = clause_ids(&evaluation)
        .into_iter()
        .find(|clause| {
            evaluation
                .subject(clause, None)
                .is_ok_and(|subject| subject.facts.name() == "Due")
        })
        .expect("Due");
    let asked = evidence_request(&evaluation, &due, None, 3);
    let (result, charges) = run(&evaluation, &due, &asked);
    let result = result.expect("a result from the bytes alone");
    assert_eq!(result.result().activation, ActivationState::Active);
    assert_eq!(result.result().truth, Some(Truth::True));
    assert!(!charges.is_empty());

    let file: Value = serde_json::from_slice(&files["identities.json"]).expect("JSON");
    assert_eq!(file["format"], fsl_package::IDENTITIES_FORMAT);
    assert!(files["identities.json"].ends_with(b"}\n"));
    let rows = ReadIdentityRows::read(
        &files["identities.json"],
        &package,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("reads");
    assert_eq!(rows.package_name(), package.name());
    assert_eq!(
        file["declarations"].as_array().map(Vec::len),
        Some(rows.declarations().len())
    );
    assert_eq!(
        rows.to_bytes(&package).expect("encodes"),
        files["identities.json"],
        "the file is the encoding of the rows it holds"
    );
    let (_again, second, _) = directory("event_position");
    assert_eq!(files["identities.json"], second["identities.json"]);
}

#[trace("TC-1331", "FR-531-AC-19", "FR-517-AC-23")]
#[test]
fn a_public_record_projection_requires_its_original_carried_native_witness() {
    let holder = tempfile::tempdir().unwrap();
    let source = holder.path().join("unit.native");
    let model = holder.path().join("model.json");
    let text = population_fixture::SOURCE.replace(
        "model M = \"test/orders\";",
        "model M = \"test/orders\";\nrecord Pair { x: Integer; y: Integer; }",
    ).replace(
        "on each (opened: M::Tick) when (opened.ready) {",
        "on each (opened: M::Tick) when (opened.ready) {\n  capture kept: Pair = Pair{ x: 1, y: 2 };\n  capture fieldRead: Integer = kept.x;",
    );
    std::fs::write(&source, text).unwrap();
    std::fs::write(
        &model,
        serde_json::to_vec(&population_fixture::document()).unwrap(),
    )
    .unwrap();
    let asked = fsl_command::checked_handoff::CheckedHandoffRequest {
        emit: fsl_command::emit_checked_v2::Request {
            source,
            package_name: "record-handoff".into(),
            models: vec![model],
            libraries: Vec::new(),
            execution_points: None,
            temporal_selections: Vec::new(),
            out: None,
        },
        corpus: Corpus::None,
        native_join: fsl_package::V2ReadLimits::fixture().native_join_limits(),
    };
    let out = holder.path().join("handoff");
    write(&asked, &out).expect("the genuine source-record protocol handoff writes");
    let files = tree(&out);
    let package = admitted(&files["checked-package.json"], &evidence(&asked).unwrap());
    let rows = ReadIdentityRows::read(
        &files["identities.json"],
        &package,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .unwrap();
    let original = rows
        .source_records()
        .iter()
        .find(|row| {
            row.qualified_declaration
                .last()
                .is_some_and(|name| name.as_ref() == "Pair")
        })
        .expect("the original Pair row");
    // FR-531: a record member is exactly a data entry or exactly a clock
    // entry; `type_node` and `value_type` present or absent together.
    let good: Value = serde_json::from_slice(&files["identities.json"]).unwrap();
    let pair = good["source_records"]
        .as_array()
        .unwrap()
        .iter()
        .position(|row| {
            row["qualified_declaration"].as_array().unwrap().last() == Some(&json!("Pair"))
        })
        .expect("the Pair record row");
    for dropped in ["value_type", "type_node"] {
        let mut forged = good.clone();
        forged["source_records"][pair]["members"][0][dropped] = Value::Null;
        assert_eq!(
            ReadIdentityRows::read(
                &serde_json::to_vec(&forged).unwrap(),
                &package,
                &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
            ),
            Err(IdentityFileRefusal::Malformed {
                member: IdentityMember::SourceRecords
            }),
            "a record member without `{dropped}` and without a clock rendering is refused"
        );
    }
    let equality = fsl_package::ReadEqualityRows::read(&files["equality.json"], &package).unwrap();
    let graph = fsl_semantics::check::wire_id::WireGraph::new(
        package
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| &node.node_id),
    )
    .unwrap();
    let protocol = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            node.node_tag.as_ref() == "protocol"
                && node.declaration.as_ref().is_some_and(|declaration| {
                    declaration
                        .qualified_name
                        .last()
                        .is_some_and(|name| name.as_ref() == "Refunds")
                })
        })
        .unwrap();
    let descriptor = |index| {
        fsl_package::ProtocolSlotDescriptor::new(
            graph.key(&protocol.node_id).unwrap(),
            "captures",
            Some(index),
        )
    };
    let bare = BarePackage::new(&package)
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the fixture budget admits the supply");
    let kept = bare.select_protocol_slot(&descriptor(0)).unwrap();
    let projection = bare
        .project_protocol_slot(&kept)
        .expect("the native opaque record projects");
    assert_eq!(
        projection.value_type(projection.root()),
        Some(&filament_exact::ValueType::Composite(
            original.record_key.clone()
        ))
    );
    let field = bare.select_protocol_slot(&descriptor(1)).unwrap();
    let projected_field = bare
        .project_protocol_slot(&field)
        .expect("the observable source-record binder field projects");
    assert_eq!(
        projected_field.value_type(projected_field.root()),
        Some(&filament_exact::ValueType::Integer)
    );
    assert!(
        matches!(
            projected_field.kind(projected_field.root()),
            Some(filament_checked::node::NodeKind::Field {
                optional: false,
                ..
            })
        ),
        "the observable capture binder retains an actual field read"
    );
    let missing = ReadIdentityRows::of_rows(
        &package,
        rows.declarations().to_vec(),
        rows.fields().to_vec(),
        Vec::new(),
        rows.source_unions().to_vec(),
    );
    let bare = BarePackage::new(&package)
        .with_supply(
            fsl_package::BareSupply {
                identities: &missing,
                equality: Some(&equality),
            },
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the fixture budget admits the supply");
    let selected = bare.select_protocol_slot(&descriptor(0)).unwrap();
    let fsl_package::BareSelectionFailure::Unsupported(view) =
        (match bare.project_protocol_slot(&selected) {
            Err(error) => error,
            Ok(_) => panic!("a missing record witness must not become a structural-key success"),
        })
    else {
        panic!("the public refusal is typed unsupported");
    };
    assert_eq!(
        view.reason(),
        &fsl_package::UnsupportedReason::MissingTypeRepresentation
    );
    assert_eq!(view.locus().key(), Some(selected.root()));
}

/// FR-531-AC-12, FR-531-AC-13 (TC-1331): the identity file's refusals are
/// closed and name what they found; a forged row that passes the joins is
/// accepted.
#[trace("FR-531-AC-12", "FR-531-AC-13", "TC-1331")]
#[test]
fn the_identity_file_refuses_what_it_cannot_join() {
    let (_holder, files, package) = directory("event_position");
    let good: Value = serde_json::from_slice(&files["identities.json"]).expect("JSON");
    let read = |value: &Value| {
        ReadIdentityRows::read(
            &serde_json::to_vec(value).expect("bytes"),
            &package,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
    };
    let rows = read(&good).expect("the genuine file reads");

    let malformed = |member: IdentityMember| Err(IdentityFileRefusal::Malformed { member });
    assert_eq!(
        ReadIdentityRows::read(
            b"not json",
            &package,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget()
        ),
        malformed(IdentityMember::File)
    );
    let mut unknown = good.clone();
    unknown["extra"] = json!(1);
    assert_eq!(
        read(&unknown),
        malformed(IdentityMember::Unknown("extra".to_owned()))
    );
    let repeated = String::from_utf8(files["identities.json"].clone())
        .expect("UTF-8")
        .replacen("\"fields\"", "\"fields\": [], \"fields\"", 1);
    assert_eq!(
        ReadIdentityRows::read(
            repeated.as_bytes(),
            &package,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget()
        ),
        malformed(IdentityMember::Repeated("fields"))
    );
    let mut format = good.clone();
    format["format"] = json!("filament.checked-handoff.identities/1");
    assert_eq!(
        read(&format),
        Err(IdentityFileRefusal::Format(
            "filament.checked-handoff.identities/1".to_owned()
        ))
    );

    let declarations = good["declarations"].as_array().expect("rows");
    assert!(!declarations.is_empty(), "R selects declarations");
    let unjoined = |index: usize| {
        Err(IdentityFileRefusal::Unjoined {
            member: IdentityMember::Declarations,
            index,
        })
    };
    let mut absent = good.clone();
    absent["declarations"][0]["structural_node"]["package"] = json!("another-package");
    assert_eq!(read(&absent), unjoined(0));

    // A form that does not match its identity.
    let first = &declarations[0];
    let mut mismatched = good.clone();
    mismatched["declarations"][0]["form"] = json!(if first["form"] == "union" {
        "object_type"
    } else {
        "union"
    });
    assert_eq!(read(&mismatched), unjoined(0));

    // A declared unit: another `kind` is malformed, an absent node and a
    // mismatched identity kind are unjoined.
    let unit_row = |value: Value, kind: &str| {
        let mut row = first.clone();
        row["form"] = json!("declared_unit");
        row["exact_identity"] = json!({ "kind": kind, "value": value });
        let mut file = good.clone();
        file["declarations"] = json!([row]);
        file
    };
    let node = first["structural_node"].clone();
    let Err(IdentityFileRefusal::Native(refusal)) = read(&unit_row(
        json!({"kind": "declared", "node": node}),
        "declared_unit",
    )) else {
        panic!("a record cannot become a declared unit through its carrier tag");
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::ExactTypeProjectionErrorCode::MismatchedIdentityWitness
    );
    assert_eq!(
        read(&unit_row(
            json!({"kind": "compound", "node": node}),
            "declared_unit"
        )),
        malformed(IdentityMember::ExactIdentity)
    );
    let mut gone = node.clone();
    gone["package"] = json!("another-package");
    assert_eq!(
        read(&unit_row(
            json!({"kind": "declared", "node": gone}),
            "declared_unit"
        )),
        unjoined(0)
    );
    assert_eq!(read(&unit_row(node.clone(), "record")), unjoined(0));

    // A forged row that passes the joins is accepted: `read` makes no claim
    // of authority.
    let at = declarations
        .iter()
        .position(|row| {
            matches!(
                row["exact_identity"]["kind"].as_str(),
                Some("record" | "union")
            )
        })
        .expect("R selects a record or union declaration");
    let other = package
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| serde_json::to_value(&node.node_id).unwrap())
        .find(|node| {
            declarations
                .iter()
                .all(|row| row["structural_node"] != *node)
        })
        .expect("a node not already serving as another declaration's opaque handle");
    let mut forged = good.clone();
    forged["declarations"][at]["exact_identity"]["value"] = other.clone();
    for field in forged["fields"].as_array_mut().unwrap() {
        if field["record_node"] == declarations[at]["structural_node"] {
            field["member_id"]["owner"]["node"] = other.clone();
        }
    }
    let forged_rows = read(&forged).expect("a joining forgery is accepted");
    assert_ne!(forged_rows, rows);
}

/// IR-1325 AC3: the bytes-only dependency closure (the slot call that
/// consumes it is not delivered, so no FR-531/FR-533 criterion is claimed): the closure is built
/// from the direct dependencies the reader retained in the package.
#[trace("TC-1331")]
#[test]
fn the_dependency_closure_is_read_from_the_retained_direct_dependencies() {
    let (_holder, _files, package) = directory("event_position");
    let direct: Vec<&str> = package.direct_dependencies().map(|d| d.name()).collect();
    assert!(!direct.is_empty(), "R imports a library");
    let bare = BarePackage::new(&package);
    let closure: Vec<&str> = bare.dependencies().iter().map(|d| d.name()).collect();
    assert_eq!(closure[..direct.len()], direct[..]);
    let mut once = closure.clone();
    once.sort_unstable();
    once.dedup();
    assert_eq!(once.len(), closure.len(), "every dependency once");
}

fn read_source(relative: &str) -> String {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(relative);
    std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()))
}

/// The names of the public methods of the `impl` of `type_name` (or the
/// methods of the trait `type_name`) in the Rust source `text`, read with
/// `syn`.
fn method_names(text: &str, type_name: &str) -> Vec<String> {
    let file = syn::parse_file(text).expect("the source parses");
    let mut names = Vec::new();
    for item in &file.items {
        match item {
            syn::Item::Impl(item) if item.trait_.is_none() => {
                if let syn::Type::Path(path) = &*item.self_ty {
                    if path
                        .path
                        .segments
                        .last()
                        .is_some_and(|s| s.ident == type_name)
                    {
                        for member in &item.items {
                            if let syn::ImplItem::Fn(method) = member {
                                if matches!(method.vis, syn::Visibility::Public(_)) {
                                    names.push(method.sig.ident.to_string());
                                }
                            }
                        }
                    }
                }
            }
            syn::Item::Trait(item) if item.ident == type_name => {
                for member in &item.items {
                    if let syn::TraitItem::Fn(method) = member {
                        names.push(method.sig.ident.to_string());
                    }
                }
            }
            _ => {}
        }
    }
    names
}

/// FR-531-AC-9 (TC-1331): every public method of `EvidencePackage` and every
/// method of the `CheckedPackageEvaluation` trait, read from the crate source
/// with `syn`, has a row in the capability inventory; a method with no row
/// fails the test.
#[trace("FR-531-AC-9", "TC-1331")]
#[test]
fn every_evaluation_method_has_an_inventory_row() {
    let spec = read_source(
        "spec/functional/FR-531-evaluate-from-a-checked-package-read-from-its-bytes-alone.md",
    );
    let table = spec
        .split("### Capability inventory")
        .nth(1)
        .and_then(|rest| rest.split("### The identity file").next())
        .expect("the inventory");
    let firsts: Vec<&str> = table
        .lines()
        .filter(|line| line.starts_with("| `"))
        .filter_map(|line| line.split('|').nth(1))
        .collect();
    let mut methods = method_names(
        &read_source("fsl-eval/src/temporal/evidence/package.rs"),
        "EvidencePackage",
    );
    methods.extend(method_names(
        &read_source("fsl-eval/src/value/expression/mod.rs"),
        "CheckedPackageEvaluation",
    ));
    assert!(methods.len() >= 12, "{methods:?}");
    for name in &methods {
        assert!(
            firsts.iter().any(|row| row.contains(&format!("{name}`"))),
            "`{name}` has no row in the capability inventory"
        );
    }
    // The probe is real: a method the inventory lacks is found missing.
    assert!(!firsts.iter().any(|row| row.contains("`not_a_method`")));
    let fake = method_names(
        "impl EvidencePackage { pub fn not_a_method(&self) {} }",
        "EvidencePackage",
    );
    assert_eq!(fake, ["not_a_method"]);
}

/// FR-531-AC-2 (TC-1331): no public signature of the bare entry names the
/// source side.
#[trace("FR-531-AC-2", "TC-1331")]
#[test]
fn no_bare_signature_names_the_source_side() {
    let bare = read_source("fsl-package/src/bare.rs");
    let package = read_source("fsl-eval/src/temporal/evidence/package.rs");
    let signatures = bare
        .lines()
        .filter(|line| line.trim_start().starts_with("pub "))
        .map(str::to_owned)
        .chain(
            package
                .lines()
                .filter(|line| line.contains("from_package"))
                .map(str::to_owned),
        );
    for signature in signatures {
        for source in [
            "CheckedPackage ",
            "CheckedPackage,",
            "Emission",
            "AdmittedPackageRead",
        ] {
            assert!(!signature.contains(source), "{signature}");
        }
    }
    // `BarePackage` has the one constructor.
    let constructors = method_names(&bare, "BarePackage");
    assert_eq!(constructors.iter().filter(|name| *name == "new").count(), 1);
    assert!(!constructors.iter().any(|name| name.starts_with("from_")));
}

/// FR-532-AC-6 (TC-1332): `from_package` returns `AmbiguousName` and no other
/// variant.
#[trace("TC-1332")]
#[test]
fn from_package_returns_only_the_ambiguous_name_mismatch() {
    let package = read_source("fsl-eval/src/temporal/evidence/package.rs");
    let body = package
        .split("pub fn from_package")
        .nth(1)
        .and_then(|rest| rest.split("fn with_rows").next())
        .expect("from_package");
    for variant in ["ClauseRow", "ProfileSelections", "Bindings"] {
        assert!(!body.contains(variant), "{variant}");
    }
    let rows = package
        .split("fn of_admitted")
        .nth(1)
        .and_then(|rest| rest.split("pub fn names").next())
        .expect("of_admitted");
    assert!(rows.contains("PackageMismatch::AmbiguousName"));
    for variant in ["ClauseRow", "ProfileSelections", "Bindings"] {
        assert!(
            !rows.contains(&format!("PackageMismatch::{variant}")),
            "{variant}"
        );
    }
}

/// FR-532-AC-9 (TC-1332): the evaluator reads the activation, profile and
/// clock only through `ClauseFacts`, and a source identity is no member of a
/// ledger binding.
#[trace("FR-532-AC-9", "TC-1332")]
#[test]
fn the_evaluator_reads_the_clause_only_through_the_facts() {
    fn violations(directory: &std::path::Path) -> Vec<(std::path::PathBuf, &'static str)> {
        let mut pending = vec![directory.to_owned()];
        let mut sources = Vec::new();
        while let Some(directory) = pending.pop() {
            let mut entries: Vec<_> = std::fs::read_dir(&directory)
                .unwrap_or_else(|error| panic!("{}: {error}", directory.display()))
                .map(|entry| {
                    entry.unwrap_or_else(|error| panic!("{}: {error}", directory.display()))
                })
                .collect();
            entries.sort_by_key(std::fs::DirEntry::file_name);
            for entry in entries {
                let path = entry.path();
                let kind = entry
                    .file_type()
                    .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
                if kind.is_dir() {
                    pending.push(path);
                } else if kind.is_file() {
                    sources.push(path);
                } else {
                    panic!("unexpected source entry kind: {}", path.display());
                }
            }
        }
        sources.sort();
        assert!(!sources.is_empty(), "{}: no sources", directory.display());
        let mut found = Vec::new();
        for path in sources {
            let text = std::fs::read_to_string(&path)
                .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
            let code = text
                .lines()
                .filter(|line| !line.trim_start().starts_with("//"))
                .collect::<Vec<_>>()
                .join("\n");
            for forbidden in ["SourceIdentity", "CheckedTemporalClause"] {
                if code.contains(forbidden) {
                    found.push((path.clone(), forbidden));
                }
            }
        }
        found
    }

    // Module subdirectories and every regular file retain the same forbidden
    // type checks; neither directory nor extension filtering may hide a read.
    let fixture = tempfile::tempdir().expect("source-layout fixture");
    let nested = fixture.path().join("nested");
    std::fs::create_dir(&nested).expect("nested module directory");
    let nested_source = nested.join("mod.rs");
    std::fs::write(
        &nested_source,
        "pub struct SourceIdentity;\npub struct CheckedTemporalClause;\n",
    )
    .expect("nested forbidden-type source");
    std::fs::write(fixture.path().join("mod.rs"), "mod nested;\n").expect("root source");
    let other_source = fixture.path().join("other.inc");
    std::fs::write(&other_source, "pub struct SourceIdentity;\n")
        .expect("a source without an rs extension");
    assert_eq!(
        violations(fixture.path()),
        vec![
            (nested_source.clone(), "SourceIdentity"),
            (nested_source, "CheckedTemporalClause"),
            (other_source, "SourceIdentity"),
        ]
    );

    let directory =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fsl-eval/src/temporal/evidence");
    let forbidden = violations(&directory);
    assert!(forbidden.is_empty(), "{forbidden:?}");
    let ledger = read_source("fsl-eval/src/temporal/ledger.rs");
    let binding = ledger
        .split("pub struct LedgerBinding")
        .nth(1)
        .and_then(|rest| rest.split('}').next())
        .expect("LedgerBinding");
    assert!(!binding.contains("SourceIdentity"));
}

/// FR-531-AC-11 (TC-1331): FR-515 no longer calls the bytes-only evaluator
/// out of scope, and FR-515, FR-516 and FR-520 each carry a "Consumer entry"
/// section naming FR-531.
#[trace("FR-531-AC-11", "TC-1331")]
#[test]
fn the_consumer_entry_sections_name_the_bare_entry() {
    for (prefix, name) in [("FR-515", "515"), ("FR-516", "516"), ("FR-520", "520")] {
        let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("spec/functional");
        let path = std::fs::read_dir(&directory)
            .expect("spec")
            .filter_map(Result::ok)
            .map(|entry| entry.path())
            .find(|path| {
                path.file_name()
                    .and_then(|name| name.to_str())
                    .is_some_and(|file| file.starts_with(&format!("{prefix}-")))
            })
            .unwrap_or_else(|| panic!("FR-{name}"));
        let text = std::fs::read_to_string(&path).expect("requirement");
        let section = text
            .split("Consumer entry")
            .nth(1)
            .unwrap_or_else(|| panic!("{prefix} has a Consumer entry section"));
        assert!(section.contains("FR-531"), "{prefix}");
        if prefix == "FR-515" {
            assert!(!text.contains("separate future capability"));
        }
    }
}

/// FR-531-AC-4 (temporal half): a node that is not a temporal clause, and a node the package does not
/// hold, refuse `clause-root-unresolved` over the bare package with an empty
/// charge log, and the same call over a clause evaluates.
#[trace("FR-531-AC-4", "TC-1331")]
#[test]
fn a_node_that_is_no_temporal_clause_is_unresolved_over_the_bare_package() {
    let (_holder, files, package) = directory("event_position");
    let bare = BarePackage::new(&package).with_canonical_bytes(&files["checked-package.json"]);
    let evaluation = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    let due = clause_ids(&evaluation)
        .into_iter()
        .next()
        .expect("a clause");
    let asked = evidence_request(&evaluation, &due, None, 3);
    let other = package
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| node.node_id.clone())
        .find(|id| !clause_ids(&evaluation).contains(id))
        .expect("a node that is no clause");
    let mut absent = due.clone();
    absent.ordinal += 1_000;
    for id in [other, absent] {
        let mut meter = super::temporal_package_route::unlimited();
        let refused = evaluation.evaluate_temporal_evidence(
            &crate::support::observation_producer(),
            &id,
            &asked,
            &mut meter,
        );
        assert_eq!(
            super::temporal_package_route::cause(&refused.expect_err("refused")),
            "clause-root-unresolved"
        );
        assert!(meter.admitted_charges().is_empty());
    }
    assert!(run(&evaluation, &due, &asked).0.is_ok());
}

/// The `reason` a `clause-unreadable` refusal names.
fn reason(failure: &filament_eval::CallFailure) -> String {
    match failure {
        filament_eval::CallFailure::Admission(failure) => match &**failure {
            filament_eval::CallAdmissionFailure::Refused(record) => record
                .record
                .fields
                .get("reason")
                .cloned()
                .expect("a reason"),
            other => panic!("a refusal, not {other:?}"),
        },
        other => panic!("an admission refusal, not {other:?}"),
    }
}

/// A unit whose one clause captures a record (`c` itself).
fn record_capture() -> super::temporal_package_route::Built {
    event_clauses(
        "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
         capture r: Config::ConfigVersion = c; always[0,2] holds(c.versionNumber >= 1) }",
        &[("Due", "authority")],
    )
}

/// FR-532-AC-12 (capture half, TC-1332): a record-typed capture is projected
/// with the source unit's selected identity rows on the two source routes,
/// and its type equals the in-process clause's; the bare route holds no
/// identity rows and refuses `clause-unreadable` with reason `capture-type`.
#[test]
fn a_record_typed_capture_projects_with_the_source_identities() {
    let built = record_capture();
    let read = built.read(&built.emission);
    let emitted = EvidencePackage::from_emission(
        &built.emission,
        &read,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("emission");
    let back = EvidencePackage::from_read(
        &read,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("read");
    let [clause] = clause_ids(&emitted).try_into().expect("one clause");
    let source = read
        .source()
        .graph()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "Due")
        .expect("Due");
    let declared: Vec<_> = source
        .clause()
        .captures()
        .iter()
        .map(|(name, ty)| (name.to_owned(), ty.clone()))
        .collect();
    assert_eq!(declared.len(), 1);
    for package in [&emitted, &back] {
        let subject = package
            .subject(&clause, None)
            .expect("the capture projects");
        let held: Vec<_> = subject
            .facts
            .captures()
            .map(|(name, ty)| (name.to_owned(), ty.clone()))
            .collect();
        assert_eq!(held, declared);
    }
    let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
    let bytes = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    let refused = bytes
        .subject(&clause, None)
        .err()
        .expect("no identity rows");
    assert_eq!(
        super::temporal_package_route::cause(&refused),
        "clause-unreadable"
    );
    assert_eq!(reason(&refused), "capture-type");
}

/// Rewrite the emitted bytes of `built` with `edit` and read them back.
fn forged(
    built: &super::temporal_package_route::Built,
    edit: impl Fn(&mut serde_json::Value),
) -> fsl_package::Emission {
    let mut wire: serde_json::Value =
        serde_json::from_slice(built.emission.package().bytes()).expect("JSON");
    edit(&mut wire);
    built
        .emission
        .clone()
        .with_package_bytes(serde_json::to_vec(&wire).expect("encodes"))
}

/// FR-532-AC-12 (name half) and FR-531-AC-6 (profile half): the reasons
/// `clause-name` and the bare `not-finite-window-profile` need a package the
/// reader admits with no `temporal_clause_names` row, or with an
/// infinite-trace profile row. Contract IR refuses both, so the refusals are
/// defensive and cannot be met by an admitted package: the reader's refusal
/// is the observable behavior.
#[test]
fn the_reader_refuses_the_packages_that_would_meet_the_defensive_reasons() {
    let built = event_clauses(
        "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
         always[0,2] holds(c.versionNumber >= 1) }",
        &[("Due", "authority")],
    );
    let nameless = forged(&built, |wire| {
        wire["temporal_clause_names"] = json!([]);
    });
    let refused = built.try_read(&nameless).err().expect("refused");
    assert!(format!("{refused:?}").contains("/temporal_clause_names"));
    let infinite = forged(&built, |wire| {
        let text = wire.to_string().replace(
            "filament.temporal.event-position.false-extension/v1",
            "filament.temporal.infinite-trace/v1",
        );
        *wire = serde_json::from_str(&text).expect("JSON");
    });
    let refused = built.try_read(&infinite).err().expect("refused");
    assert!(format!("{refused:?}").contains("TimedNodeReference"));
}

/// FR-532-AC-12 (capture half): with the identity rows of the unit in the
/// supply, the bare route projects a record-typed capture to the type the
/// in-process clause declares.
#[test]
fn the_supplied_identity_rows_project_a_record_typed_capture_on_the_bare_route() {
    let built = record_capture();
    let read = built.read(&built.emission);
    let rows = built
        .emission
        .identity_rows(
            read.admitted(),
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("final identity rows");
    let mut budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let bare = BarePackage::new(read.admitted())
        .with_canonical_bytes(read.canonical_bytes())
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: None,
            },
            &mut budget,
        )
        .expect("the fixture budget admits the supply");
    let package = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    let [clause] = clause_ids(&package).try_into().expect("one clause");
    let subject = package
        .subject(&clause, None)
        .expect("the capture projects");
    let held: Vec<_> = subject
        .facts
        .captures()
        .map(|(name, ty)| (name.to_owned(), ty.clone()))
        .collect();
    let graph = read.source().graph();
    let source = graph
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "Due")
        .expect("Due");
    let declared: Vec<_> = source
        .clause()
        .captures()
        .iter()
        .map(|(name, ty)| (name.to_owned(), ty.clone()))
        .collect();
    assert_eq!(held, declared);
}

const LEAF: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.model.complete/v1\";\n\
    model Config = \"example/config-version\";\n\
    predicate Leaf using v (x: Boolean): Boolean { x }";

fn through(import: &str, name: &str, callee: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {import}\nmodel Config = \"example/config-version\";\n\
         predicate {name} using v (x: Boolean): Boolean {{ {callee}(x) }}"
    )
}

const CLAUSE: &str =
    "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
     always[0,2] holds(%CALL%(c.versionNumber >= 1)) }";

/// IR-1325 AC3: the closure over a chain (root, mid, leaf) and a diamond
/// (root, left and right, one shared leaf) is read from the retained direct
/// dependencies, nearest first, each retained package once.
#[test]
fn the_dependency_closure_follows_a_chain_and_lists_a_diamond_once() {
    let names = |built: &super::temporal_package_route::Built| {
        let read = built.read(&built.emission);
        let direct: Vec<String> = read
            .admitted()
            .direct_dependencies()
            .map(|package| package.name().to_owned())
            .collect();
        let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
        let closure: Vec<String> = bare
            .dependencies()
            .iter()
            .map(|package| package.name().to_owned())
            .collect();
        (direct, closure)
    };
    let mid = through("import \"t/leaf\" as K;", "Mid", "K::Leaf");
    let chain = event_clauses_over(
        "import \"t/mid\" as M;\n",
        &[("t/leaf", LEAF), ("t/mid", mid.as_str())],
        &CLAUSE.replace("%CALL%", "M::Mid"),
        &[("Due", "authority")],
    );
    let (direct, closure) = names(&chain);
    assert_eq!(direct, ["t/mid"]);
    assert_eq!(
        closure,
        ["t/mid", "t/leaf"],
        "the chain's second hop is read"
    );

    let left = through("import \"t/leaf\" as K;", "Left", "K::Leaf");
    let right = through("import \"t/leaf\" as K;", "Right", "K::Leaf");
    let diamond = event_clauses_over(
        "import \"t/left\" as A;\nimport \"t/right\" as B;\n",
        &[
            ("t/leaf", LEAF),
            ("t/left", left.as_str()),
            ("t/right", right.as_str()),
        ],
        "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
         always[0,2] holds(A::Left(c.versionNumber >= 1) and B::Right(c.versionNumber >= 1)) }",
        &[("Due", "authority")],
    );
    let (direct, closure) = names(&diamond);
    assert_eq!(direct, ["t/left", "t/right"]);
    assert_eq!(
        closure,
        ["t/left", "t/right", "t/leaf"],
        "the shared leaf is listed once"
    );
}

const ONE_CLAUSE: &str =
    "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
     always[0,3] holds(c.versionNumber >= 1) }";

/// Rewrite the interval of the `always` node of `built`'s package.
fn with_interval(
    built: &super::temporal_package_route::Built,
    interval: serde_json::Value,
) -> fsl_package::Emission {
    forged(built, |wire| {
        for node in wire["semantic_graph"]["nodes"]
            .as_array_mut()
            .expect("nodes")
        {
            if node["body"]["operation"]["identity"] == "filament.op.temporal.always" {
                node["body"]["operation"]["member"]["interval"] = interval.clone();
            }
        }
    })
}

/// FR-532-AC-2 (clock row), FR-532-AC-7 (TC-1332): a package the reader
/// admits with one clock row replaced gives `from_package` the result of the
/// replaced row (a request that asserts the genuine row is refused
/// `binding-mismatch`), while `from_emission` refuses the construction with
/// `PackageMismatch::Bindings`. An interval replaced in a formula node is
/// refused by the reader (`OperationMemberMismatch`: the node's operation
/// member is part of its identity), so the unbounded-operator reason of
/// `clause-unreadable` cannot be met by an admitted package; its
/// `ClauseFormula` is unit-tested in `temporal_causes`.
#[trace("FR-532-AC-2", "TC-1332")]
#[test]
fn bytes_that_differ_from_the_source_drive_the_bare_result() {
    let built = event_clauses(ONE_CLAUSE, &[("Due", "authority")]);
    let genuine_read = built.read(&built.emission);
    let genuine_bare = BarePackage::new(genuine_read.admitted())
        .with_canonical_bytes(genuine_read.canonical_bytes());
    let genuine = EvidencePackage::from_package(
        &genuine_bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    let [clause] = clause_ids(&genuine).try_into().expect("one clause");
    let asked = evidence_request(&genuine, &clause, None, 5);
    assert!(run(&genuine, &clause, &asked).0.is_ok());

    let renamed = forged(&built, |wire| {
        wire["temporal_bindings"][0]["clock"]["sequence_authority"] = json!("another-authority");
    });
    let read = built.read(&renamed);
    let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
    let package = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    let (refused, charges) = run(&package, &clause, &asked);
    assert_eq!(
        super::temporal_package_route::cause(&refused.expect_err("another clock row")),
        "binding-mismatch"
    );
    assert!(charges.is_empty());
    // A request that asserts the replaced row evaluates.
    let own = evidence_request(&package, &clause, None, 5);
    assert!(run(&package, &clause, &own).0.is_ok());
    // The route that holds the genuine emission refuses the construction.
    assert!(matches!(
        EvidencePackage::from_emission(
            &built.emission,
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget()
        ),
        Err(fsl_eval::temporal::evidence::PackageMismatch::Bindings)
    ));

    // One finite interval replaced by another: the bytes drive the result,
    // and the routes that hold the genuine source refuse the difference.
    let longer = with_interval(&built, json!({"lower": "0", "upper": "4"}));
    let read = built.read(&longer);
    let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
    let package = EvidencePackage::from_package(
        &bare,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("bare");
    let (baseline, _) = run(&genuine, &clause, &asked);
    let baseline = baseline.expect("the genuine package evaluates");
    let (replaced, _) = run(&package, &clause, &asked);
    let replaced = replaced.expect("the replaced interval evaluates");
    assert_ne!(
        format!("{:?}", replaced.result().usage),
        format!("{:?}", baseline.result().usage),
        "the replaced interval changes the work the call charges"
    );
    for source_route in [
        EvidencePackage::from_read(
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("read"),
        EvidencePackage::from_emission(
            &longer,
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("emission"),
    ] {
        let mut meter = super::temporal_package_route::unlimited();
        let refused = source_route.evaluate_temporal_evidence(
            &crate::support::observation_producer(),
            &clause,
            &asked,
            &mut meter,
        );
        let refused = refused.expect_err("the source differs from the bytes");
        assert_eq!(
            super::temporal_package_route::cause(&refused),
            "clause-unreadable"
        );
        assert_eq!(reason(&refused), "formula-differs");
        assert!(meter.admitted_charges().is_empty());
    }
    // An operator without a finite upper bound is a reader refusal.
    let unbounded = with_interval(&built, json!({"lower": "0", "upper": null}));
    assert!(built.try_read(&unbounded).is_err());
}

/// FR-531-AC-6 (TC-1331): Contract IR refuses a package whose clause has no
/// `temporal_bindings` row (`TimedNodeReference`) and a lock with no
/// `profile_selections` row, before any evaluation, so neither the absent
/// clock row's `Unavailable` result nor the `profile-selection` reason can be
/// met by an admitted package; the reader's refusals are the behavior.
#[trace("TC-1331")]
#[test]
fn the_reader_refuses_absent_clock_rows_and_a_missing_profile_row() {
    let built = event_clauses(ONE_CLAUSE, &[("Due", "authority")]);
    let no_clock = forged(&built, |wire| {
        wire.as_object_mut()
            .expect("object")
            .remove("temporal_bindings");
    });
    let refused = built.try_read(&no_clock).err().expect("the reader refuses");
    assert!(format!("{refused:?}").contains("TimedNodeReference"));

    let no_profile = forged(&built, |wire| {
        wire["lock"]["profile_selections"] = json!([]);
    });
    let refused = built
        .try_read(&no_profile)
        .err()
        .expect("the reader refuses");
    // The refusal names the lock or the nodes that select the removed row.
    assert!(!format!("{refused:?}").is_empty());
}

/// FR-532-AC-3 (TC-1332): one clause per operator of FR-337's temporal list
/// gives, over the three routes, the same result and charges for each of a
/// set of traces that distinguish the operator.
#[trace("FR-532-AC-3", "TC-1332")]
#[test]
fn every_temporal_operator_gives_the_same_result_over_the_three_routes() {
    use fsl_eval::temporal::evidence::EvidencePosition;
    use fsl_eval::temporal::Valuation;
    let p = "holds(c.versionNumber >= 1)";
    let q = "holds(c.versionNumber >= 2)";
    let bodies = [
        format!("eventually[0,2] {p}"),
        format!("always[0,2] {p}"),
        format!("once[0,2] {p}"),
        format!("historically[0,2] {p}"),
        format!("{p} until[0,2] {q}"),
        format!("{p} release[0,2] {q}"),
        format!("{p} since[0,2] {q}"),
        format!("{p} triggered[0,2] {q}"),
        format!("not {p}"),
        format!("{p} and {q}"),
        format!("{p} or {q}"),
        format!("{p} implies {q}"),
    ];
    use Valuation::{False as F, True as T};
    let traces: [[(Valuation, Valuation); 3]; 4] = [
        [(T, T), (T, T), (T, T)],
        [(F, F), (F, F), (F, F)],
        [(T, F), (F, T), (T, F)],
        [(F, T), (T, T), (F, F)],
    ];
    let mut outcomes = std::collections::BTreeSet::new();
    for body in &bodies {
        let built = event_clauses(
            &format!(
                "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin {{ {body} }}"
            ),
            &[("Due", "authority")],
        );
        let read = built.read(&built.emission);
        let emitted = EvidencePackage::from_emission(
            &built.emission,
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("emission");
        let back = EvidencePackage::from_read(
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("read");
        let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
        let bytes = EvidencePackage::from_package(
            &bare,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("bare");
        let [clause] = clause_ids(&bytes).try_into().expect("one clause");
        for trace in &traces {
            let mut asked = evidence_request(&emitted, &clause, None, 3);
            asked.positions = trace
                .iter()
                .enumerate()
                .map(|(index, (first, second))| EvidencePosition {
                    observation: fsl_eval::temporal::evidence::EvidenceRef::named(format!(
                        "obs{index}"
                    )),
                    position: index as u64,
                    valuations: [(0, first.clone()), (1, second.clone())]
                        .into_iter()
                        .filter(|(atom, _)| {
                            *atom
                                < emitted
                                    .subject(&clause, None)
                                    .expect("reads")
                                    .facts
                                    .formula()
                                    .atom_count() as u64
                        })
                        .collect(),
                    ..EvidencePosition::default()
                })
                .collect();
            let (left, left_charges) = run(&emitted, &clause, &asked);
            let (middle, middle_charges) = run(&back, &clause, &asked);
            let (right, right_charges) = run(&bytes, &clause, &asked);
            let (left, middle, right) = (
                left.unwrap_or_else(|failure| panic!("{body}: {failure:?}")),
                middle.unwrap_or_else(|failure| panic!("{body}: {failure:?}")),
                right.unwrap_or_else(|failure| panic!("{body}: {failure:?}")),
            );
            assert_eq!(format!("{left:?}"), format!("{right:?}"), "{body}");
            assert_eq!(format!("{middle:?}"), format!("{right:?}"), "{body}");
            assert_eq!(left_charges, right_charges, "{body}");
            assert_eq!(middle_charges, right_charges, "{body}");
            outcomes.insert((
                body.clone(),
                format!("{:?}/{:?}", right.result().truth, right.result().settlement),
            ));
        }
    }
    let distinct: std::collections::BTreeSet<_> = outcomes
        .iter()
        .map(|(_, outcome)| outcome.clone())
        .collect();
    assert!(
        distinct
            .iter()
            .any(|outcome| outcome.starts_with("Some(True)"))
            && distinct
                .iter()
                .any(|outcome| outcome.starts_with("Some(False)")),
        "the traces distinguish the operators: {distinct:?}"
    );
}

/// FR-532-AC-5 (replay route): the replay route has no emitted package, and
/// binds progress under the identity string of the unit's source. Where an
/// emitted package for the same source exists, that string is its
/// `package.name()`, on all three routes.
#[trace("FR-532-AC-5", "TC-1332")]
#[test]
fn the_replay_binding_names_the_package_the_source_emits() {
    for kind in KINDS {
        let built = recipe(kind);
        let read = built.read(&built.emission);
        let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
        let package = EvidencePackage::from_package(
            &bare,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("bare");
        for clause in clause_ids(&package) {
            let subject = package.subject(&clause, None).expect("reads");
            assert_eq!(
                subject.progress.package,
                built.replay_package_identity(),
                "{kind}"
            );
        }
        assert_eq!(read.admitted().name(), built.replay_package_identity());
    }
}

/// The unit rows of `record_capture` bound to its admitted package, and the
/// native work and storage one join of them takes (FR-358): the measured
/// requirement the exhaustion tests stand on.
fn record_rows(
    read: &fsl_package::AdmittedPackageRead<'_>,
) -> (ReadIdentityRows, filament_contract_model::NativeJoinCharge) {
    let graph = read.source().graph();
    let rows = ReadIdentityRows::of_rows(
        read.admitted(),
        graph.selected_exact_declaration_rows().to_vec(),
        graph.selected_exact_field_rows().to_vec(),
        Vec::new(),
        Vec::new(),
    );
    let mut measure = filament_contract_model::NativeJoinBudget::new(1 << 30, 1 << 30);
    BarePackage::new(read.admitted())
        .with_canonical_bytes(read.canonical_bytes())
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: None,
            },
            &mut measure,
        )
        .expect("an ample budget admits the supply");
    let measured = measure.consumed();
    assert!(
        measured.work > 0 && measured.storage > 0,
        "the fixture joins at least one row: {measured:?}"
    );
    (rows, measured)
}

/// What `with_supply` leaves unconsumed for the population catalog (FR-533
/// "Observation admission"): the catalog's own work and entries, which are not
/// added to the budget afterwards.
pub(crate) fn catalog_room(
    package: &filament_contract_model::CheckedPackageV2,
) -> filament_contract_model::NativeJoinCharge {
    let catalog = package
        .selected_model_population_catalog(
            filament_contract_model::CheckedModelPopulationCatalogLimits {
                work: u64::MAX / 2,
                entries: u64::MAX / 2,
            },
        )
        .expect("an ample allowance reads the catalog");
    filament_contract_model::NativeJoinCharge {
        work: catalog.work(),
        storage: catalog.entries(),
    }
}

fn supply_on<'p>(
    read: &'p fsl_package::AdmittedPackageRead<'_>,
    rows: &'p ReadIdentityRows,
    budget: &mut filament_contract_model::NativeJoinBudget,
) -> Result<BarePackage<'p>, filament_contract_model::ExactTypeProjectionError> {
    BarePackage::new(read.admitted())
        .with_canonical_bytes(read.canonical_bytes())
        .with_supply(
            fsl_package::BareSupply {
                identities: rows,
                equality: None,
            },
            budget,
        )
        .map_err(|failure| match failure.native() {
            fsl_package::NativeJoinFailure::Projection(error) => (**error).clone(),
            fsl_package::NativeJoinFailure::Equality(error) => {
                panic!("identity-only fixture has no equality read: {error:?}")
            }
            fsl_package::NativeJoinFailure::Rows(error) => {
                panic!("retained identity-only supply performs no producer row copy: {error:?}")
            }
            fsl_package::NativeJoinFailure::SourceEnum(error) => {
                panic!("identity-only fixture has no enum catalog defect: {error:?}")
            }
            fsl_package::NativeJoinFailure::UnitDefinitions { .. } => {
                panic!("identity-only fixture has no unit rows")
            }
            fsl_package::NativeJoinFailure::PopulationCatalog { .. } => {
                panic!("identity-only fixture selects no model population")
            }
            fsl_package::NativeJoinFailure::Limit(_) => unreachable!("native unwraps the envelope"),
        })
}

/// FR-531-AC-21 (TC-1331): `with_supply` succeeds on a budget of exactly the
/// measured work and storage, and refuses one unit short of either with
/// IR's typed exhaustion and no package, never as an unknown witness.
#[trace("TC-1331", "FR-531-AC-21")]
#[test]
fn with_supply_is_admitted_at_the_measured_budget_and_refused_one_short() {
    use filament_contract_model::{ExactTypeProjectionErrorCode as Code, NativeJoinBudget};
    let built = record_capture();
    let read = built.read(&built.emission);
    let (rows, need) = record_rows(&read);

    let room = catalog_room(read.admitted());
    let mut exact = NativeJoinBudget::new(need.work + room.work, need.storage + room.storage);
    let admitted = supply_on(&read, &rows, &mut exact).expect("the exact budget admits");
    assert_eq!(exact.consumed(), need);
    assert!(admitted.identities().is_some());
    let mut join_only = NativeJoinBudget::new(1 << 30, 1 << 30);
    rows.selected(read.admitted(), &mut join_only)
        .expect("the same original identity rows join");
    assert!(
        need.work > join_only.consumed().work,
        "the caller pays for Exact projection after the identity join"
    );
    admitted
        .world()
        .expect("retained record projections build the world");
    admitted.world().expect("retained projections are reusable");
    assert_eq!(
        exact.consumed(),
        need,
        "world reads do not reset or recharge the ledger"
    );

    let mut short_work = NativeJoinBudget::new(need.work - 1, need.storage);
    let denied = supply_on(&read, &rows, &mut short_work).expect_err("denied");
    assert_eq!(denied.code, Code::ExhaustedWork);
    assert_eq!(
        fsl_semantics::model::intake::native_budget_setting(&denied).map(|setting| setting.name()),
        Some("i2.work_units")
    );
    assert_eq!(
        short_work.first_unpaid().map(|unpaid| unpaid.kind),
        Some(filament_contract_model::NativeJoinChargeKind::Work)
    );
    assert!(short_work.consumed().work < need.work);

    let mut short_storage = NativeJoinBudget::new(need.work, need.storage - 1);
    let denied = supply_on(&read, &rows, &mut short_storage).expect_err("denied");
    assert_eq!(denied.code, Code::ExhaustedStorage);
    assert_eq!(
        fsl_semantics::model::intake::native_budget_setting(&denied).map(|setting| setting.name()),
        Some("i2.native_join_storage")
    );
    assert_eq!(
        short_storage.first_unpaid().map(|unpaid| unpaid.kind),
        Some(filament_contract_model::NativeJoinChargeKind::Storage)
    );
}

/// FR-531-AC-22 (TC-1331): an unknown or missing witness is held and refused
/// by the call that reads it, in FR-531-AC-5's terms (the foreign case is
/// FR-531-AC-5's own protocol-slot test), while a budget
/// that runs out during the unknown rows' join is the budget's denial and
/// not `UnknownIdentityWitness`.
#[trace("FR-531-AC-22", "TC-1331")]
#[test]
fn witness_defects_stay_deferred_and_a_denial_is_not_an_unknown_witness() {
    use filament_contract_model::{ExactTypeProjectionErrorCode as Code, NativeJoinBudget};
    use fsl_package::{BareSelectionFailure, IdentityWitnessRefusal};
    let built = record_capture();
    let read = built.read(&built.emission);
    let graph = read.source().graph();

    // Unknown: the declaration rows written twice, which IR refuses as
    // competing claims on one declaration.
    let doubled: Vec<_> = graph
        .selected_exact_declaration_rows()
        .iter()
        .chain(graph.selected_exact_declaration_rows())
        .cloned()
        .collect();
    let unknown = ReadIdentityRows::of_rows(
        read.admitted(),
        doubled,
        graph.selected_exact_field_rows().to_vec(),
        Vec::new(),
        Vec::new(),
    );
    let mut ample = NativeJoinBudget::new(1 << 30, 1 << 30);
    let held =
        supply_on(&read, &unknown, &mut ample).expect("a witness defect is not refused here");
    assert!(held.identities().is_none());
    assert!(matches!(
        held.world().err(),
        Some(BareSelectionFailure::Identity(
            IdentityWitnessRefusal::Unknown
        ))
    ));

    // The same rows through a budget that cannot pay for the join: the denial.
    let spent = ample.consumed();
    assert!(spent.work > 0);
    let mut starved = NativeJoinBudget::new(spent.work - 1, spent.storage);
    let denied = supply_on(&read, &unknown, &mut starved).expect_err("denied");
    assert!(matches!(
        denied.code,
        Code::ExhaustedWork | Code::ExhaustedStorage
    ));

    // Missing: no supply at all.
    let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
    assert!(matches!(
        bare.world().err(),
        Some(BareSelectionFailure::Identity(
            IdentityWitnessRefusal::Missing
        ))
    ));
}

/// FR-531-AC-23 (TC-1331): joins on one budget are cumulative; the second
/// refuses at the first charge past what the first left, and the package the
/// first returned keeps serving calls that join nothing.
#[trace("FR-531-AC-23", "TC-1331")]
#[test]
fn two_joins_on_one_budget_are_charged_cumulatively() {
    use filament_contract_model::NativeJoinBudget;
    let built = record_capture();
    let read = built.read(&built.emission);
    let (rows, need) = record_rows(&read);

    let room = catalog_room(read.admitted());
    let mut budget = NativeJoinBudget::new(need.work + room.work, need.storage + room.storage);
    let first = supply_on(&read, &rows, &mut budget).expect("the first join is paid for");
    assert_eq!(budget.consumed(), need);
    let second = supply_on(&read, &rows, &mut budget).expect_err("denied");
    assert!(matches!(
        second.code,
        filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedWork
            | filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedStorage
    ));
    assert!(budget.first_unpaid().is_some());
    assert!(budget.consumed().work <= need.work + room.work);
    assert!(budget.consumed().storage <= need.storage + room.storage);
    first
        .world()
        .expect("the first package borrows its identities");

    // With room for exactly two joins the second is admitted.
    let mut twice =
        NativeJoinBudget::new(need.work * 2 + room.work, need.storage * 2 + room.storage);
    supply_on(&read, &rows, &mut twice).expect("first");
    supply_on(&read, &rows, &mut twice).expect("second");
    assert_eq!(twice.consumed().work, need.work * 2);
}

/// FR-531-AC-24 (TC-1331): the view, the evidence constructors and the handoff
/// writer refuse a native budget one short with their own typed denial.
/// FR-255-AC-17/18/19 (TC-721): I2's native identity join accepts both bounds
/// at their maximum, refuses zero storage at its first positive storage
/// charge, and reports exact work/storage boundaries as typed limit evidence.
#[trace("TC-721", "FR-255-AC-17", "FR-255-AC-18", "FR-255-AC-19")]
#[trace("TC-1331", "FR-531-AC-24")]
#[test]
fn the_view_the_constructors_and_the_writer_refuse_a_budget_one_short() {
    use filament_contract_model::{ExactTypeProjectionErrorCode as Code, NativeJoinBudget};
    use fsl_eval::temporal::evidence::PackageMismatch;
    let built = record_capture();
    let ample = built.read(&built.emission);
    // View creation runs one native pass: the source supplier's identities
    // (the emission's row production and joins), the reader's validation of
    // them, then the retained Exact projection of every node. Measure those
    // steps on one ledger.
    use fsl_package::EvaluationWitnessSupplier;
    let project_view = |budget: &mut NativeJoinBudget| {
        let Ok(supplied) = fsl_package::SourceWitnessSupplier::new(&built.emission)
            .supply(ample.admitted(), budget)
        else {
            return false;
        };
        let Some(identities) = supplied.identities else {
            return false;
        };
        let Ok(rebound) = identities.validate_and_rebind(ample.admitted(), budget) else {
            return false;
        };
        for node in &ample.admitted().resolved_graph().nodes {
            let _ = ample
                .admitted()
                .project_exact_type(&node.node_id, &rebound, budget);
            if budget.first_unpaid().is_some() {
                return false;
            }
        }
        true
    };
    let mut view_measure = NativeJoinBudget::new(1 << 30, 1 << 30);
    assert!(project_view(&mut view_measure));
    let view_need = view_measure.consumed();
    assert!(view_need.storage > 1);
    let mut exact_view = NativeJoinBudget::new(view_need.work, view_need.storage);
    assert!(
        project_view(&mut exact_view),
        "the measured view budget admits"
    );
    assert_eq!(exact_view.consumed(), view_need);
    let mut one_short_work = NativeJoinBudget::new(view_need.work - 1, view_need.storage);
    assert!(!project_view(&mut one_short_work));
    assert_eq!(
        one_short_work
            .first_unpaid()
            .expect("one short denies a native work charge")
            .kind,
        filament_contract_model::NativeJoinChargeKind::Work
    );
    let limits = |work: u64, storage: u64| {
        fsl_package::V2ReadLimits::fixture()
            .with_work(work)
            .with_storage(storage)
    };
    let maximum = built
        .try_read_under(&built.emission, limits(u64::MAX, u64::MAX))
        .expect("u64::MAX native-join bounds admit the I2 read");
    maximum
        .evaluation_view()
        .expect("u64::MAX native-join bounds admit the evaluation view");
    // Reader work and native-join work share V2ReadLimits::work. Give the
    // read ample work so this boundary isolates the view's measured native
    // storage pass; the work boundary above exercises that pass directly.
    let exact = built
        .try_read_under(&built.emission, limits(u64::MAX, view_need.storage))
        .expect("the reader admits before the view uses its exact storage bound");
    assert!(exact.evaluation_view().is_ok());
    let zero_storage = built
        .try_read_under(&built.emission, limits(u64::MAX, 0))
        .expect("zero native-join storage does not block the I2 byte read");
    match zero_storage.evaluation_view() {
        Err(fsl_package::ViewFailure::Exhausted(denial)) => {
            use filament_semantic_value::catalog::CatalogCoded;
            let fsl_package::NativeJoinFailure::Rows(native) = &denial.native else {
                panic!(
                    "zero storage refuses during the identity row join: {:?}",
                    denial.native
                );
            };
            assert_eq!(native.code(), fsl_package::NativeRowErrorCode::StorageLimit);
            let denied = native
                .denied()
                .expect("NativeRowError exposes its typed denied charge");
            assert_eq!(
                denied.kind,
                filament_contract_model::NativeJoinChargeKind::Storage
            );
            assert!(denied.amount > 0, "the first storage charge is positive");
            assert_eq!(denial.limit.setting().name(), "i2.native_join_storage");
            assert_eq!(denial.limit.configured_bound(), 0);
            assert_eq!(denial.limit.actual(), denied.amount);
            assert_eq!(denial.limit.catalog_code().code(), "stage_limit_exceeded");
        }
        Err(other) => panic!("zero storage returned the wrong refusal: {other:?}"),
        Ok(_) => panic!("zero storage admitted the first positive join charge"),
    }
    for (work, storage, code) in [(u64::MAX, view_need.storage - 1, Code::ExhaustedStorage)] {
        let short = built
            .try_read_under(&built.emission, limits(work, storage))
            .expect("the reader admits before native view admission");
        match short.evaluation_view() {
            Err(fsl_package::ViewFailure::Exhausted(denial)) => {
                use filament_semantic_value::catalog::CatalogCoded;
                let fsl_package::NativeJoinFailure::Projection(native) = &denial.native else {
                    panic!("{code:?} exposes the typed ExactTypeProjectionError");
                };
                assert_eq!(native.code, code);
                assert!(
                    !format!("{native:?}").contains("cause"),
                    "ExactTypeProjectionError has no separate public cause field"
                );
                let (bound, setting) = if code == Code::ExhaustedWork {
                    (work, "i2.work_units")
                } else {
                    (storage, "i2.native_join_storage")
                };
                let denied = native
                    .denied
                    .expect("ExactTypeProjectionError has a typed denied charge");
                let expected_kind = if code == Code::ExhaustedWork {
                    filament_contract_model::NativeJoinChargeKind::Work
                } else {
                    filament_contract_model::NativeJoinChargeKind::Storage
                };
                assert_eq!(denied.kind, expected_kind);
                assert!(denied.amount > 0);
                assert_eq!(denial.limit.setting().name(), setting);
                assert_eq!(denial.limit.configured_bound(), bound);
                assert!(denial.limit.actual() > u128::from(bound));
                assert_eq!(denial.limit.catalog_code().code(), "stage_limit_exceeded");
                assert!(denial.to_string().contains(setting));
            }
            other => panic!("expected the {code:?} denial, got {:?}", other.err()),
        }
    }

    // The evidence constructors that hold a source.
    for from_emission in [false, true] {
        let construct = |budget: &mut NativeJoinBudget| {
            if from_emission {
                EvidencePackage::from_emission(&built.emission, &ample, budget)
            } else {
                EvidencePackage::from_read(&ample, budget)
            }
        };
        let mut measure = NativeJoinBudget::new(1 << 30, 1 << 30);
        construct(&mut measure).expect("the complete constructor admits with ample limits");
        let need = measure.consumed();
        assert!(need.storage > 0 && need.work > 0);
        let mut enough = NativeJoinBudget::new(need.work, need.storage);
        construct(&mut enough).expect("exact work and storage admit");
        assert_eq!(enough.consumed(), need);
        for (work, storage, code) in [
            (need.work - 1, need.storage, Code::ExhaustedWork),
            (need.work, need.storage - 1, Code::ExhaustedStorage),
        ] {
            let mut one_short = NativeJoinBudget::new(work, storage);
            match construct(&mut one_short) {
                Err(PackageMismatch::Exhausted(denial)) => {
                    assert!(
                        matches!(denial.native(), fsl_package::NativeJoinFailure::Projection(native) if native.code == code)
                    );
                    assert!(denial.limit().is_some());
                }
                other => panic!("expected the {code:?} denial, got {:?}", other.err()),
            }
            assert!(one_short.first_unpaid().is_some());
        }
    }
}

/// FR-531-AC-24 (writer half, TC-1331): a handoff request whose native join
/// limits cannot pay for the complete identity materialization pass is refused
/// with the typed denial and writes no directory; exact limits write it.
#[trace("TC-1331", "FR-531-AC-24")]
#[test]
fn the_writer_refuses_native_join_limits_that_cannot_pay_for_the_identity_join() {
    use filament_contract_model::ExactTypeProjectionErrorCode as Code;
    use fsl_command::checked_handoff::{Error, ErrorCode};
    let scratch = tempfile::tempdir().expect("tempdir");
    let built = recipe("event_position");
    let read = built.read(&built.emission);
    // Copied package names are part of the real allowance. Calibrate the
    // producer and public writer over the same complete named emission.
    let package_name = built.emission.package().name().to_owned();
    let mut same_request = request("event_position", Corpus::None);
    same_request.emit.package_name = package_name.clone();
    assert_eq!(
        fsl_command::emit_checked_v2::emit(&same_request.emit)
            .expect("actual public writer emission"),
        built.emission.package().bytes(),
        "the budget oracle and writer must use exactly the same producer package",
    );
    let dependencies = built.dependency_artifacts();
    assert!(!dependencies.is_empty(), "the recipe imports a library");
    // The closed dependency artifacts precede the root on the writer's one
    // native-join ledger, in selected-identity order.
    let materialize_dependencies = |budget: &mut filament_contract_model::NativeJoinBudget| {
        let mut files = Vec::new();
        for (index, (_, emission, package)) in dependencies.iter().enumerate() {
            let identities = emission
                .identity_rows(package, budget)
                .expect("the allowance pays for dependency identities");
            files.push((
                format!("dependencies/{index}/identities.json"),
                identities.to_bytes(package).expect("dependency identities"),
            ));
            let equality = emission
                .equality_witness(package, budget)
                .expect("the allowance pays for dependency equality");
            files.push((
                format!("dependencies/{index}/equality.json"),
                equality.to_bytes(package).expect("dependency equality"),
            ));
        }
        files
    };
    let mut measure = filament_contract_model::NativeJoinBudget::new(1 << 30, 1 << 30);
    let dependency_files = materialize_dependencies(&mut measure);
    let dependency_need = measure.consumed();
    let identities = built
        .emission
        .identity_rows(read.admitted(), &mut measure)
        .expect("measure the same final emission join the writer performs");
    let need = measure.consumed();
    assert!(need.work > dependency_need.work && need.storage > dependency_need.storage);
    for (limits, code) in [
        (
            fsl_package::NativeJoinLimits::new(need.work - 1, need.storage),
            Code::ExhaustedWork,
        ),
        (
            fsl_package::NativeJoinLimits::new(need.work, need.storage - 1),
            Code::ExhaustedStorage,
        ),
    ] {
        let mut oracle = limits.budget();
        let _ = materialize_dependencies(&mut oracle);
        let IdentityFileRefusal::Rows(expected) = built
            .emission
            .identity_rows(read.admitted(), &mut oracle)
            .expect_err("one-short root-identity allowance refuses its final copy")
        else {
            panic!("the root-identity denial retains its compact row cause");
        };
        assert_eq!(expected.denied(), oracle.first_unpaid());
        assert_eq!(expected.locus(), oracle.first_unpaid_locus());
        let mut asked = request("event_position", Corpus::None);
        asked.emit.package_name = package_name.clone();
        asked.native_join = limits;
        let target = scratch.path().join(format!("{code:?}"));
        match write(&asked, &target) {
            Err(error @ Error::NativeJoinExhausted(_)) => {
                assert_eq!(error.code(), ErrorCode::NativeJoinExhausted);
                let Error::NativeJoinExhausted(denial) = error else {
                    unreachable!()
                };
                let fsl_package::NativeJoinFailure::Rows(native) = &denial.native else {
                    panic!(
                        "the final producer copy retains its compact cause: {:?}",
                        denial.native
                    )
                };
                assert_eq!(*native, expected, "resource, amount, locus and full bound");
                assert_eq!(
                    native.code(),
                    if code == Code::ExhaustedWork {
                        fsl_package::NativeRowErrorCode::WorkLimit
                    } else {
                        fsl_package::NativeRowErrorCode::StorageLimit
                    }
                );
                assert_eq!(
                    native.locus(),
                    Some(filament_contract_model::NativeJoinLocus {
                        source: filament_contract_model::NativeJoinLocusSource::Package,
                        form: "identity_package_output",
                    })
                );
                assert_eq!(
                    denial.limit.setting().name(),
                    if code == Code::ExhaustedWork {
                        "i2.work_units"
                    } else {
                        "i2.native_join_storage"
                    }
                );
                let bound = if code == Code::ExhaustedWork {
                    limits.work
                } else {
                    limits.storage
                };
                assert_eq!(denial.limit.configured_bound(), bound);
                assert_eq!(native.configured_bound(), Some(bound));
                assert!(denial.limit.actual() > u128::from(bound));
                assert!(denial.to_string().contains(denial.limit.setting().name()));
            }
            other => panic!("expected the native denial, got {other:?}"),
        }
        assert!(!target.exists(), "a refused write leaves no directory");
    }
    // The complete writer continues from identities into equality on this
    // same ledger, including when no equality applications were emitted.
    let equality = built
        .emission
        .equality_witness(read.admitted(), &mut measure)
        .expect("measure the writer's equality materialization after identities");
    let complete_need = measure.consumed();
    assert!(complete_need.work > need.work);
    assert!(complete_need.storage > need.storage);
    for (work, storage, code, setting) in [
        (
            complete_need.work - 1,
            complete_need.storage,
            fsl_package::NativeRowErrorCode::WorkLimit,
            "i2.work_units",
        ),
        (
            complete_need.work,
            complete_need.storage - 1,
            fsl_package::NativeRowErrorCode::StorageLimit,
            "i2.native_join_storage",
        ),
    ] {
        let mut oracle = filament_contract_model::NativeJoinBudget::new(work, storage);
        let _ = materialize_dependencies(&mut oracle);
        built
            .emission
            .identity_rows(read.admitted(), &mut oracle)
            .expect("the complete-writer boundary still pays for identities");
        let expected = built
            .emission
            .equality_witness(read.admitted(), &mut oracle)
            .expect_err("one-short complete allowance refuses during equality");
        assert_eq!(expected.code(), code);
        assert_eq!(expected.denied(), oracle.first_unpaid());
        assert_eq!(expected.locus(), oracle.first_unpaid_locus());
        let mut asked = request("event_position", Corpus::None);
        asked.emit.package_name = package_name.clone();
        asked.native_join = fsl_package::NativeJoinLimits::new(work, storage);
        let target = scratch.path().join(format!("complete-{work}-{storage}"));
        match write(&asked, &target) {
            Err(Error::NativeJoinExhausted(denial)) => {
                let fsl_package::NativeJoinFailure::Rows(actual) = &denial.native else {
                    panic!("the public writer retains the measured equality denial");
                };
                assert_eq!(*actual, expected, "resource, amount, locus and full bound");
                assert_eq!(denial.limit.setting().name(), setting);
                let bound = expected.configured_bound().expect("a budget bound");
                assert_eq!(denial.limit.configured_bound(), bound);
                assert!(denial.limit.actual() > u128::from(bound));
            }
            other => panic!("expected the measured equality denial, got {other:?}"),
        }
        assert!(
            !target.exists(),
            "a refused complete write leaves no directory"
        );
    }
    let target = scratch.path().join("written");
    let mut exact = request("event_position", Corpus::None);
    exact.emit.package_name = package_name;
    exact.native_join =
        fsl_package::NativeJoinLimits::new(complete_need.work, complete_need.storage);
    write(&exact, &target).expect("exact complete work and storage write the directory");
    assert_eq!(
        std::fs::read(target.join("identities.json")).expect("written identity file"),
        identities
            .to_bytes(read.admitted())
            .expect("measured identity file")
    );
    assert_eq!(
        std::fs::read(target.join("equality.json")).expect("written equality file"),
        equality
            .to_bytes(read.admitted())
            .expect("measured equality file")
    );
    for (path, bytes) in dependency_files {
        assert_eq!(
            std::fs::read(target.join(&path)).expect("written dependency sidecar"),
            bytes,
            "{path}"
        );
    }
}

/// Original opaque ceilings and cumulative attempted totals survive every
/// caller-budget entry, including a budget reused after successful admission.
#[trace("TC-1331", "FR-531-AC-21")]
#[trace("TC-1331", "FR-531-AC-24")]
#[test]
fn opaque_caller_budgets_preserve_original_bounds_after_prior_joins() {
    use filament_contract_model::{ExactTypeProjectionErrorCode as Code, NativeJoinBudget};
    use fsl_eval::temporal::evidence::{EvidencePackage, PackageMismatch};
    use fsl_package::{NativeJoinFailure, NativeJoinLimits};
    let built = record_capture();
    let read = built.read(&built.emission);
    let (rows, _) = record_rows(&read);
    for entry in 0..3 {
        let construct = |budget: &mut NativeJoinBudget| -> Result<(), NativeJoinFailure> {
            if entry == 0 {
                BarePackage::new(read.admitted())
                    .with_canonical_bytes(read.canonical_bytes())
                    .with_supply(
                        fsl_package::BareSupply {
                            identities: &rows,
                            equality: None,
                        },
                        budget,
                    )
                    .map(|_| ())
            } else {
                let result = if entry == 1 {
                    EvidencePackage::from_read(&read, budget)
                } else {
                    EvidencePackage::from_emission(&built.emission, &read, budget)
                };
                result.map(|_| ()).map_err(|failure| match failure {
                    PackageMismatch::Exhausted(error) => *error,
                    other => panic!("authentic fixture refused before join: {other:?}"),
                })
            }
        };
        let mut measured = NativeJoinBudget::new(1 << 30, 1 << 30);
        construct(&mut measured).expect("measure genuine successful entry");
        let need = measured.consumed();
        assert!(need.work > 0 && need.storage > 0);
        // Only the bare entry reads the population catalog.
        let room = if entry == 0 {
            catalog_room(read.admitted())
        } else {
            filament_contract_model::NativeJoinCharge::default()
        };
        let mut exact =
            NativeJoinBudget::new(2 * need.work + room.work, 2 * need.storage + room.storage);
        construct(&mut exact).expect("first exact join");
        construct(&mut exact).expect("second exact join");
        assert_eq!(exact.consumed().work, 2 * need.work);
        assert_eq!(exact.consumed().storage, 2 * need.storage);
        for (work, storage, code, setting) in [
            (
                2 * need.work - 1,
                2 * need.storage,
                Code::ExhaustedWork,
                "i2.work_units",
            ),
            (
                2 * need.work,
                2 * need.storage - 1,
                Code::ExhaustedStorage,
                "i2.native_join_storage",
            ),
        ] {
            let mut budget = NativeJoinBudget::new(work, storage);
            construct(&mut budget).expect("first join precharges the caller budget");
            let error = construct(&mut budget).expect_err("second join is one unit short");
            let NativeJoinFailure::Projection(native) = error.native() else {
                panic!("identity fixture must preserve the native projection refusal");
            };
            assert_eq!(native.code, code);
            let (bound, consumed) = if code == Code::ExhaustedWork {
                (work, budget.consumed().work)
            } else {
                (storage, budget.consumed().storage)
            };
            assert_eq!(native.configured_bound, Some(bound));
            let diagnostic = error.limit().expect("admission attaches stage diagnostic");
            assert_eq!(diagnostic.setting().name(), setting);
            assert_eq!(diagnostic.configured_bound(), bound);
            let unpaid = budget
                .first_unpaid()
                .expect("owner records first unpaid charge");
            assert_eq!(diagnostic.actual(), u128::from(consumed) + unpaid.amount);
            assert!(diagnostic.actual() > u128::from(bound));
            assert_eq!(
                NativeJoinLimits::from_budget(&budget),
                NativeJoinLimits::new(work, storage)
            );
        }
    }
}

/// FR-531-AC-19, FR-940: the `when` guard of an `on each` clause with a
/// capture is typed over `over` and the trigger only, while a `holds`
/// condition is typed over those and the capture, so each projects its IEEE
/// ordering's operand binder at the level the checker wrote.
#[trace("TC-1331", "FR-531-AC-19")]
#[test]
fn a_guard_and_a_holds_term_project_their_ieee_operand_binders_at_the_checkers_levels() {
    let holder = tempfile::tempdir().unwrap();
    let source = holder.path().join("unit.native");
    let ordering = "-float64(bits: 0x3ff0000000000000) < float64(bits: 0x0000000000000000)";
    std::fs::write(
        &source,
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile t = \"filament.temporal.infinite-trace/v1\";\n\
             record Reading {{ level: Int[0, 9]; stopped: Boolean; }}\n\
             temporal Guarded using t over (r: Reading) clock \"steps\" \
             on each (q: Reading) when (r.level >= 0 and q.level >= 0 and {ordering}) \
             {{ capture start: Int[0, 9] = q.level; \
             eventually holds({ordering} and r.level >= start) }}\n"
        ),
    )
    .unwrap();
    let asked = fsl_command::checked_handoff::CheckedHandoffRequest {
        emit: fsl_command::emit_checked_v2::Request {
            source,
            package_name: "guard-handoff".into(),
            models: Vec::new(),
            libraries: Vec::new(),
            execution_points: None,
            temporal_selections: Vec::new(),
            out: None,
        },
        corpus: Corpus::None,
        native_join: fsl_package::V2ReadLimits::fixture().native_join_limits(),
    };
    let out = holder.path().join("handoff");
    write(&asked, &out).expect("the unit compiles and its handoff writes");
    let files = tree(&out);
    let package = admitted(&files["checked-package.json"], &evidence(&asked).unwrap());
    let rows = ReadIdentityRows::read(
        &files["identities.json"],
        &package,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .unwrap();
    let bare = BarePackage::new(&package)
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: None,
            },
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the fixture budget admits the supply");
    let row = package
        .temporal_clause_names()
        .and_then(|rows| rows.first())
        .expect("one named clause");
    let view = fsl_package::checked_views::temporal_subject(&package, &row.declaration).unwrap();
    let key = view.declaration_key().expect("a keyed clause");
    let guard = bare
        .project_guard(&key)
        .unwrap_or_else(|failure| panic!("the guard projects: {failure:?}"))
        .expect("the clause writes a guard");
    assert!(
        guard.named_binders().any(|(_, name)| name == "r")
            && guard.named_binders().any(|(_, name)| name == "q"),
        "the guard reads `over` and the trigger"
    );
    let position = view
        .formula_graph()
        .iter()
        .position(|entry| entry.kind() == Some(fsl_package::checked_views::FormulaOperation::Holds))
        .expect("a holds atom");
    bare.project_holds(&key, position)
        .unwrap_or_else(|failure| panic!("the holds term projects: {failure:?}"));
}

/// FR-944-AC-13 (TC-1332): a clock naming a unit the package declares that is
/// no linear time unit (`U`, a `Money` unit) is refused with the same cause by
/// the source route and the bare route, never read as a count of steps.
#[trace("FR-944-AC-13", "FR-944-AC-10", "TC-1332")]
#[test]
fn a_clock_naming_a_declared_non_time_unit_is_refused_on_both_routes() {
    for kind in ["fixed_sample", "timestamped_event"] {
        let built = recipe_naming(kind, Some("U"));
        let read = built.read(&built.emission);
        let emitted = EvidencePackage::from_emission(
            &built.emission,
            &read,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("emission");
        let bare = BarePackage::new(read.admitted()).with_canonical_bytes(read.canonical_bytes());
        let bytes = EvidencePackage::from_package(
            &bare,
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("bare");
        let mut causes = Vec::new();
        for package in [&emitted, &bytes] {
            let clause = clause_ids(package).into_iter().next().expect("a clause");
            let subject = package.subject(&clause, None).expect("reads");
            assert_eq!(
                subject.time_unit_scale,
                fsl_eval::temporal::evidence::ClockScale::Unreadable,
                "{kind}"
            );
            let asked = evidence_request(package, &clause, None, 2);
            let failure = run(package, &clause, &asked).0.expect_err("refused");
            causes.push(format!("{failure:?}"));
        }
        assert!(
            causes[0].contains("declared-time-unit-factor-is-readable"),
            "{kind}: {}",
            causes[0]
        );
        assert_eq!(causes[0], causes[1], "{kind}");
    }
}
