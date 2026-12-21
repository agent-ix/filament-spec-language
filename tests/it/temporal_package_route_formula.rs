// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-515 "One evaluator formula" and "Clause and row by key" (TC-1310 rows
//! 21 and 23), FR-516-AC-39 (TC-1311 row 39): the package route assesses the
//! checked clause the package holds, and a clause that cannot be paired by
//! name is refused at construction.

use std::sync::Arc;

use fsl_eval::simulation::test_route::with_ctx;
use fsl_eval::temporal::evidence::{
    ClauseFormula, ClauseWork, EvidencePackage, NonValueKind, PackageMismatch, Truth,
};
use fsl_eval::temporal::AggregateSample;
use fsl_package::CheckedNodeId;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;
use serde_json::Value;

use super::temporal_package_route::{
    cause, clause_ids, edited, event_clauses, recipe, request, run, same_named_clauses, twins,
};

const ONLY: &str = "temporal Only using t over (c: Config::ConfigVersion) clock \"model-steps\" \
                    on origin { eventually[0,1] holds(c.versionNumber <= 1) }";

/// The `Only` clause with `body` as its formula.
fn only(body: &str) -> String {
    format!(
        "temporal Only using t over (c: Config::ConfigVersion) clock \"model-steps\" \
         on origin {{ {body} }}"
    )
}

/// FR-515-AC-24, FR-516-AC-46 (TC-1310 row 24, TC-1311 row 46): an
/// `EvidencePackage` built by `from_emission` from an `Emission` whose
/// in-process clause formula differs from the package's `formula_graph()` in
/// one operation or one interval (each in its own run) refuses
/// `clause-unreadable` at the first call that reaches the clause, with an empty
/// charge log; the unaltered clause is
/// evaluated; and the `EvidencePackage` built by `from_read` over the same
/// bytes, paired with the same in-process source graph, is refused the same
/// way. The third run writes another node under a connective, which is an
/// operation difference at that position: an operand-edge change alone cannot
/// exist, because the pre-order of operations and the arities fix the edges.
#[trace("FR-515-AC-24", "FR-516-AC-39", "FR-516-AC-46", "TC-1310", "TC-1311")]
#[test]
fn a_package_formula_that_differs_from_the_checked_clause_is_unreadable() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    // The checked clause reads `eventually[0,1]`; the package is the
    // emission of a unit whose clause differs in one operation or one interval.
    for (what, source, body) in [
        (
            "an operation",
            ONLY.to_owned(),
            only("always[0,1] holds(c.versionNumber <= 1)"),
        ),
        (
            "an interval",
            ONLY.to_owned(),
            only("eventually[0,2] holds(c.versionNumber <= 1)"),
        ),
        (
            "a connective's operand (an operation difference)",
            only("eventually[0,1] (holds(c.versionNumber <= 1) and holds(c.versionNumber >= 0))"),
            only("eventually[0,1] (holds(c.versionNumber <= 1) and true)"),
        ),
    ] {
        let built = event_clauses(&source, &[("Only", "only-authority")]);
        let read = built.read(&built.emission);
        let unaltered = EvidencePackage::from_emission(
            &built.emission,
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        )
        .expect("the emission");
        let [clause] = clause_ids(&unaltered).try_into().expect("one clause");
        let asked = request(&unaltered, &clause, None, 3);
        assert!(
            run(&unaltered, &clause, &asked).is_ok(),
            "{what}: the unaltered clause"
        );

        // The read owns its witness supplier, so it ends before `built` moves.
        drop(unaltered);
        drop(read);
        let other = event_clauses(&body, &[("Only", "only-authority")]);
        let changed = built.with_emission_of(other);
        let read = changed.read(&changed.emission);
        let emitted = EvidencePackage::from_emission(
            &changed.emission,
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        )
        .expect("rows");
        let [clause] = clause_ids(&emitted).try_into().expect("one clause");
        let refused = run(&emitted, &clause, &asked);
        assert_eq!(
            cause(&refused.expect_err("a differing formula")),
            "clause-unreadable",
            "{what}"
        );

        // The read-back package is paired with the same in-process source
        // graph, so the same bytes are refused the same way.
        let back = EvidencePackage::from_read(
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        )
        .expect("the read-back package");
        let refused = run(&back, &clause, &asked);
        assert_eq!(
            cause(&refused.expect_err("a differing formula")),
            "clause-unreadable",
            "{what}: read back"
        );
    }
}

/// FR-516-AC-45 (TC-1311 row 45): a call over a `CheckedNodeId` absent from the
/// package, and over the id of a `protocol_clause` node, each returns
/// `Err(CallFailure::Admission)` with cause `clause-root-unresolved`, an empty
/// charge log.
#[trace("FR-516-AC-45", "TC-1311")]
#[test]
fn a_clause_the_package_does_not_hold_is_unresolved() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    let built = recipe("event_position");
    let read = built.read(&built.emission);
    let package = EvidencePackage::from_emission(
        &built.emission,
        &read,
        evidence_context.bounds(),
        evidence_context.storage(),
    )
    .expect("the emission");
    let due = clause_ids(&package).remove(0);
    let asked = request(&package, &due, None, 3);
    let protocol_clause = read
        .admitted()
        .resolved_graph()
        .nodes
        .iter()
        .zip(read.admitted().node_kinds())
        .find(|(_, kind)| {
            **kind
                == filament_contract_model::CheckedNodeKind::Protocol(
                    filament_contract_model::ProtocolForm::ProtocolClause,
                )
        })
        .map(|(node, _)| node.node_id.clone())
        .expect("R holds a protocol clause");
    let mut absent = due.clone();
    absent.ordinal += 1;
    for (what, id) in [("absent", absent), ("protocol clause", protocol_clause)] {
        let refused = run(&package, &id, &asked);
        assert_eq!(
            cause(&refused.expect_err(what)),
            "clause-root-unresolved",
            "{what}"
        );
    }
}

/// The formula the call measures is the package's own listing and not the
/// checked formula's arena.
#[trace("FR-515-AC-23", "TC-1310")]
#[test]
fn the_call_measures_the_package_listing() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    let built = event_clauses(
        "temporal Due using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { \
         always[0,5] (holds(c.versionNumber >= 1) and holds(c.versionNumber >= 2) \
         and holds(c.versionNumber >= 3)) }",
        &[("Due", "authority")],
    );
    let read = built.read(&built.emission);
    let package = EvidencePackage::from_read(
        &read,
        evidence_context.bounds(),
        evidence_context.storage(),
    )
    .expect("the read-back package");
    let [clause] = clause_ids(&package).try_into().expect("one clause");
    let subject = with_ctx(|ctx| package.subject(&clause, None, ctx)).expect("reads");
    let view = package
        .temporal_subject(&clause, evidence_context.bounds(), evidence_context.storage())
        .expect("the clause view fits fixture bounds")
        .expect("reads");
    assert_eq!(
        subject.facts.formula(),
        &with_ctx(|ctx| ClauseFormula::of_graph(view.formula_graph(), ctx))
            .expect("the formula graph fits fixture bounds")
    );
    let source = read
        .source()
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "Due")
        .expect("Due");
    let formula = source.clause().formula();
    assert_eq!(subject.facts.formula().work(), ClauseWork::of(formula));
}

const FIRST_SECOND: &str = "temporal First using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { eventually[0,1] holds(c.versionNumber <= 1) }\n\
     temporal Second using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { eventually[0,2] holds(c.versionNumber <= 2) }";

/// FR-515-AC-25 (TC-1310 row 26): over an `Emission` whose clause reference at
/// a position points at a clause carrying another name than the name row (or
/// at no clause), `from_emission` returns `PackageMismatch::ClauseRow` at
/// construction and no call is made.
#[trace("FR-515-AC-25", "TC-1310")]
#[test]
fn a_clause_reference_at_another_clause_is_refused_at_construction() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    let fixture = || {
        event_clauses(
            FIRST_SECOND,
            &[("First", "first-authority"), ("Second", "second-authority")],
        )
    };
    let built = fixture();
    let read = built.read(&built.emission);
    assert!(EvidencePackage::from_emission(
        &built.emission,
        &read,
        evidence_context.bounds(),
        evidence_context.storage(),
    )
    .is_ok());
    let refs = built.emission.temporal_rows().clauses().to_vec();
    let at = |position: fn(usize) -> usize| -> Vec<fsl_package::TemporalClauseRef> {
        refs.iter()
            .map(|found| fsl_package::TemporalClauseRef {
                clause: position(found.clause),
                ..found.clone()
            })
            .collect()
    };
    for (what, position) in [
        (
            "another clause's position",
            (|at| at ^ 1) as fn(usize) -> usize,
        ),
        ("a position beyond the graph", |_| 9),
    ] {
        let wrong = Arc::into_inner(fixture().emission)
            .expect("the clocked emission is owned")
            .with_temporal_clause_refs(at(position));
        assert!(
            matches!(
                EvidencePackage::from_emission(
                    &wrong,
                    &read,
                    evidence_context.bounds(),
                    evidence_context.storage(),
                ),
                Err(PackageMismatch::ClauseRow)
            ),
            "{what}"
        );
    }
}

/// FR-515-AC-26 (TC-1310 row 27): over a read package with two clauses of one
/// name, and over one with two name rows pairing to one clause, `from_read`
/// returns `PackageMismatch::AmbiguousName`; `from_emission` over the
/// two-clauses-of-one-name package pairs by `clause` position and constructs.
#[trace("FR-515-AC-26", "TC-1310")]
#[test]
fn an_ambiguous_name_is_refused_by_the_read_route_only() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    let same = same_named_clauses();
    let read = same.read(&same.emission);
    assert!(matches!(
        EvidencePackage::from_read(
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        ),
        Err(PackageMismatch::AmbiguousName)
    ));
    assert!(EvidencePackage::from_emission(
        &same.emission,
        &read,
        evidence_context.bounds(),
        evidence_context.storage(),
    )
    .is_ok());

    let renamed = edited(twins(), |wire| {
        for row in wire["temporal_clause_names"].as_array_mut().unwrap() {
            row["name"] = Value::from("First");
        }
    });
    let read = renamed.read(&renamed.emission);
    assert!(matches!(
        EvidencePackage::from_read(
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        ),
        Err(PackageMismatch::AmbiguousName)
    ));
}

/// FR-515-AC-27 (TC-1310 row 28): over an `Emission` whose `profile_selections`
/// do not match the package, `from_emission` returns
/// `PackageMismatch::ProfileSelections`.
#[trace("FR-515-AC-27", "TC-1310")]
#[test]
fn profile_selections_that_are_not_the_packages_are_refused() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    let built = event_clauses(ONLY, &[("Only", "only-authority")]);
    let read = built.read(&built.emission);
    let mut selections = built.emission.temporal_rows().profile_selections().to_vec();
    selections.pop();
    let wrong = Arc::into_inner(event_clauses(ONLY, &[("Only", "only-authority")]).emission)
        .expect("the clocked emission is owned")
        .with_temporal_profile_selections(selections);
    assert!(matches!(
        EvidencePackage::from_emission(
            &wrong,
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        ),
        Err(PackageMismatch::ProfileSelections)
    ));
}

/// FR-515-AC-28 (TC-1310 row 29): over an `Emission` whose `temporal_bindings`
/// rows do not match the package, `from_emission` returns
/// `PackageMismatch::Bindings`.
#[trace("FR-515-AC-28", "TC-1310")]
#[test]
fn bindings_that_are_not_the_packages_are_refused() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    let fixture = || event_clauses(ONLY, &[("Only", "only-authority")]);
    let built = fixture();
    let read = built.read(&built.emission);
    let mut bindings = built.emission.temporal_rows().bindings().to_vec();
    bindings[0].clock_name = "another-clock".into();
    let wrong = Arc::into_inner(fixture().emission)
        .expect("the clocked emission is owned")
        .with_temporal_bindings(bindings);
    assert!(matches!(
        EvidencePackage::from_emission(
            &wrong,
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        ),
        Err(PackageMismatch::Bindings)
    ));
    let none = Arc::into_inner(fixture().emission)
        .expect("the clocked emission is owned")
        .with_temporal_bindings(Vec::new());
    assert!(matches!(
        EvidencePackage::from_emission(
            &none,
            &read,
            evidence_context.bounds(),
            evidence_context.storage(),
        ),
        Err(PackageMismatch::Bindings)
    ));
}

/// FR-516-AC-47 (its `count` part only; `sum`, `min` and `max` are covered in
/// `fsl-eval`) and FR-516-AC-49 (TC-1311): the package subject
/// view reads an aggregate atom, so both clauses of the package are readable
/// and the aggregate atom is valued from the request's `aggregate_samples`,
/// never from the `holds` valuation map. `count over past[0,1]` of `Counted`
/// samples is 1 at position 0 and 2 afterwards: `min_count 1` makes the atom
/// true at every position (`truth = True`); `min_count 5` is starved, so the
/// result has no truth and a `Missing` `insufficient-data` non-value (count 1,
/// min_count 5) at position 0, although the request also supplies
/// `Valuation::True` at atom 0, which must not answer for it.
#[trace("FR-516-AC-47", "FR-516-AC-49", "TC-1311")]
#[test]
fn a_clause_with_an_aggregate_atom_is_read_from_its_samples() {
    let evidence_context = fsl_replay_base::test_support::FixtureContext::new();
    let clauses = "record Sample { level: Int[0, 9]; }\n\
        temporal Fed using t over (e: Sample) clock \"samples\" \
        on origin { always[0,2] (count over past[0,1] min_count 1 >= 1) }\n\
        temporal Starved using t over (e: Sample) clock \"samples\" \
        on origin { always[0,2] (count over past[0,1] min_count 5 >= 1) }";
    let built = event_clauses(clauses, &[("Fed", "fed"), ("Starved", "starved")]);
    let read = built.read(&built.emission);
    let package = EvidencePackage::from_emission(
        &built.emission,
        &read,
        evidence_context.bounds(),
        evidence_context.storage(),
    )
    .expect("the emission");
    let ids = clause_ids(&package);
    assert_eq!(ids.len(), 2);
    for id in &ids {
        with_ctx(|ctx| package.subject(id, None, ctx)).expect("the view reads the aggregate clause");
    }
    let named = |wanted: &str| {
        let row = package
            .rows()
            .names()
            .iter()
            .find(|row| &*row.name == wanted)
            .expect("the named clause");
        row.declaration.clone()
    };
    let call = |id: &CheckedNodeId| {
        let mut asked = request(&package, id, None, 3);
        for position in &mut asked.positions {
            position
                .aggregate_samples
                .insert(0, AggregateSample::Counted);
        }
        run(&package, id, &asked).expect("an aggregate clause evaluates from its samples")
    };
    assert_eq!(call(&named("Fed")).result().truth, Some(Truth::True));
    let starved = call(&named("Starved"));
    assert_eq!(starved.result().truth, None);
    let non_value = starved
        .result()
        .non_value
        .as_ref()
        .expect("the starved window is a non-value");
    assert_eq!(non_value.kind, NonValueKind::Missing);
    assert_eq!(non_value.code, "insufficient-data");
    assert_eq!(non_value.dimension.as_deref(), Some("valuation:0@0"));
    assert_eq!(
        non_value.detail,
        [
            ("count".to_owned(), "1".to_owned()),
            ("min_count".to_owned(), "5".to_owned())
        ]
    );
}

/// Supported aggregate samples retain authored defaults, whitespace and duration
/// spelling beside the admitted Formula use's exact selected byte region.
#[trace(
    "FR-516-AC-47",
    "FR-501-AC-32",
    "FR-283-AC-19",
    "FR-531-AC-65",
    "FR-531-AC-66"
)]
#[test]
fn supported_aggregate_samples_keep_exact_authored_use_labels() {
    use filament_contract_model::{CheckedUseLocationSlot, ClockConfiguration};
    use filament_exact::Cancel;
    use fsl_foundation::source::provenance::SourceRegion;
    use fsl_foundation::{SourceIdentity, Span};
    use fsl_replay::spine as replay;

    for (duration, atom) in [
        (false, "count over past[0,1] >= 1"),
        (false, "count  over past[0,1] min_count 1 >= 1"),
        (true, "count over past[0 ms, 1 ms] >= 1"),
        (true, "count  over past[ 0 ms , 1 ms ]  min_count 1  >=  1"),
    ] {
        let profile = if duration {
            "filament.temporal.timestamped-event.finite-window/v1"
        } else {
            "filament.temporal.event-position.false-extension/v1"
        };
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile t = \"{profile}\";\n\
             dimension Time; unit s : Time = rational(1, 1); unit ms : Time = rational(1, 1000) * s;\n\
             record Sample {{ level: Int[0, 9]; }}\n\
             temporal Exact using t over (e: Sample) clock \"samples\" on origin {{ always[0,2] ({atom}) }}\n"
        );
        let identity = SourceIdentity::new("test", "aggregate-use-labels");
        let limits = replay::SpineLimits::default();
        let cancel = Cancel::new();
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let parsed = replay::parse(
            &replay::ParseRequest {
                source: &identity,
                path: "aggregate.native",
                bytes: text.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .unwrap()
        .into_value();
        let clock = if duration {
            ClockConfiguration::TimestampedEvent {
                timestamp_unit: "ms".into(),
            }
        } else {
            ClockConfiguration::EventPosition {
                sequence_authority: "aggregate-samples".into(),
            }
        };
        let selections = [fsl_package::temporal_clock_selection(
            parsed.source().reference().clone(),
            Span {
                start: text.find("temporal Exact ").unwrap(),
                end: text.rfind('}').unwrap() + 1,
            },
            clock,
        )];
        let models = fsl_semantics::model::intake::ModelPackageInput::default();
        let selected = replay::select(
            &parsed,
            &models,
            limits.model,
            fixture.bounds(),
            fixture.storage(),
        )
            .unwrap()
            .into_value();
        let checked = replay::check(
            fsl_replay::spine::CheckSubject {
                parsed: &parsed,
                execution_points: Some(&Default::default()),
            },
            fsl_replay::spine::UnitCheckOptions {
                temporal_selections: &selections,
                ..fsl_replay::spine::UnitCheckOptions::new(
                    "aggregate-use-labels".to_owned(),
                    &selected,
                    &replay::DependencyInput::default(),
                    limits,
                    fixture.bounds(),
                    fixture.storage(),
                )
            },
        )
        .unwrap()
        .into_value();
        let emission = fsl_package::emit(
            checked.package(),
            &fsl_package::EmitRequest {
                temporal_selections: Some(&selections),
                ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            }
            .through_original_operation(),
        )
        .unwrap();
        let read = fsl_package::read_evaluation_emission(
            checked.package(),
            &emission,
            fsl_semantics::library::LibraryName::new("aggregate-use-labels").unwrap(),
            &models,
            fsl_package::V2ReadLimits::fixture(),
            fsl_package::EmitLimits::fixture(),
            fsl_package::SourceWitnessSupplier::new(&emission),
        )
        .unwrap();
        let package = EvidencePackage::from_emission(
            &emission,
            &read,
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
        let row = read
            .admitted()
            .temporal_clause_names()
            .unwrap()
            .iter()
            .find(|row| row.name.as_ref() == "Exact")
            .unwrap();
        let mut asked = request(&package, &row.declaration, Some(row.occurrence), 3);
        for position in &mut asked.positions {
            position
                .aggregate_samples
                .insert(0, AggregateSample::Counted);
        }
        let evaluated = run(&package, &row.declaration, &asked)
            .expect("the supported sample aggregate evaluates");
        assert_eq!(evaluated.result().truth, Some(Truth::True), "{atom}");
        assert!(evaluated.result().non_value.is_none(), "{atom}");

        let node = checked
            .package()
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == "Exact")
            .unwrap();
        let raw_use = node
            .clause()
            .formula()
            .nodes()
            .iter()
            .position(|node| {
                matches!(
                    node,
                    filament_checked::model::temporal::FormulaNode::Aggregate { .. }
                )
            })
            .unwrap();
        let start = text.find(atom).unwrap();
        let expected = SourceRegion::new(
            checked.source().reference().clone(),
            u64::try_from(start).unwrap(),
            u64::try_from(start + atom.len()).unwrap(),
        )
        .unwrap();
        let rendered = replay::render_clause_atom(
            checked.package(),
            std::slice::from_ref(checked.source()),
            "Exact",
            raw_use,
        )
        .unwrap();
        assert_eq!(rendered.name, atom);
        assert_eq!(rendered.region, expected);
        let rows = read
            .admitted()
            .checked_term_data()
            .unwrap()
            .use_locations
            .as_ref()
            .unwrap();
        let exact = rows
            .iter()
            .filter(|selected| {
                selected.root.declaration == row.declaration
                    && selected.root.occurrence == row.occurrence
                    && selected.root.slot == CheckedUseLocationSlot::Formula
                    && selected.visit == u64::try_from(raw_use).unwrap()
            })
            .collect::<Vec<_>>();
        assert_eq!(exact.len(), 1);
        let selected = &exact[0].region;
        assert_eq!(selected.source.authority.as_ref(), identity.authority);
        assert_eq!(selected.source.identity.as_ref(), identity.identity);
        assert_eq!(
            (selected.start, selected.end),
            (expected.start(), expected.end())
        );
        assert_eq!(
            checked.source().slice(Span {
                start: usize::try_from(selected.start).unwrap(),
                end: usize::try_from(selected.end).unwrap(),
            }),
            Some(atom)
        );
    }
}
