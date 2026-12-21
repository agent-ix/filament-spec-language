// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC2090 authored interval provenance through the native typed producer.

use super::*;
use filament_contract_model::{CheckedUseLocationRoot, CheckedUseLocationSlot};

const PUNCTUAL: &str = "[2 ms, 2 ms]";

fn document() -> Vec<u8> {
    let mut document: Value = serde_json::from_slice(
        super::admission_corpus::config_version_unit::DOMAIN_PACKAGE.as_bytes(),
    )
    .unwrap();
    document["types"][1]["operations"] = json!([]);
    wire_bytes(&document).unwrap()
}

fn text(formula: &str, copies: usize) -> String {
    let clauses = (0..copies).map(|index| format!(
        "temporal C{index} using t over (c: Config::ConfigVersion) clock \"model-time\" on origin {{ {formula} }}\n"
    )).collect::<String>();
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        profile c = \"filament.temporal.complete/v1\";\n\
        profile t = \"filament.temporal.timed/v1\";\n\
        model Config = {:?};\n\
        dimension Time;\nunit ms : Time = rational(1, 1);\ntime Config dense unit ms;\n{clauses}",
        super::admission_corpus::config_version_unit::PACKAGE_IDENTITY
    )
}

struct Fixture {
    package: CheckedPackage,
    text: String,
    source: fsl_foundation::source::provenance::RawSourceRef,
    written: Vec<Vec<(u64, fsl_foundation::Span, fsl_foundation::Span)>>,
    documents: fsl_semantics::model::intake::ModelPackageInput,
}

fn admission_documents(
    documents: &fsl_semantics::model::intake::ModelPackageInput,
) -> std::collections::BTreeMap<String, Vec<u8>> {
    documents
        .iter()
        .map(|(identity, document)| (identity.clone(), document.to_json_bytes()))
        .collect()
}

/// The explicit original prepared operation of `fixture`'s package.
fn operation(fixture: &Fixture) -> crate::SourceEmissionOperation<'_> {
    crate::original_source_operation(&fixture.package).unwrap()
}

/// A fixture's checked graph before it is linked.
struct Unlinked {
    graph: fsl_semantics::check::SourceCheckedGraph,
    owner: crate::UseEmissionBudget,
    text: String,
    source: fsl_foundation::source::provenance::RawSourceRef,
    written: Vec<Vec<(u64, fsl_foundation::Span, fsl_foundation::Span)>>,
    documents: fsl_semantics::model::intake::ModelPackageInput,
}

fn fixture(
    formula: &str,
    copies: usize,
    reversed: bool,
    embedded: bool,
    identity: &str,
) -> Fixture {
    let unlinked = unlinked(formula, copies, reversed, embedded, identity);
    Fixture {
        package: crate::link_prepared(unlinked.graph, unlinked.owner).unwrap(),
        text: unlinked.text,
        source: unlinked.source,
        written: unlinked.written,
        documents: unlinked.documents,
    }
}

fn unlinked(
    formula: &str,
    copies: usize,
    reversed: bool,
    embedded: bool,
    identity: &str,
) -> Unlinked {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = text(formula, copies);
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("test", identity),
        "interval.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let mut unit = fsl_forms::build_unit(&parsed).unwrap();
    if reversed {
        unit = fsl_forms::test_support::tc2090_unit_with_reversed_punctual_subtrees(&unit)
            .expect("the fixed original source-arena fixture");
    }
    let document = document();
    let documents = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &documents,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap();
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "test:interval-source".to_owned(),
        unit,
        models,
        Vec::new(),
        &bounds,
        &storage,
    )
    .unwrap();
    let mut prefix = 0;
    let source = if embedded {
        use fsl_foundation::source_map::{Layout, Segment, SourceMap};
        let opening = "# wrapper\n```ix:native\n";
        prefix = opening.len();
        let original = fsl_foundation::source::Source::read(
            fsl_foundation::SourceIdentity::new("test", format!("{identity}-wrapper")),
            "interval.md",
            format!("{opening}{text}```\n").as_bytes(),
            text.len() + 100,
        )
        .unwrap();
        let region = fsl_foundation::Span {
            start: prefix,
            end: prefix + text.len(),
        };
        let mapping = SourceMap::verify(
            original.clone(),
            parsed.source().clone(),
            region,
            vec![Segment {
                body: fsl_foundation::Span {
                    start: 0,
                    end: text.len(),
                },
                original: region,
            }],
            Layout::default(),
            1,
        )
        .unwrap();
        declarations.embedding = Some(Arc::new(mapping));
        original.reference().clone()
    } else {
        parsed.source().reference().clone()
    };
    let written = declarations
        .temporal_clauses
        .iter()
        .map(|clause| {
            clause
                .form
                .formula
                .iter()
                .filter_map(|(id, node)| {
                    let fsl_forms::TemporalNodeForm::Operator(operator) = node else {
                        return None;
                    };
                    let interval = operator.interval.as_ref()?;
                    let span = interval.span();
                    Some((
                        id.index() as u64,
                        fsl_foundation::Span {
                            start: span.start + prefix,
                            end: span.end + prefix,
                        },
                        fsl_foundation::Span {
                            start: operator.span.start + prefix,
                            end: operator.span.end + prefix,
                        },
                    ))
                })
                .collect()
        })
        .collect();
    let mut owner =
        crate::UseEmissionBudget::new(crate::EmitLimits::fixture(), &filament_exact::Cancel::new());
    let graph = owner
        .check_source(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            false,
        )
        .unwrap();
    Unlinked {
        graph,
        owner,
        text,
        source,
        written,
        documents,
    }
}

/// An owned copy of a checked clause's model-time binding.
fn copied_binding(
    binding: &filament_checked::model::temporal::ModelTimeBinding,
) -> filament_checked::model::temporal::ModelTimeBinding {
    use filament_checked::model::temporal::TimeSourceKind;
    let (bounds, storage) = crate::emit::tests::execution();
    let source = match binding.source() {
        TimeSourceKind::Dense => TimeSourceKind::Dense,
        TimeSourceKind::Tick { operation, period } => TimeSourceKind::Tick {
            operation: operation.clone(),
            period: period
                .checked_copy(&bounds, &storage)
                .expect("a period copy"),
        },
    };
    fsl_semantics::source::model_time_binding(
        binding.model().to_owned(),
        source,
        binding.unit().to_owned(),
    )
}

#[test]
#[trace(
    "FSpec-TC-2090",
    "FSpec-FR-322-AC-662",
    "FSpec-FR-322-AC-663",
    "FSpec-FR-322-AC-664",
    "FSpec-FR-322-AC-665",
    "FR-234-AC-3"
)]
fn authored_interval_native_pairs_preserve_source_order_and_exact_brackets() {
    let (bounds, storage) = crate::emit::tests::execution();
    for (formula, copies, reversed, embedded) in [
        ("always (holds(c.versionNumber = 0) implies eventually[2 ms, 2 ms] holds(c.versionNumber = 2))", 1, false, false),
        ("eventually[2 ms, 2 ms] holds(c.versionNumber = 2)", 1, false, false),
        ("always (eventually[2 ms, 2 ms] holds(c.versionNumber = 0) and eventually[2 ms, 2 ms] holds(c.versionNumber = 2))", 2, false, false),
        ("always (eventually[2 ms, 2 ms] holds(c.versionNumber = 0) and eventually[2 ms, 2 ms] holds(c.versionNumber = 2))", 1, true, false),
        ("always (eventually[2 ms, 2 ms] holds(c.versionNumber = 0) and eventually[2 ms, 2 ms] holds(c.versionNumber = 2))", 1, true, true),
        ("always eventually[0 ms, *] holds(c.versionNumber = 2)", 1, false, false),
    ] {
        for identity in ["interval-first", "interval-second"] {
            let fixture = fixture(formula, copies, reversed, embedded, identity);
            let emission = crate::original_source_operation(&fixture.package)
                .unwrap()
                .emit(&crate::EmitRequest::new(crate::EmitLimits::fixture()))
                .unwrap();
            let admitted = crate::package_admission::admit_checked_package(emission.package().bytes(), &admission_documents(&fixture.documents),
                crate::V2ReadLimits::fixture())
                .unwrap();
            let mut budget = crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
            let identities = crate::emit::identity_rows::identity_rows(&emission, &admitted, &mut budget).unwrap();
            let equality = crate::emit::equality_reader::equality_witness(&emission, &admitted, &mut budget).unwrap();
            let bare = crate::BarePackage::new(&admitted).with_supply(crate::BareSupply {
                identities: &identities, equality: Some(&equality),
            }, &mut budget).unwrap();
            let names = admitted.temporal_clause_names().unwrap();
            assert_eq!(names.len(), copies);
            for name in names {
                let clause_index = emission.temporal_rows().clauses().iter()
                    .find(|captured| captured.declaration == name.declaration && captured.occurrence == name.occurrence)
                    .expect("the exact emitted claim retains its original clause index").clause;
                let claim = filament_semantic_value::provenance::OccurrenceKey::new(
                    bare
                        .node_key(&name.declaration, &bounds, &storage)
                        .unwrap()
                        .expect("the claim's declaration has a key"),
                    { let (b, s) = crate::emit::tests::execution(); filament_exact::Origin::construct({ let (b, s) = crate::emit::tests::execution(); filament_exact::Role::construct(String::from("claim"), &b, &s).expect("a role") }, name.occurrence, &b, &s).expect("an origin") });
                let form = bare.temporal_clause_run_form_for_use(&claim, &mut budget).unwrap();
                let record = fixture.package.checker_record();
                let source = record.checked().temporal_clauses()[clause_index].clause();
                let source_facts = &record.temporal_clause_facts()[clause_index];
                let binding = copied_binding(source_facts.time_binding().unwrap());
                let package_form = bare.temporal_clause_run_form_for_use(&claim, &mut budget).unwrap();
                let (checked, checked_facts) = fsl_semantics::source::package_model_time_clause(
                    package_form, record.scope().types(), 1000, binding, &bounds, &storage).unwrap();
                assert_eq!(checked.timed_form(), source.timed_form());
                // An embedded body keeps the wrapper's original coordinates, so its package
                // punctual span is in wrapper coordinates and the body-local source span is
                // not comparable; the reversed-embedded case asserts the span below instead.
                if !embedded { assert_eq!(checked_facts.unsupported_punctual(), source_facts.unsupported_punctual()); }
                let mut retained = Vec::new();
                for (visit, pair) in form.temporal_intervals.iter().enumerate() {
                    let Some(pair) = pair else { continue };
                    let carried = pair;
                    let pair = carried.checked();
                    let expected = fixture.written[clause_index].iter().find(|(ordinal, _, _)| *ordinal == pair.source_ordinal).unwrap();
                    assert_eq!((carried.source_ordinal(), carried.region()), (pair.source_ordinal, (pair.region.start, pair.region.end)));
                    assert_eq!((pair.region.start, pair.region.end), (expected.1.start as u64, expected.1.end as u64));
                    assert_eq!((pair.operator_region.start, pair.operator_region.end), (expected.2.start as u64, expected.2.end as u64));
                    assert_eq!(pair.region.source.authority.as_ref(), fixture.source.authority());
                    assert_eq!(pair.region.source.identity.as_ref(), fixture.source.identity());
                    assert_ne!(pair.region, pair.operator_region);
                    let root = CheckedUseLocationRoot { declaration: name.declaration.clone(), occurrence: name.occurrence,
                        slot: CheckedUseLocationSlot::TemporalInterval { formula_ordinal: visit as u64 } };
                    let mut cursor = admitted.use_locations_with_budget(&root, &mut budget).unwrap();
                    let read = cursor.next_location().unwrap().unwrap();
                    assert_eq!(read.row.visit, 0);
                    assert_eq!(read.row.term_ordinal, 0);
                    assert!(read.path.is_empty());
                    assert_eq!(read.temporal_interval, Some(pair));
                    assert!(cursor.next_location().unwrap().is_none());
                    retained.push(pair.source_ordinal);
                }
                assert_eq!(retained.len(), fixture.written[clause_index].len(), "{formula} {identity} {:?}", form.temporal_intervals);
                if reversed {
                    assert_eq!(retained, [4, 2], "formula visits differ from original arena ordinals");
                    let expected = fixture.written[clause_index].iter().min_by_key(|(ordinal, _, _)| *ordinal).unwrap();
                    assert_eq!(checked_facts.unsupported_punctual(), Some(expected.1));
                    assert!(expected.1.start > fixture.text.find(PUNCTUAL).unwrap());
                }
            }
        }
    }
}

#[test]
#[trace("FSpec-TC-2090", "FSpec-FR-322-AC-666", "FR-276-AC-2")]
fn prepared_source_emission_preserves_original_owner_context() {
    let fixture = fixture(
        "eventually[2 ms, 2 ms] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-owner",
    );
    let owner = crate::test_support::source_use_owner_for_test(&fixture.package).unwrap();
    let original = crate::test_support::source_use_cancel_for_test(owner)
        .expect("source-use owner is not poisoned");
    let foreign = filament_exact::Cancel::new();
    assert_eq!(foreign.cause(), original.cause());
    assert_ne!(
        foreign, original,
        "equal causes do not establish owner identity"
    );
    assert!(matches!(
        operation(&fixture).emit(&crate::EmitRequest {
            cancel: Some(&foreign),
            ..crate::EmitRequest::new(crate::EmitLimits::fixture())
        }),
        Err(crate::EmitRefusal::SourceUseContextChanged)
    ));
    let changed = crate::EmitLimits::fixture().with_use_location_limits(
        crate::EmitLimits::fixture().use_location_work_units - 1,
        crate::EmitLimits::fixture().use_location_storage - 1,
    );
    assert!(matches!(
        operation(&fixture).emit(&crate::EmitRequest::new(changed)),
        Err(crate::EmitRefusal::SourceUseContextChanged)
    ));
    let first = operation(&fixture)
        .emit(&crate::EmitRequest {
            cancel: Some(&original.clone()),
            ..crate::EmitRequest::new(crate::EmitLimits::fixture())
        })
        .unwrap();
    let second = operation(&fixture)
        .emit(&crate::EmitRequest {
            cancel: Some(&original.clone()),
            ..crate::EmitRequest::new(crate::EmitLimits::fixture())
        })
        .unwrap();
    assert_eq!(first.package().bytes(), second.package().bytes());
    original.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        operation(&fixture).emit(&crate::EmitRequest {
            cancel: Some(&original),
            ..crate::EmitRequest::new(crate::EmitLimits::fixture())
        }),
        Err(crate::EmitRefusal::Cancelled {
            cause: filament_exact::CancelCause::Requested
        })
    ));
}

/// Opening the original operation reads the owner's handles under the one
/// lock it takes: the opening thread returns, twice in a row, instead of
/// waiting on a lock it already holds, which no deadline or cancellation
/// could reach.
#[test]
#[trace("FSpec-TC-2090", "FSpec-FR-322-AC-666")]
fn the_original_operation_opens_without_waiting_on_its_own_owner_lock() {
    let fixture = fixture(
        "eventually[2 ms, 2 ms] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-reopen",
    );
    let (opened, received) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        for _ in 0..2 {
            let open = crate::original_source_operation(&fixture.package).is_ok();
            opened.send(open).expect("the test thread is listening");
        }
    });
    for pass in 0..2 {
        assert_eq!(
            received.recv_timeout(std::time::Duration::from_secs(60)),
            Ok(true),
            "opening the original operation (pass {pass}) returns an operation"
        );
    }
}

#[test]
#[trace(
    "FSpec-TC-2090",
    "FSpec-FR-322-AC-662",
    "FSpec-FR-322-AC-664",
    "FSpec-FR-322-AC-666"
)]
fn prepared_source_boundary_refuses_graph_only_and_poisoned_owners() {
    let (bounds, storage) = crate::emit::tests::execution();
    let fixture = fixture(
        "always eventually[0 ms, *] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-owner-refusal",
    );
    // Main captures authored intervals in lowering, so a plain link needs no owner.
    let graph_only = CheckedPackage::link(
        unlinked(
            "always eventually[0 ms, *] holds(c.versionNumber = 2)",
            1,
            false,
            false,
            "interval-owner-refusal",
        )
        .graph,
    );
    let plain = crate::emit(
        &graph_only,
        &crate::EmitRequest::new(crate::EmitLimits::fixture()),
    )
    .expect("a plain-linked package emits without an owner");
    let admitted = crate::package_admission::admit_checked_package(
        plain.package().bytes(),
        &admission_documents(&fixture.documents),
        crate::V2ReadLimits::fixture(),
    )
    .unwrap();
    let mut budget = crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let identities =
        crate::emit::identity_rows::identity_rows(&plain, &admitted, &mut budget).unwrap();
    let equality =
        crate::emit::equality_reader::equality_witness(&plain, &admitted, &mut budget).unwrap();
    let bare = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    let names = admitted.temporal_clause_names().unwrap();
    assert_eq!(names.len(), 1);
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        bare.node_key(&names[0].declaration, &bounds, &storage)
            .unwrap()
            .expect("the claim's declaration has a key"),
        {
            let (b, s) = crate::emit::tests::execution();
            filament_exact::Origin::construct(
                {
                    let (b, s) = crate::emit::tests::execution();
                    filament_exact::Role::construct(String::from("claim"), &b, &s).expect("a role")
                },
                names[0].occurrence,
                &b,
                &s,
            )
            .expect("an origin")
        },
    );
    let form = bare
        .temporal_clause_run_form_for_use(&claim, &mut budget)
        .unwrap();
    assert!(
        form.temporal_intervals.iter().any(Option::is_some),
        "a plain-linked package carries the written [0 ms, *] interval pair: {:?}",
        form.temporal_intervals
    );
    assert!(
        matches!(
            crate::emit(
                &fixture.package,
                &crate::EmitRequest::new(crate::EmitLimits::fixture())
            ),
            Err(crate::EmitRefusal::SourceUseOwnerRequired)
        ),
        "raw emission of a package that carries an owner refuses"
    );
    let owner = crate::test_support::source_use_owner_for_test(&fixture.package).unwrap();
    let poisoned = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _guard = owner.lock().unwrap();
        panic!("simulate a failed writer while the original owner is borrowed");
    }));
    assert!(poisoned.is_err());
    assert!(matches!(
        crate::original_source_operation(&fixture.package).err(),
        Some(crate::EmitRefusal::SourceUseOwnerPoisoned)
    ));
}

#[test]
#[trace("FSpec-TC-2090", "FSpec-FR-322-AC-666", "FR-276-AC-2")]
fn independent_caller_owners_emit_identical_bytes_and_share_one_grant() {
    let fixture = fixture(
        "eventually[2 ms, 2 ms] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-independent",
    );
    let expected = operation(&fixture)
        .emit(&crate::EmitRequest::new(crate::EmitLimits::fixture()))
        .unwrap();
    let grant = crate::test_support::source_use_owner_for_test(&fixture.package).unwrap();
    let grants_before = Arc::strong_count(grant);

    let cancel_one = filament_exact::Cancel::new();
    let mut first = crate::UseEmissionBudget::new(crate::EmitLimits::fixture(), &cancel_one);
    let first_bytes = crate::source_emission_operation(&fixture.package, &mut first)
        .unwrap()
        .emit(&crate::EmitRequest::new(crate::EmitLimits::fixture()))
        .unwrap();
    // A larger valid allowance and another Cancel are another independent request.
    let larger = crate::EmitLimits::fixture().with_use_location_limits(
        crate::EmitLimits::fixture().use_location_work_units * 2,
        crate::EmitLimits::fixture().use_location_storage * 2,
    );
    let cancel_two = filament_exact::Cancel::new();
    let mut second = crate::UseEmissionBudget::new(larger, &cancel_two);
    let second_bytes = crate::source_emission_operation(&fixture.package, &mut second)
        .unwrap()
        .emit(&crate::EmitRequest::new(larger))
        .unwrap();
    assert_eq!(first_bytes.package().bytes(), expected.package().bytes());
    assert_eq!(second_bytes.package().bytes(), expected.package().bytes());
    // Both borrowers retain the SAME original grant: flat, never a chain.
    for borrower in [&first, &second] {
        assert!(Arc::ptr_eq(&borrower.retention_grant().unwrap(), grant));
    }
    assert_eq!(Arc::strong_count(grant), grants_before + 2);

    // The same explicit owner emits again; a different source or a
    // foreign prepared owner is refused, never rebound.
    let again = crate::source_emission_operation(&fixture.package, &mut first)
        .unwrap()
        .emit(&crate::EmitRequest::new(crate::EmitLimits::fixture()))
        .unwrap();
    assert_eq!(again.package().bytes(), expected.package().bytes());
    let other = self::fixture(
        "eventually[2 ms, 2 ms] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-other",
    );
    assert!(matches!(
        crate::source_emission_operation(&other.package, &mut first).err(),
        Some(crate::EmitRefusal::SourceUseOwnerRequired)
    ));
    let mut prepared = crate::UseEmissionBudget::from_shared(Arc::clone(
        crate::test_support::source_use_owner_for_test(&other.package).unwrap(),
    ));
    assert!(matches!(
        crate::source_emission_operation(&fixture.package, &mut prepared).err(),
        Some(crate::EmitRefusal::SourceUseOwnerRequired)
    ));
    drop(prepared);
    assert!(
        Arc::ptr_eq(&first.retention_grant().unwrap(), grant),
        "identity stays immutable"
    );
    drop((first, second));
    assert_eq!(Arc::strong_count(grant), grants_before);
}

#[test]
#[trace("FSpec-TC-2090", "FSpec-FR-322-AC-666")]
fn a_denied_explicit_owner_keeps_its_first_denial_and_reuses_no_partial_output() {
    let fixture = fixture(
        "eventually[2 ms, 2 ms] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-denied",
    );
    let tiny = crate::EmitLimits::fixture().with_use_location_limits(1, 1);
    let mut owner = crate::UseEmissionBudget::new(tiny, &filament_exact::Cancel::new());
    let first = crate::source_emission_operation(&fixture.package, &mut owner)
        .unwrap()
        .emit(&crate::EmitRequest::new(tiny))
        .expect_err("the explicit allowance is too small");
    let second = crate::source_emission_operation(&fixture.package, &mut owner)
        .unwrap()
        .emit(&crate::EmitRequest::new(tiny))
        .expect_err("the same denied owner stays denied");
    assert_eq!(first.to_string(), second.to_string());
    assert!(crate::remembered_emission(&fixture.package).is_none());
}
