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
    clauses: Vec<fsl_semantics::check::CheckedTemporalClause>,
    types: TypeEnvironment,
    documents: fsl_semantics::model::intake::PackageInput,
}

fn fixture(
    formula: &str,
    copies: usize,
    reversed: bool,
    embedded: bool,
    identity: &str,
) -> Fixture {
    let text = text(formula, copies);
    let context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &context,
        fsl_foundation::SourceIdentity::new("test", identity),
        "interval.native",
        text.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let mut unit = fsl_forms::build_unit(&parsed).unwrap();
    if reversed {
        unit = fsl_forms::test_support::tc2090_unit_with_reversed_punctual_subtrees(&unit)
            .expect("the fixed original source-arena fixture");
    }
    let document = document();
    let documents = fsl_semantics::model::intake::package_input([document.as_slice()]).unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &documents,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .unwrap();
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "test:interval-source".to_owned(),
        unit,
        models,
        Vec::new(),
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
    let clauses = graph
        .temporal_clauses()
        .iter()
        .map(|clause| clause.clause().clone())
        .collect();
    let types = graph.scope().types().clone();
    let package = CheckedPackage::link_prepared(graph, owner).unwrap();
    Fixture {
        package,
        text,
        source,
        written,
        clauses,
        types,
        documents,
    }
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
            let emission = crate::emit_checked(&fixture.package, crate::EmitLimits::fixture()).unwrap();
            let admitted = crate::admit_checked_package(emission.package().bytes(), &fixture.documents,
                crate::V2ReadLimits::fixture()).unwrap();
            let mut budget = crate::V2ReadLimits::fixture().native_join_budget();
            let identities = emission.identity_rows(&admitted, &mut budget).unwrap();
            let equality = emission.equality_witness(&admitted, &mut budget).unwrap();
            let bare = crate::BarePackage::new(&admitted).with_supply(crate::BareSupply {
                identities: &identities, equality: Some(&equality),
            }, &mut budget).unwrap();
            let names = admitted.temporal_clause_names().unwrap();
            assert_eq!(names.len(), copies);
            for name in names {
                let clause_index = emission.temporal_rows().clauses.iter()
                    .find(|captured| captured.declaration == name.declaration && captured.occurrence == name.occurrence)
                    .expect("the exact emitted claim retains its original clause index").clause;
                let claim = filament_semantic_value::provenance::OccurrenceKey::new(
                    bare.node_key(&name.declaration).unwrap(),
                    filament_exact::Origin::new(filament_exact::Role::new("claim"), name.occurrence));
                let form = bare.temporal_clause_run_form_for_use(&claim, &mut budget).unwrap();
                let source = &fixture.clauses[clause_index];
                let binding = source.time_binding().unwrap().clone();
                let checked = fsl_semantics::check::CheckedTemporalClause::of_package_model_time_form(
                    form.clone(), &fixture.types, 1000, binding).unwrap();
                assert_eq!(checked.timed_form(), source.timed_form());
                if !embedded { assert_eq!(checked.unsupported_punctual(), source.unsupported_punctual()); }
                let mut retained = Vec::new();
                for (visit, pair) in form.temporal_intervals.iter().enumerate() {
                    let Some(pair) = pair else { continue };
                    let expected = fixture.written[clause_index].iter().find(|(ordinal, _, _)| *ordinal == pair.source_ordinal).unwrap();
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
                assert_eq!(retained.len(), fixture.written[clause_index].len());
                if reversed {
                    assert_eq!(retained, [4, 2], "formula visits differ from original arena ordinals");
                    let expected = fixture.written[clause_index].iter().min_by_key(|(ordinal, _, _)| *ordinal).unwrap();
                    assert_eq!(checked.unsupported_punctual(), Some(expected.1));
                    assert!(expected.1.start > fixture.text.find(PUNCTUAL).unwrap());
                }
            }
        }
    }
}

#[test]
#[trace("FSpec-TC-2090", "FSpec-FR-322-AC-665")]
fn authored_interval_producer_rejects_a_foreign_operator_region() {
    let fixture = fixture(
        "always eventually[2 ms, 2 ms] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-producer",
    );
    let expected = fixture.written[0][0].2;
    let result = crate::emit::emit_package(
        &fixture.package,
        |location| {
            let region = fixture.package.graph().region(location)?;
            if region.start() == expected.start as u64 && region.end() == expected.end as u64 {
                Some(
                    fsl_foundation::source::provenance::SourceRegion::new(
                        region.source().clone(),
                        region.start() + 1,
                        region.end(),
                    )
                    .unwrap(),
                )
            } else {
                Some(region)
            }
        },
        crate::EmitLimits::fixture(),
    );
    assert!(matches!(
        result,
        Err(crate::EmitRefusal::UseLocationInvariant { .. })
    ));
}

#[test]
#[trace("FSpec-TC-2090", "FSpec-FR-322-AC-666", "FR-276-AC-2")]
fn prepared_source_emission_preserves_original_owner_context_and_paid_prefix() {
    let fixture = fixture(
        "eventually[2 ms, 2 ms] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-owner",
    );
    let owner = fixture.package.source_use_owner().unwrap();
    let original = owner.lock().unwrap().cancel();
    let prefix = owner.lock().unwrap().consumed();
    assert!(
        prefix.0 > 0 && prefix.1 > 0,
        "source capture is already paid before E4"
    );
    let foreign = filament_exact::Cancel::new();
    assert_eq!(foreign.cause(), original.cause());
    assert_ne!(
        foreign, original,
        "equal causes do not establish owner identity"
    );
    assert!(matches!(
        crate::emit_checked_with_cancel(&fixture.package, &foreign, crate::EmitLimits::fixture()),
        Err(crate::EmitRefusal::SourceUseContextChanged)
    ));
    let changed = crate::EmitLimits::fixture().with_use_location_limits(prefix.0, prefix.1);
    assert!(matches!(
        crate::emit_checked(&fixture.package, changed),
        Err(crate::EmitRefusal::SourceUseContextChanged)
    ));
    assert_eq!(
        owner.lock().unwrap().consumed(),
        prefix,
        "context refusals neither reset nor spend"
    );
    let first = crate::emit_checked_with_cancel(
        &fixture.package,
        &original.clone(),
        crate::EmitLimits::fixture(),
    )
    .unwrap();
    let after_first = owner.lock().unwrap().consumed();
    assert!(after_first.0 > prefix.0 && after_first.1 > prefix.1);
    let second = crate::emit_checked_with_cancel(
        &fixture.package,
        &original.clone(),
        crate::EmitLimits::fixture(),
    )
    .unwrap();
    let after_second = owner.lock().unwrap().consumed();
    assert_eq!(first.package().bytes(), second.package().bytes());
    assert!(
        after_second.0 > after_first.0 && after_second.1 > after_first.1,
        "a repeated operation retains its original paid prefix"
    );
    original.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        crate::emit_checked_with_cancel(&fixture.package, &original, crate::EmitLimits::fixture()),
        Err(crate::EmitRefusal::Cancelled {
            cause: filament_exact::CancelCause::Requested
        })
    ));
    assert_eq!(owner.lock().unwrap().consumed(), after_second);
}

#[test]
#[trace("FSpec-TC-2090", "FSpec-FR-322-AC-662", "FSpec-FR-322-AC-666")]
fn prepared_source_boundary_refuses_graph_only_and_poisoned_owners() {
    let fixture = fixture(
        "always eventually[0 ms, *] holds(c.versionNumber = 2)",
        1,
        false,
        false,
        "interval-owner-refusal",
    );
    let graph_only = CheckedPackage::link(fixture.package.graph().clone());
    assert!(
        matches!(
            crate::emit_checked(&graph_only, crate::EmitLimits::fixture()),
            Err(crate::EmitRefusal::SourceUseOwnerRequired)
        ),
        "normalization cannot erase the prepared-owner obligation"
    );
    let owner = fixture.package.source_use_owner().unwrap();
    let poisoned = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _guard = owner.lock().unwrap();
        panic!("simulate a failed writer while the original owner is borrowed");
    }));
    assert!(poisoned.is_err());
    assert!(matches!(
        crate::emit_checked(&fixture.package, crate::EmitLimits::fixture()),
        Err(crate::EmitRefusal::SourceUseOwnerPoisoned)
    ));
}
