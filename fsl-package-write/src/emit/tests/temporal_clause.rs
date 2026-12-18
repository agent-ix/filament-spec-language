// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337 (TC-524, TC-1079): a checked temporal clause emits as FSpec FR-370's
//! `temporal`/`temporal_clause` node over ADR-018 §6's ConfigVersion subject,
//! FSL's I2 read admits it and refuses each FR-370 defect at FR-370's locus, and
//! the I2 lookup returns each declaration's identity triple and `over` node.

use filament_contract_model::CheckedPackageRefusalCode;
use filament_exact::Origin;
use filament_semantic_value::checking::CheckMode;
use fsl_semantics::check::SourceCheckedGraph;

use super::admission_corpus::config_version_unit;
use super::*;
use crate::read::{clause_roots, resolve_clause_root, ClauseRoot, V2ReadRefusal};

pub(super) const INFINITE: &str = "filament.temporal.infinite-trace/v1";
pub(super) const EVENT: &str = "filament.temporal.event-position.false-extension/v1";

/// ADR-018 §6's clause formula.
const EVENTUALLY_TWO: &str = "always eventually holds(c.versionNumber = 2)";

/// FR-1000-AC-3 (TC-2957): a reference literal emits its canonical key bytes with
/// the wire's dedicated `reference` value kind; model aliases share one term.
#[trace("TC-2957", "FR-1000-AC-3")]
#[test]
fn a_reference_literal_emits_its_kind_and_canonical_identity() {
    let graph = check_graph(&unit(
        EVENT,
        "model Alias = \"example/config-version\";\n\
         function same_config using v(): Reference<Config::ConfigVersion> pure { Config::ConfigVersion#\"a\" }\n\
         function same_alias using v(): Reference<Alias::ConfigVersion> pure { Alias::ConfigVersion#\"a\" }",
    ));
    let emission = crate::emit(
        &CheckedPackage::link(graph),
        &crate::EmitRequest::new(crate::emit::EmitLimits::fixture()),
    )
    .expect("the package emits the reference literal");
    let wire = wire(&emission);
    let literals: Vec<_> = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "value" && node["semantic_form"] == "literal")
        .collect();
    let [literal] = literals.as_slice() else {
        panic!("the two aliases share one literal term: {literals:?}");
    };
    assert_eq!(literal["body"]["term"], "literal");
    assert_eq!(literal["body"]["value_kind"], "reference");
    assert_eq!(literal["body"]["value"], "61");
}

/// The ConfigVersion domain package document.
pub(super) fn document() -> &'static [u8] {
    config_version_unit::DOMAIN_PACKAGE.as_bytes()
}

/// A unit selecting the ConfigVersion model and the temporal profile
/// `profile` as `t`, then `declarations`.
pub(super) fn unit(profile: &str, declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"{profile}\";\n\
         model Config = \"example/config-version\";\n\
         {declarations}\n"
    )
}

/// The clause `name` over `c: Config::ConfigVersion` whose body is `body`.
pub(super) fn declared(name: &str, body: &str) -> String {
    declared_on(name, "on origin", body)
}

/// The clause `name` over `c: Config::ConfigVersion`, activated as
/// `activation`, whose body is `body`.
pub(super) fn declared_on(name: &str, activation: &str, body: &str) -> String {
    format!(
        "temporal {name} using t over (c: Config::ConfigVersion) clock \"model-steps\" \
         {activation} {{ {body} }}"
    )
}

/// ADR-018 §6's `ReachesTwo` with fairness `fair` (empty for none).
fn reaches_two(fair: &str) -> String {
    declared("ReachesTwo", &format!("{fair}{EVENTUALLY_TWO}"))
}

/// One compiled temporal unit: the checked graph's clauses, the emission
/// and its wire.
pub(super) struct Compiled {
    pub(super) clauses: Vec<filament_checked::model::temporal::CheckedTemporalClauseNode>,
    pub(super) emission: Emission,
    pub(super) wire: Value,
}

/// `unit` through S1, S2, I1, the assembler, check, link and the v2
/// emitter, with nothing omitted.
pub(super) fn compile(unit: &str) -> Compiled {
    compile_with(unit, &|clause| fixture_clock(clause.profile()))
}

/// [`compile`] with the clock configuration `clock` selects for each clause.
pub(super) fn compile_with(
    unit: &str,
    clock: &dyn Fn(
        &filament_checked::model::temporal::CheckedTemporalClause,
    ) -> Option<filament_contract_model::ClockConfiguration>,
) -> Compiled {
    let (graph, owner) = prepared_graph(
        unit,
        crate::EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("the source preparation is admitted");
    let mut selections: Vec<_> = clauses_of(&graph)
        .iter()
        .filter_map(|temporal| {
            Some(crate::emit::temporal_clock_selection(
                graph.source().clone(),
                crate::emit::tests::temporal_span(&graph, temporal),
                clock(temporal.clause())?,
            ))
        })
        .collect::<Vec<_>>();
    selections.sort_by_key(|selection| {
        clauses_of(&graph)
            .iter()
            .find(|temporal| {
                crate::emit::tests::temporal_span(&graph, temporal) == selection.declaration_span
            })
            .map(|temporal| super::node_id(temporal.identity()))
    });
    let clauses = clauses_of(&graph).to_vec();
    let emission = emit_selected(
        &crate::link_prepared(graph, owner).expect("the original source owner links"),
        &selections,
        crate::EmitLimits::fixture(),
    )
    .expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    Compiled {
        clauses,
        emission,
        wire,
    }
}

/// The emitted temporal row table retains the exact checked wire identity for
/// each declaration occurrence, so spine evaluation can join strict read-back
/// to the compiler's selected clause without a name-based fallback.
#[trace("TC-138", "FR-050-AC-6")]
#[test]
fn emitted_temporal_rows_retain_checked_declaration_identity() {
    let compiled = compile(&unit(
        EVENT,
        &declared("Bound", "eventually[0,1] holds(c.versionNumber = 2)"),
    ));
    let temporal = compiled.clauses.first().expect("one checked clause");
    let declaration = compiled
        .emission
        .temporal_binding_rows()
        .declaration(temporal.identity(), temporal.claim().ordinal())
        .expect("each emitted temporal occurrence has a checked declaration ID");
    let binding = compiled
        .emission
        .temporal_binding_rows()
        .get(temporal.identity(), temporal.claim().ordinal())
        .expect("the configured clause has its exact temporal binding");

    assert_eq!(declaration, &binding.declaration);
}

/// The emitted temporal sidecar is admitted at an exact byte ceiling; a
/// one-byte-short read is incomplete and a fresh exact retry admits the same
/// package.
#[trace("TC-138", "FR-050-AC-5")]
#[test]
fn emitted_temporal_sidecar_strict_read_has_exact_retry_boundary() {
    let compiled = compile(&unit(
        EVENT,
        &declared("Bound", "eventually[0,1] holds(c.versionNumber = 2)"),
    ));
    let bytes = compiled.emission.package().bytes();
    let evidence = evidence(&compiled.wire);
    let byte_limit = u64::try_from(bytes.len()).expect("package byte count fits u64");
    let exact = filament_contract_model::CheckedPackageReadLimits {
        bytes: byte_limit,
        ..filament_contract_model::CheckedPackageReadLimits::bounded()
    };
    let admitted = match filament_contract_model::CheckedPackageV2::read(bytes, exact, &evidence) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(package) => *package,
        other => panic!("exact temporal package byte limit admits: {other:?}"),
    };

    let one_short = filament_contract_model::CheckedPackageReadLimits {
        bytes: byte_limit.saturating_sub(1),
        ..exact
    };
    let incomplete = filament_contract_model::CheckedPackageV2::read(bytes, one_short, &evidence);
    let filament_contract_model::CheckedPackageV2ReadResult::Incomplete(incomplete) = incomplete
    else {
        panic!("one byte below the emitted size refuses before parsing");
    };
    assert_eq!(
        incomplete.limit_kind,
        filament_contract_model::CheckedPackageLimit::Bytes
    );
    assert_eq!(incomplete.limit, byte_limit.saturating_sub(1));
    assert_eq!(incomplete.consumed, byte_limit);

    let retried = match filament_contract_model::CheckedPackageV2::read(bytes, exact, &evidence) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(package) => *package,
        other => panic!("fresh exact retry admits the same temporal package: {other:?}"),
    };
    assert_eq!(admitted, retried);
}

pub(super) fn fixture_clock(
    profile: filament_checked::model::temporal::TemporalProfile,
) -> Option<filament_contract_model::ClockConfiguration> {
    use filament_checked::model::temporal::TemporalProfile as P;
    use filament_contract_model::{ClockConfiguration as C, ClockExactNumber as N};

    match profile {
        P::EventPositionFalseExtension => Some(C::EventPosition {
            sequence_authority: "test-order-events".into(),
        }),
        P::FixedSampleFalseExtension => Some(C::FixedSample {
            epoch: N::Integer {
                decimal: "0".into(),
            },
            period: N::Rational {
                numerator: "1".into(),
                denominator: "10".into(),
            },
            unit: "test-milliseconds".into(),
        }),
        P::TimestampedEventFiniteWindow => Some(C::TimestampedEvent {
            timestamp_unit: "test-rfc3339".into(),
        }),
        P::InfiniteTrace | P::Timed => None,
    }
}

/// The temporal clauses `graph` checked.
fn clauses_of(
    graph: &SourceCheckedGraph,
) -> &[filament_checked::model::temporal::CheckedTemporalClauseNode] {
    graph.checked().temporal_clauses()
}

pub(super) fn check_graph(unit: &str) -> SourceCheckedGraph {
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"))
}

/// Emit through the package's explicit original prepared operation when it has
/// one; ordinary linked packages keep the plain source route.
pub(super) fn emit_selected(
    package: &CheckedPackage,
    selections: &[crate::emit::TemporalClockSelection],
    limits: EmitLimits,
) -> Result<crate::emit::Emission, EmitRefusal> {
    if crate::has_original_source_operation(package) {
        crate::original_source_operation(package)?
            .emit(&crate::EmitRequest {
                temporal_selections: Some(selections),
                ..crate::EmitRequest::new(limits)
            })
    } else {
        crate::emit(
            package,
            &crate::EmitRequest {
                temporal_selections: Some(selections),
                ..crate::EmitRequest::new(limits)
            },
        )
    }
}

/// The analysis pass over the package's explicit original operation.
fn emit_analysis(
    package: &CheckedPackage,
    selections: &[crate::emit::TemporalClockSelection],
    limits: EmitLimits,
) -> crate::AnalysisEmission {
    match crate::original_source_operation(package) {
        Ok(mut operation) => operation.emit(
            &crate::EmitRequest {
                temporal_selections: Some(selections),
                ..crate::EmitRequest::new(limits)
            }
            .analysis(),
        ),
        Err(refusal) => crate::AnalysisEmission::Refused(refusal),
    }
}

pub(super) fn prepared_graph(
    unit: &str,
    limits: EmitLimits,
    cancel: &filament_exact::Cancel,
) -> Result<(SourceCheckedGraph, crate::UseEmissionBudget), EmitRefusal> {
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    let declarations =
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles");
    let mut owner = crate::UseEmissionBudget::new(limits, cancel);
    let graph = owner
        .check_source(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            false,
        )
        .map_err(|refusal| match refusal {
            fsl_semantics::check::SourcePreparedCheckRefusal::Source(refusal) => {
                crate::UseEmissionBudget::source_refusal(refusal)
            }
            fsl_semantics::check::SourcePreparedCheckRefusal::Check(refusals) => {
                panic!("the package checks: {refusals:?}")
            }
        })?;
    Ok((graph, owner))
}

fn prepared_package(
    unit: &str,
    limits: EmitLimits,
    cancel: &filament_exact::Cancel,
) -> Result<CheckedPackage, EmitRefusal> {
    let (graph, owner) = prepared_graph(unit, limits, cancel)?;
    crate::link_prepared(graph, owner)
}

fn check_graph_with_s3_input_limit(
    unit: &str,
    input_bytes: u64,
) -> Result<
    (SourceCheckedGraph, crate::UseEmissionBudget),
    Vec<fsl_semantics::check::SemanticCheckRefusal>,
> {
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    let declarations =
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles");
    let mut owner =
        crate::UseEmissionBudget::new(EmitLimits::fixture(), &filament_exact::Cancel::new());
    let graph = owner
        .check_source(
            declarations,
            CheckMode::Linked,
            CheckingLimits::default().with_input_bytes(input_bytes),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            false,
        )
        .map_err(|refusal| match refusal {
            fsl_semantics::check::SourcePreparedCheckRefusal::Check(refusals) => refusals,
            fsl_semantics::check::SourcePreparedCheckRefusal::Source(refusal) => {
                panic!("the fixture source capture is funded: {refusal:?}")
            }
        })?;
    Ok((graph, owner))
}

/// FR-322-AC-294: the emitter joins each explicit clock selection to one
/// checked source locus and writes the selected typed clock beside the exact
/// emitted declaration id. The clock name comes from the checked clause.
#[trace("TC-134", "FSpec-FR-322-AC-294")]
#[test]
fn event_position_binding_uses_the_exact_checked_selection() {
    let compiled = compile(&unit(
        EVENT,
        &declared("Bound", "eventually[0,1] holds(true)"),
    ));
    let bindings = compiled.wire["temporal_bindings"]
        .as_array()
        .expect("clock-configured clauses emit bindings");
    let [binding] = bindings.as_slice() else {
        panic!("one checked clause produces one selected clock binding: {bindings:?}");
    };
    assert_eq!(binding["clock_name"], "model-steps");
    assert_eq!(
        binding["clock"],
        json!({"kind": "event_position", "sequence_authority": "test-order-events"})
    );
    assert_eq!(
        binding["declaration"],
        clause_node(&compiled.wire)["node_id"]
    );
}

/// FR-322-AC-344, FR-322-AC-361: two structurally equal clauses share one
/// node with two `claim` occurrences, and the package carries one binding row
/// and one name row per occurrence ordinal, each name the clause's own.
#[trace("TC-233", "FSpec-FR-322-AC-344", "FSpec-FR-322-AC-361")]
#[test]
fn a_shared_clause_node_carries_one_binding_and_one_name_per_occurrence() {
    let body = "eventually[0,1] holds(true)";
    let compiled = compile(&unit(
        EVENT,
        &format!("{}\n{}", declared("First", body), declared("Second", body)),
    ));
    let [first, second] = compiled.clauses.as_slice() else {
        panic!("two checked clauses");
    };
    assert_eq!(first.identity(), second.identity());
    let node_id = clause_node(&compiled.wire)["node_id"].clone();
    let ordinals = [first.claim().ordinal(), second.claim().ordinal()];
    assert_eq!(ordinals, [0, 1]);
    let bindings = compiled.wire["temporal_bindings"]
        .as_array()
        .expect("bindings");
    assert_eq!(
        bindings
            .iter()
            .map(|row| (row["declaration"].clone(), row["occurrence"].as_u64()))
            .collect::<Vec<_>>(),
        [(node_id.clone(), Some(0)), (node_id.clone(), Some(1))]
    );
    let names = compiled.wire["temporal_clause_names"]
        .as_array()
        .expect("names");
    assert_eq!(
        names
            .iter()
            .map(|row| (
                row["declaration"].clone(),
                row["occurrence"].as_u64(),
                row["name"].as_str().map(str::to_owned)
            ))
            .collect::<Vec<_>>(),
        [
            (node_id.clone(), Some(0), Some("First".to_owned())),
            (node_id, Some(1), Some("Second".to_owned()))
        ]
    );
    admit(&compiled);
}

/// FR-322-AC-343, FR-322-AC-345: a clause's name is no part of its identity,
/// and the name rows are present exactly when the graph holds a clause.
#[trace("TC-233", "FSpec-FR-322-AC-343", "FSpec-FR-322-AC-345")]
#[test]
fn names_follow_clauses_and_never_enter_node_identity() {
    let body = "eventually[0,1] holds(true)";
    let ids = |wire: &Value| {
        wire["semantic_graph"]["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .map(|node| node["node_id"].clone())
            .collect::<Vec<_>>()
    };
    let one = compile(&unit(EVENT, &declared("Alpha", body)));
    let other = compile(&unit(EVENT, &declared("Beta", body)));
    assert_eq!(ids(&one.wire), ids(&other.wire));
    assert_eq!(one.wire["temporal_clause_names"][0]["name"], "Alpha");
    assert_eq!(other.wire["temporal_clause_names"][0]["name"], "Beta");
    // An unconfigured profile still names its clause, with no binding row.
    let plain = compile(&unit(INFINITE, &reaches_two("")));
    assert_eq!(plain.wire["temporal_clause_names"][0]["name"], "ReachesTwo");
    assert!(plain.wire.get("temporal_bindings").is_none());
    // A graph with no clause omits the member.
    let none = compile(&unit(
        INFINITE,
        "function same using v(a: String, b: String): Boolean pure { a = b }",
    ));
    assert!(none.wire.get("temporal_clause_names").is_none());
}

/// FR-050-AC-5 / FR-513-AC-10, TC-1308 row 20's I2 half: the reader admits
/// three-binding package bytes at
/// their exact size, refuses one byte below it naming `i2.input_bytes`, then
/// returns an equal admitted read on retry.
#[trace("TC-1308", "FR-050-AC-5", "FR-513-AC-10")]
#[test]
fn three_temporal_bindings_observe_i2_input_byte_bounds() {
    let declarations = [
        declared("BoundA", "eventually[0,1] holds(c.versionNumber = 1)"),
        declared("BoundB", "eventually[0,1] holds(c.versionNumber = 2)"),
        declared("BoundC", "eventually[0,1] holds(c.versionNumber = 3)"),
    ]
    .join("\n");
    let source = unit(EVENT, &declarations);
    let compiled = compile(&source);
    let bytes = compiled.emission.package().bytes();
    let wire = &compiled.wire;
    assert_eq!(wire["temporal_bindings"].as_array().unwrap().len(), 3);
    let retried = compile(&source);
    assert_eq!(retried.emission.package().bytes(), bytes);

    let evidence = evidence(wire);
    let exact = V2ReadLimits {
        artifact_bytes: bytes.len(),
        ..V2ReadLimits::fixture()
    };
    let read = |limits| read_v2(bytes, library(), limits, &evidence);
    let one_short = read(V2ReadLimits {
        artifact_bytes: bytes.len() - 1,
        ..exact
    });
    let Read::Limit(limit) = one_short else {
        panic!("one byte under i2.input_bytes refuses at I2: {one_short:?}");
    };
    assert_eq!(limit.setting(), fsl_foundation::Setting::I2InputBytes);
    assert_eq!(
        limit.configured_bound(),
        u64::try_from(bytes.len() - 1).unwrap()
    );
    assert_eq!(limit.actual(), u128::try_from(bytes.len()).unwrap());
    let first = read(exact);
    let second = read(exact);
    assert!(matches!(&first, Read::Verified { .. }));
    assert_eq!(second, first, "retry reproduces the admitted read");
}

/// FR-050-AC-5 / FR-513-AC-10: S3 bounds checked declaration preimages in a
/// package with three temporal bindings; an exact bound admits, one byte
/// short names `s3.input_bytes`, and retry emits the same bytes.
#[trace("TC-1308", "FR-050-AC-5", "FR-513-AC-10")]
#[test]
fn three_temporal_bindings_observe_s3_input_byte_bounds() {
    use fsl_semantics::check::{CheckCause, CheckingLimitKind};

    let declarations = [
        "function inputProbe using v(): Boolean pure { not not not true }".to_owned(),
        declared("BoundA", "eventually[0,1] holds(c.versionNumber = 1)"),
        declared("BoundB", "eventually[0,1] holds(c.versionNumber = 2)"),
        declared("BoundC", "eventually[0,1] holds(c.versionNumber = 3)"),
    ]
    .join("\n");
    let source = unit(EVENT, &declarations);
    let baseline = compile(&source);
    assert_eq!(
        baseline.wire["temporal_bindings"].as_array().unwrap().len(),
        3
    );

    let mut exact = 0;
    let (graph, owner) = loop {
        match check_graph_with_s3_input_limit(&source, exact) {
            Ok(graph) => break graph,
            Err(refusals) => {
                let required = refusals
                    .iter()
                    .filter_map(|refusal| match &*refusal.cause {
                        CheckCause::ResourceExhausted(limit)
                            if limit.kind == CheckingLimitKind::InputBytes =>
                        {
                            Some(limit.actual)
                        }
                        _ => None,
                    })
                    .max()
                    .and_then(|actual| u64::try_from(actual).ok())
                    .expect("the refusal reports s3.input_bytes");
                assert!(required > exact, "the retry raises the exact bound");
                exact = required;
            }
        }
    };
    assert!(exact > 0);
    let refusals = check_graph_with_s3_input_limit(&source, exact - 1)
        .err()
        .expect("one byte below the measured S3 limit refuses");
    assert!(refusals.iter().any(|refusal| {
        matches!(
            refusal.cause.as_ref(),
            CheckCause::ResourceExhausted(limit)
                if limit.kind == CheckingLimitKind::InputBytes
                    && limit.limit == exact - 1
        )
    }));

    let selections: Vec<_> = clauses_of(&graph)
        .iter()
        .map(|temporal| {
            crate::emit::temporal_clock_selection(
                graph.source().clone(),
                crate::emit::tests::temporal_span(&graph, temporal),
                fixture_clock(temporal.clause().profile()).expect("event clock selection"),
            )
        })
        .collect();
    let emission = emit_selected(
        &crate::link_prepared(graph, owner).expect("the original source owner links"),
        &selections,
        crate::EmitLimits::fixture(),
    )
    .expect("the exact-limit graph emits");
    assert_eq!(emission.omitted(), []);
    assert_eq!(
        emission.package().bytes(),
        baseline.emission.package().bytes()
    );
}

/// FR-322-AC-294: the compatibility entry point cannot invent a selection
/// for a profile whose checked declarations require clock configuration.
#[trace("TC-134", "TC-138", "FSpec-FR-322-AC-294", "FR-050-AC-2")]
#[test]
fn configured_temporal_clause_without_selection_refuses_emission() {
    let source_text = unit(
        EVENT,
        &declared("Bound", "eventually[0,1] holds(c.versionNumber = 2)"),
    );
    let source_len = source_text.len() as u64;
    let cancel = filament_exact::Cancel::new();
    let (graph, owner) = prepared_graph(&source_text, EmitLimits::fixture(), &cancel)
        .expect("the source preparation is admitted");
    let temporal = clauses_of(&graph)
        .first()
        .expect("one configured temporal clause");
    let source_ref = graph.source();
    let source_label = format!("{}/{}", source_ref.authority(), source_ref.identity());
    let span = crate::emit::tests::temporal_span(&graph, temporal);
    let package =
        crate::link_prepared(graph, owner).expect("the original source owner links");
    let refusal = crate::original_source_operation(&package)
        .and_then(|mut operation| operation.emit(&crate::EmitRequest::new(ceiling())))
        .expect_err("configured temporal clauses require explicit clock selection");
    assert!(matches!(
        &refusal,
        crate::emit::EmitRefusal::MissingTemporalClockSelection { .. }
    ));
    let message = refusal.to_string();
    assert!(!message.contains("RawSourceRef {"), "{message}");
    assert!(!message.contains("Span {"), "{message}");
    assert!(
        message.contains(&format!(
            "{source_label} bytes {}..{}",
            span.start, span.end
        )),
        "{message}"
    );
    let refusal = crate::original_source_operation(&package)
        .and_then(|mut operation| {
            operation.emit(&crate::EmitRequest {
                cancel: Some(&cancel),
                ..crate::EmitRequest::new(crate::EmitLimits::fixture())
            })
        })
        .expect_err("the cancelable default also refuses to invent a clock configuration");
    assert!(matches!(
        refusal,
        crate::emit::EmitRefusal::MissingTemporalClockSelection { .. }
    ));
    let source = package.checker_record().source().clone();
    let refusal = crate::original_source_operation(&package)
        .and_then(|mut operation| {
            operation.emit(
                &crate::EmitRequest::new(crate::EmitLimits::fixture()).regions(&move |_| {
                    Some(
                        fsl_foundation::source::provenance::SourceRegion::new(
                            source.clone(),
                            0,
                            source_len,
                        )
                        .unwrap(),
                    )
                }),
            )
        })
        .expect_err("caller-placed emission also requires an explicit clock configuration");
    assert!(
        matches!(
            refusal,
            crate::emit::EmitRefusal::MissingTemporalClockSelection { .. }
        ),
        "{refusal:?}"
    );
}

#[trace("FR-621-AC-31", "FR-277-AC-16")]
#[test]
fn analysis_retains_the_full_final_graph_and_every_missing_temporal_declaration() {
    let source_text = unit(
        EVENT,
        &format!(
            "{}{}\n\
             temporal Independent using u over (c: Config::ConfigVersion) clock \"model-steps\" on origin {{ always holds(c.versionNumber >= 0) }}\n\
             possible Reach using v over (c: Config::ConfigVersion) {{ true }}\n\
             hyper Pair using u over behaviours (c: Config::ConfigVersion) forall trace a of Config forall trace b of Config \
             {{ always holds(c.versionNumber @ a = c.versionNumber @ b) }}\n\
             function Twice using v(x: Int[0, 2]): Int[0, 4] pure {{ x + x }}\n",
            declared("First", "eventually[0,1] holds(c.versionNumber = 2)"),
            declared("Second", "always[0,1] holds(c.versionNumber >= 0)")
        ),
    )
    .replace("model Config =", "profile u = \"filament.temporal.infinite-trace/v1\";\nmodel Config =");
    let cancel = filament_exact::Cancel::new();
    let (graph, owner) = prepared_graph(&source_text, EmitLimits::fixture(), &cancel)
        .expect("the source preparation is admitted");
    let declarations: Vec<_> = clauses_of(&graph)
        .iter()
        .filter(|node| fixture_clock(node.clause().profile()).is_some())
        .map(|node| node.identity().clone())
        .collect();
    let selections: Vec<_> = clauses_of(&graph)
        .iter()
        .filter_map(|node| {
            Some(crate::emit::temporal_clock_selection(
                graph.source().clone(),
                crate::emit::tests::temporal_span(&graph, node),
                fixture_clock(node.clause().profile())?,
            ))
        })
        .collect();
    let package =
        crate::link_prepared(graph, owner).expect("the original source owner links");
    let ordinary_refusal = emit_selected(&package, &[], crate::EmitLimits::fixture())
        .expect_err("ordinary emission still requires every configured clock selection");
    let partial = match emit_analysis(&package, &[], crate::EmitLimits::fixture()) {
        crate::AnalysisEmission::GraphOnly { graph, refusal } => {
            assert_eq!(
                refusal, ordinary_refusal,
                "the original cause, declaration and source span are retained"
            );
            assert_eq!(refusal.code(), fsl_foundation::Code::MissingDeclaration);
            assert_eq!(refusal.cause(), Some("missing-selection"));
            graph
        }
        _ => panic!("the complete graph is retained without emitting package bytes"),
    };
    for declaration in declarations {
        assert!(partial.unavailable().contains_key(&declaration));
    }
    let emission = emit_selected(&package, &selections, crate::EmitLimits::fixture())
        .expect("all explicit clock configurations permit ordinary emission");
    let complete = crate::wire_id::WireGraph::read_package_bytes(emission.package().bytes())
        .expect("full graph");
    assert_eq!(
        partial.graph().keys(),
        complete.keys(),
        "no node is removed, reindexed or assigned an earlier requirement ordinal"
    );
    let admitted = crate::read::read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence(&wire(&emission)),
    )
    .expect("the complete package is strictly admitted")
    .into_value()
    .admitted;
    let mut available = 0;
    let mut unavailable = 0;
    for root in crate::clause_roots(&admitted).expect("temporal roots") {
        match partial.identity(crate::EmissionIdentityKind::Temporal, root.occurrence()) {
            Ok(Some(identity)) => {
                assert_eq!(identity.over(), root.over());
                available += 1;
            }
            Err(refusal) => {
                assert!(matches!(
                    refusal,
                    crate::EmitRefusal::MissingTemporalClockSelection { .. }
                ));
                unavailable += 1;
            }
            Ok(None) => panic!("an exact emitted temporal declaration must be found"),
        }
        assert!(partial
            .identity(crate::EmissionIdentityKind::StateGraph, root.occurrence())
            .unwrap()
            .is_none());
    }
    assert_eq!((available, unavailable), (1, 2));
    let roots = crate::state_graph_roots(&admitted).expect("state-graph roots");
    assert_eq!(roots.len(), 1);
    for root in roots {
        let identity = partial
            .identity(crate::EmissionIdentityKind::StateGraph, root.occurrence())
            .unwrap()
            .expect("retained state-graph root");
        assert_eq!(identity.over(), root.over());
        let unknown = filament_semantic_value::provenance::OccurrenceKey::new(
            root.occurrence().node().clone(),
            Origin::new(filament_exact::Role::new("claim"), u64::MAX),
        );
        assert!(partial
            .identity(crate::EmissionIdentityKind::StateGraph, &unknown)
            .unwrap()
            .is_none());
        let wrong_role = filament_semantic_value::provenance::OccurrenceKey::new(
            root.occurrence().node().clone(),
            Origin::new(filament_exact::Role::new("expression"), 0),
        );
        assert!(partial
            .identity(crate::EmissionIdentityKind::StateGraph, &wrong_role)
            .unwrap()
            .is_none());
    }
    let hyper = crate::hyper_roots(&admitted).expect("hyper roots");
    assert_eq!(hyper.len(), 1);
    for root in hyper {
        assert!(partial
            .identity(crate::EmissionIdentityKind::Hyper, root.occurrence())
            .unwrap()
            .is_some());
    }
    let cancelled = filament_exact::Cancel::new();
    let cancelled_package = prepared_package(&source_text, EmitLimits::fixture(), &cancelled)
        .expect("the source preparation is admitted before cancellation");
    cancelled.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        match crate::original_source_operation(&cancelled_package) {
            Ok(mut operation) => operation.emit(
                &crate::EmitRequest {
                    temporal_selections: Some(&[]),
                    cancel: Some(&cancelled),
                    ..crate::EmitRequest::new(crate::EmitLimits::fixture())
                }
                .analysis()
            ),
            Err(refusal) => crate::AnalysisEmission::Refused(refusal),
        },
        crate::AnalysisEmission::Refused(crate::EmitRefusal::Cancelled {
            cause: filament_exact::CancelCause::Requested
        })
    ));
    assert!(matches!(
        emit_analysis(&package, &[], crate::EmitLimits::new(1)),
        crate::AnalysisEmission::Refused(crate::EmitRefusal::OutputLimit(_))
    ));
    assert_graph_only_identity_budget(&source_text, &partial);
}

/// FR-322-AC-294: configuration shape is checked against the selected law,
/// and selections cannot be duplicated or moved to a different source locus.
#[trace(
    "TC-134",
    "TC-138",
    "TC-1308",
    "FSpec-FR-322-AC-294",
    "FR-513-AC-9",
    "FR-050-AC-2"
)]
#[test]
fn temporal_clock_selections_are_unique_locus_bound_and_profile_typed() {
    let (graph, owner) = prepared_graph(
        &unit(
            EVENT,
            &declared("Bound", "eventually[0,1] holds(c.versionNumber = 2)"),
        ),
        EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("source preparation");
    let temporal = &clauses_of(&graph)[0];
    let event_selection = crate::emit::temporal_clock_selection(
        graph.source().clone(),
        crate::emit::tests::temporal_span(&graph, temporal),
        fixture_clock(temporal.clause().profile()).expect("event profile selection"),
    );
    let package =
        crate::link_prepared(graph, owner).expect("the original source owner links");

    let duplicate = [event_selection.clone(), event_selection.clone()];
    assert!(matches!(
        emit_selected(&package, &duplicate, crate::EmitLimits::fixture()),
        Err(crate::emit::EmitRefusal::DuplicateTemporalClockSelection { .. })
    ));

    let wrong_profile = crate::emit::TemporalClockSelection {
        clock: filament_contract_model::ClockConfiguration::TimestampedEvent {
            timestamp_unit: "test-rfc3339".into(),
        },
        ..event_selection.clone()
    };
    let wrong_profile_span = wrong_profile.declaration_span;
    let refusal = emit_selected(&package, &[wrong_profile], crate::EmitLimits::fixture())
        .expect_err("a clock configuration must match its checked profile");
    assert!(matches!(
        &refusal,
        crate::emit::EmitRefusal::TemporalClockProfileMismatch { span, .. }
            if *span == wrong_profile_span
    ));
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
    assert_eq!(refusal.cause(), Some("timed-node-reference"));

    let wrong_source = crate::emit::TemporalClockSelection {
        source: fsl_foundation::source::provenance::RawSourceRef::new(
            "test-authority",
            "different-source",
        )
        .expect("valid fixture source"),
        ..event_selection.clone()
    };
    let wrong_source_span = wrong_source.declaration_span;
    let wrong_source_ref = wrong_source.source.clone();
    let refusal = emit_selected(&package, &[wrong_source], crate::EmitLimits::fixture())
        .expect_err("a selection cannot name a different source document");
    assert!(matches!(
        &refusal,
        crate::emit::EmitRefusal::SurplusTemporalClockSelection { source_ref, span }
            if *span == wrong_source_span && source_ref == &wrong_source_ref
    ));
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
    assert_eq!(refusal.cause(), Some("timed-node-reference"));

    let out_of_range = crate::emit::TemporalClockSelection {
        declaration_span: fsl_foundation::Span { start: 0, end: 1 },
        ..event_selection.clone()
    };
    let out_of_range_span = out_of_range.declaration_span;
    let refusal = emit_selected(&package, &[out_of_range], crate::EmitLimits::fixture())
        .expect_err("an out-of-range declaration locus is a bad node reference");
    assert!(matches!(
        &refusal,
        crate::emit::EmitRefusal::SurplusTemporalClockSelection { span, .. }
            if *span == out_of_range_span
    ));
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
    assert_eq!(refusal.cause(), Some("timed-node-reference"));
}

/// FR-513-AC-9 / TC-1308 row 19: a selection's definition identity is the
/// declaration's `temporal_profile` law that the lock's `profile_selections`
/// row names. Another profile's identity, another authority, an empty
/// identity and an extended identity each refuse `invalid_package` /
/// `invalid-value` naming `definition`; the selection that names the law
/// emits, and the row carries no field the selection added.
#[trace("TC-1308", "FR-513-AC-9", "FR-050-AC-1", "FR-050-AC-3")]
#[test]
fn a_substituted_definition_identity_refuses_emission_at_the_definition_field() {
    use crate::emit::EmitRefusal;
    use filament_contract_model::CheckedArtifactRef;

    let event = "filament.temporal.event-position.false-extension/v1";
    let fixed = "filament.temporal.fixed-sample.false-extension/v1";
    let timestamped = "filament.temporal.timestamped-event.finite-window/v1";
    let cases = [
        (EVENT, "eventually[0,1] holds(c.versionNumber = 2)", event),
        (
            "filament.temporal.fixed-sample.false-extension/v1",
            "eventually[0,5] holds(c.versionNumber = 2)",
            fixed,
        ),
        (
            "filament.temporal.timestamped-event.finite-window/v1",
            "always[1,9] holds(c.versionNumber >= 1)",
            timestamped,
        ),
    ];
    for (profile, body, law) in cases {
        let (graph, owner) = prepared_graph(
            &unit(profile, &declared("Bound", body)),
            EmitLimits::fixture(),
            &filament_exact::Cancel::new(),
        )
        .expect("source preparation");
        let temporal = &clauses_of(&graph)[0];
        let span = crate::emit::tests::temporal_span(&graph, temporal);
        let clock = fixture_clock(temporal.clause().profile()).expect("clock profile");
        let selected = crate::emit::temporal_clock_selection(graph.source().clone(), span, clock);
        assert_eq!(
            selected.definition,
            CheckedArtifactRef {
                authority: "agent-ix".into(),
                identity: law.into(),
            },
            "the constructor names the definition the clock alternative selects"
        );
        let package =
            crate::link_prepared(graph, owner).expect("the original source owner links");
        let emission = emit_selected(
            &package,
            std::slice::from_ref(&selected),
            crate::EmitLimits::fixture(),
        )
        .expect("the selection that names the clause's own law emits");
        assert_eq!(
            emission.temporal_rows().profile_selections().len(),
            1,
            "the lock names the one law the selection was joined to"
        );
        assert_eq!(
            emission.temporal_rows().profile_selections()[0].definition,
            selected.definition
        );

        let other = [event, fixed, timestamped]
            .into_iter()
            .find(|identity| *identity != law)
            .expect("another profile");
        for definition in [
            CheckedArtifactRef {
                authority: "agent-ix".into(),
                identity: other.into(),
            },
            CheckedArtifactRef {
                authority: "other-authority".into(),
                identity: law.into(),
            },
            CheckedArtifactRef {
                authority: "agent-ix".into(),
                identity: String::new().into(),
            },
            CheckedArtifactRef {
                authority: "agent-ix".into(),
                identity: format!("{law}x").into(),
            },
        ] {
            let mut substituted = selected.clone();
            substituted.definition = definition;
            let refusal = emit_selected(&package, &[substituted], crate::EmitLimits::fixture())
                .expect_err("a substituted definition identity cannot produce a package");
            assert!(
                matches!(
                    &refusal,
                    EmitRefusal::InvalidTemporalClockValue { span: at, field, .. }
                        if *at == span && *field == "definition"
                ),
                "{refusal:?}"
            );
            assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
            assert_eq!(refusal.cause(), Some("invalid-value"));
        }
    }
}

/// FR-050-AC-2 / TC-1308: the emitter canonicalizes temporal binding rows by
/// structural declaration identity even when caller selections arrive in a
/// different order.
#[trace("TC-1308", "FR-050-AC-2", "FR-513-AC-9")]
#[test]
fn temporal_clock_bindings_follow_node_reference_order() {


    let source = unit(
        EVENT,
        &format!(
            "{} {}",
            declared("Alpha", "eventually[0,1] holds(c.versionNumber = 2)"),
            declared("Zeta", "eventually[0,1] holds(c.versionNumber = 3)")
        ),
    );
    let (graph, owner) = prepared_graph(
        &source,
        EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("source preparation");
    let mut selections: Vec<_> = clauses_of(&graph)
        .iter()
        .map(|temporal| {
            (
                node_id(temporal.identity()),
                crate::emit::temporal_clock_selection(
                    graph.source().clone(),
                    crate::emit::tests::temporal_span(&graph, temporal),
                    fixture_clock(temporal.clause().profile()).expect("event profile selection"),
                ),
            )
        })
        .collect();
    assert_eq!(selections.len(), 2);
    selections.sort_by(|left, right| left.0.cmp(&right.0));
    let reversed: Vec<_> = selections
        .into_iter()
        .rev()
        .map(|(_, selection)| selection)
        .collect();
    let package =
        crate::link_prepared(graph, owner).expect("the original source owner links");
    let emission = emit_selected(&package, &reversed, crate::EmitLimits::fixture())
        .expect("selection order is independent of emitted binding order");
    let wire = wire(&emission);
    let bytes = emission.package().bytes();
    let read = read_v2(bytes, library(), V2ReadLimits::fixture(), &evidence(&wire));
    let Read::Verified { admitted, .. } = read else {
        panic!("the canonical binding order is admitted: {read:?}");
    };
    let bindings = admitted.temporal_bindings().expect("event-position rows");
    assert!(bindings.windows(2).all(|pair| {
        (&pair[0].declaration, pair[0].occurrence) <= (&pair[1].declaration, pair[1].occurrence)
    }));
}

/// FR-050-AC-3 / TC-1308: the producer refuses malformed or out-of-range
/// clock names and typed clock fields before it returns an emitted package.
#[trace("TC-1308", "FR-050-AC-3", "FR-513-AC-9")]
#[test]
fn malformed_temporal_clock_values_refuse_emission_at_the_field() {
    use crate::emit::{EmitRefusal, TemporalClockSelection};
    use filament_contract_model::{ClockConfiguration as C, ClockExactNumber as N};

    fn selection(graph: &SourceCheckedGraph, clock: C) -> TemporalClockSelection {
        let temporal = &clauses_of(graph)[0];
        crate::emit::temporal_clock_selection(
            graph.source().clone(),
            crate::emit::tests::temporal_span(graph, temporal),
            clock,
        )
    }

    fn refuses_field(package: &CheckedPackage, selected: &TemporalClockSelection, field: &str) {
        let refusal = emit_selected(
            package,
            std::slice::from_ref(selected),
            crate::EmitLimits::fixture(),
        )
        .expect_err("an invalid clock value cannot produce a package");
        assert!(matches!(
            &refusal,
            EmitRefusal::InvalidTemporalClockValue { field: actual, .. } if *actual == field
        ));
        assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
        assert_eq!(refusal.cause(), Some("invalid-value"));
    }

    let (event_graph, event_owner) = prepared_graph(
        &unit(
            EVENT,
            &declared("Bound", "eventually[0,1] holds(c.versionNumber = 2)"),
        ),
        EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("source preparation");
    let event_selection = selection(
        &event_graph,
        C::EventPosition {
            sequence_authority: "valid-authority".into(),
        },
    );
    let event_package =
        crate::link_prepared(event_graph, event_owner).expect("source owner links");
    for authority in [
        String::new(),
        "a".repeat(filament_semantic_value::selection::MAX_SELECTION_IDENTITY_BYTES + 1),
    ] {
        let mut selected = event_selection.clone();
        selected.clock = C::EventPosition {
            sequence_authority: authority.into(),
        };
        refuses_field(&event_package, &selected, "sequence_authority");
    }

    let (fixed_graph, fixed_owner) = prepared_graph(
        &unit(
            "filament.temporal.fixed-sample.false-extension/v1",
            &declared("Bound", "eventually[0,5] holds(c.versionNumber = 2)"),
        ),
        EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("source preparation");
    let fixed = |epoch: N, period: N, unit: String| C::FixedSample {
        epoch,
        period,
        unit: unit.into(),
    };
    let integer = |decimal: &str| N::Integer {
        decimal: decimal.into(),
    };
    let rational = |numerator: &str, denominator: &str| N::Rational {
        numerator: numerator.into(),
        denominator: denominator.into(),
    };
    let fixed_selection = selection(
        &fixed_graph,
        fixed(integer("0"), rational("1", "10"), "test-ms".into()),
    );
    let fixed_package =
        crate::link_prepared(fixed_graph, fixed_owner).expect("source owner links");
    for (clock, field) in [
        (
            fixed(rational("2", "2"), rational("1", "10"), "test-ms".into()),
            "epoch",
        ),
        (
            fixed(integer("0"), integer("0"), "test-ms".into()),
            "period",
        ),
        (
            fixed(integer("0"), integer("-1"), "test-ms".into()),
            "period",
        ),
        (
            fixed(integer("0"), rational("2", "2"), "test-ms".into()),
            "period",
        ),
        (
            fixed(
                integer("0"),
                integer("9223372036854775808"),
                "test-ms".into(),
            ),
            "period",
        ),
        (
            fixed(integer("0"), rational("1", "10"), String::new()),
            "unit",
        ),
        (
            fixed(
                integer("0"),
                rational("1", "10"),
                "u".repeat(filament_semantic_value::selection::MAX_SELECTION_IDENTITY_BYTES + 1),
            ),
            "unit",
        ),
    ] {
        let mut selected = fixed_selection.clone();
        selected.clock = clock;
        refuses_field(&fixed_package, &selected, field);
    }

    let (timestamp_graph, timestamp_owner) = prepared_graph(
        &unit(
            "filament.temporal.timestamped-event.finite-window/v1",
            &declared("Bound", "always[1,9] holds(c.versionNumber >= 1)"),
        ),
        EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("source preparation");
    let timestamp_selection = selection(
        &timestamp_graph,
        C::TimestampedEvent {
            timestamp_unit: "test-rfc3339".into(),
        },
    );
    let timestamp_package = crate::link_prepared(timestamp_graph, timestamp_owner)
        .expect("source owner links");
    for timestamp_unit in [
        String::new(),
        "t".repeat(filament_semantic_value::selection::MAX_SELECTION_IDENTITY_BYTES + 1),
    ] {
        let mut selected = timestamp_selection.clone();
        selected.clock = C::TimestampedEvent {
            timestamp_unit: timestamp_unit.into(),
        };
        refuses_field(&timestamp_package, &selected, "timestamp_unit");
    }

    for clock_name in [
        String::new(),
        "c".repeat(filament_semantic_value::selection::MAX_SELECTION_IDENTITY_BYTES + 1),
    ] {
        let text = unit(
            EVENT,
            &declared("Bound", "eventually[0,1] holds(c.versionNumber = 2)"),
        )
        // A model subject's clock is `model-steps` or `model-time` at S3
        // (FR-233-AC-4), so the out-of-range role is written over a trace
        // subject, whose role S3 records as written (FR-610).
        .replace(
            "over (c: Config::ConfigVersion) clock \"model-steps\"",
            &format!("over (c: Rec) clock \"{clock_name}\""),
        )
        .replace(
            "temporal Bound",
            "record Rec { versionNumber: Int[0, 9]; }\ntemporal Bound",
        );
        let (graph, owner) =
            prepared_graph(&text, EmitLimits::fixture(), &filament_exact::Cancel::new())
                .expect("source preparation");
        let selected = selection(
            &graph,
            C::EventPosition {
                sequence_authority: "test-order-events".into(),
            },
        );
        let package = crate::link_prepared(graph, owner).expect("source owner links");
        refuses_field(&package, &selected, "clock_name");
    }
}

/// The I2 evidence for a ConfigVersion package: its required features and
/// the domain package document.
pub(super) fn evidence(wire: &Value) -> CheckedPackageEvidence {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document()), document().to_vec())
        .expect("a fresh evidence key");
    evidence
}

/// FSL's I2 read of the wire `bytes`.
fn read_bytes(bytes: &[u8], wire: &Value) -> Read {
    read_v2(bytes, library(), V2ReadLimits::fixture(), &evidence(wire))
}

/// FSL's full I2 read of `compiled`, and IR's admitted package.
pub(super) fn admit(
    compiled: &Compiled,
) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
    let read = crate::read::read_checked_package_v2(
        compiled.emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence(&compiled.wire),
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure:?}"));
    read.into_value().admitted
}

/// The wire node with structural id `key`.
pub(super) fn node_with<'w>(wire: &'w Value, key: &Value) -> &'w Value {
    nodes(wire)
        .iter()
        .find(|node| &node["node_id"] == key)
        .unwrap_or_else(|| panic!("a node {key}"))
}

/// The target of the `reference` term `term`.
pub(super) fn target(term: &Value) -> &Value {
    assert_eq!(term["term"], "reference", "{term}");
    &term["target"]
}

pub(super) fn node_key(wire: &Value, value: &Value) -> NodeKey {
    crate::wire_id::WireGraph::of_package_value(wire)
        .unwrap()
        .key_of_value(value)
        .expect("a structural node key")
}

/// The one `temporal`/`temporal_clause` node of `wire`.
pub(super) fn clause_node(wire: &Value) -> &Value {
    only_node(wire, "temporal_clause")
}

/// The formula node the clause node's formula argument references.
pub(super) fn formula_root<'w>(wire: &'w Value, clause: &Value) -> &'w Value {
    node_with(wire, target(&clause["body"]["arguments"][5]))
}

/// The formula node the `index`-th argument of `formula` references.
fn operand<'w>(wire: &'w Value, formula: &Value, index: usize) -> &'w Value {
    node_with(wire, target(&formula["body"]["arguments"][index]))
}

/// The fairness nodes the clause node's fairness argument references.
fn fairness<'w>(wire: &'w Value, clause: &Value) -> Vec<&'w Value> {
    clause["body"]["arguments"][4]["members"]
        .as_array()
        .expect("a fairness aggregate")
        .iter()
        .map(|member| node_with(wire, target(member)))
        .collect()
}

/// FR-337-AC-1: ADR-018 §6's `ReachesTwo` emits as a
/// `temporal`/`temporal_clause` node whose body is the
/// `filament.op.temporal.clause` application FR-370 states, and FSL's I2 read
/// admits it.
#[trace("TC-524", "FR-337-AC-1")]
#[test]
fn reaches_two_emits_as_a_v2_temporal_clause_node_the_i2_read_admits() {
    let compiled = compile(&unit(
        INFINITE,
        &reaches_two("fair weak each Config::ConfigVersion::attemptUpdate;\n"),
    ));
    let wire = &compiled.wire;
    let clause = clause_node(wire);
    assert_eq!(clause["node_tag"], "temporal");
    let body = &clause["body"];
    assert_eq!(body["term"], "application");
    assert_eq!(body["operator"], "temporal");
    assert_eq!(body["operation"]["identity"], "filament.op.temporal.clause");
    assert_eq!(
        body["operation"]["laws"],
        json!([{"role": "temporal_profile", "definition": {
            "authority": "agent-ix", "identity": INFINITE}}])
    );
    assert_eq!(body["operation"]["member"], Value::Null);
    // The lock selects the same profile under the same role.
    assert!(wire["lock"]["profile_selections"]
        .as_array()
        .unwrap()
        .contains(&json!({"role": "temporal_profile", "definition": {
            "authority": "agent-ix", "identity": INFINITE}})));
    let arguments = body["arguments"].as_array().expect("arguments");
    assert_eq!(arguments.len(), 6);
    // over: a reference to `c`'s parameter node.
    let over = node_with(wire, target(&arguments[0]));
    assert_eq!(over["node_tag"], "value");
    assert_eq!(over["semantic_form"], "parameter");
    assert_eq!(over["body"]["members"][0]["value"]["value"], "c");
    // clock, activation, captures.
    assert_eq!(arguments[1]["value"], "model-steps");
    assert_eq!(arguments[1]["value_kind"], "text");
    assert_eq!(arguments[2]["term"], "aggregate");
    assert_eq!(arguments[2]["members"][0]["name"], "kind");
    assert_eq!(arguments[2]["members"][0]["value"]["value"], "origin");
    assert_eq!(arguments[2]["members"].as_array().unwrap().len(), 1);
    assert_eq!(arguments[3], json!({"term": "aggregate", "members": []}));
    // fairness: one `fair` application, `weak`, `each`, `attemptUpdate`.
    let [fair] = fairness(wire, clause)[..] else {
        panic!("one fairness node");
    };
    assert_eq!(fair["semantic_form"], "fairness");
    assert_eq!(fair["body"]["operator"], "temporal_fairness");
    assert_eq!(
        fair["body"]["operation"]["identity"],
        "filament.op.temporal.fair"
    );
    let member = &fair["body"]["operation"]["member"];
    assert_eq!(member["kind"], "fairness");
    assert_eq!(member["fairness_kind"], "weak");
    assert_eq!(member["granularity"], "each");
    assert_eq!(member["target"]["kind"], "operation");
    assert_eq!(member["target"]["name"], "attemptUpdate");
    let declaring = node_with(wire, &member["target"]["declaration"]);
    assert_eq!(declaring["node_tag"], "model");
    assert_eq!(declaring["semantic_form"], "object_type");
    // formula: always(eventually(holds(...))), each interval `null`.
    let always = formula_root(wire, clause);
    let eventually = operand(wire, always, 0);
    let holds = operand(wire, eventually, 0);
    for (node, identity) in [
        (always, "filament.op.temporal.always"),
        (eventually, "filament.op.temporal.eventually"),
    ] {
        assert_eq!(node["semantic_form"], "formula");
        assert_eq!(node["body"]["operator"], "temporal_formula");
        assert_eq!(node["body"]["operation"]["identity"], identity);
        assert_eq!(
            node["body"]["operation"]["member"],
            json!({"kind": "temporal_interval", "interval": null})
        );
    }
    assert_eq!(
        holds["body"]["operation"]["identity"],
        "filament.op.temporal.holds"
    );
    assert_eq!(holds["body"]["operation"]["member"], Value::Null);
    let condition = node_with(wire, target(&holds["body"]["arguments"][0]));
    assert_eq!(condition["node_tag"], "expression");
    // Every node of the clause is typed Boolean and every clause occurrence
    // is a `claim`.
    let boolean = &clause["semantic_type"];
    for node in [always, eventually, holds, fair] {
        assert_eq!(&node["semantic_type"], boolean);
        assert_eq!(node["occurrences"][0]["role"], "expression");
    }
    assert_eq!(body["result_type"], *boolean);
    assert_eq!(
        clause["occurrences"],
        json!([{"role": "claim", "ordinal": 0}])
    );
    // FSL's I2 read admits the package by its selected library name.
    let Read::Verified { .. } = read_bytes(compiled.emission.package().bytes(), wire) else {
        panic!("the I2 read admits the clause");
    };
}

/// The emitted clause node of `ReachesTwo` with `body`.
fn identity_with(profile: &str, body: &str) -> (Compiled, Value) {
    let compiled = compile(&unit(profile, &declared("ReachesTwo", body)));
    let key = clause_node(&compiled.wire)["node_id"].clone();
    (compiled, key)
}

/// FR-337-AC-2: implicit `whole` and explicit `whole` emit equal fairness
/// applications; `each` and bounded `eventually` emit their distinct members.
#[trace("TC-524", "FR-337-AC-2")]
#[test]
fn the_resolved_fairness_set_and_the_intervals_decide_the_node_key() {
    let fair = |granularity: &str| {
        format!("fair weak {granularity}Config::ConfigVersion::attemptUpdate;\n{EVENTUALLY_TWO}")
    };
    let (unmarked, unmarked_key) = identity_with(INFINITE, &fair(""));
    let (whole, whole_key) = identity_with(INFINITE, &fair("whole "));
    let (each, _) = identity_with(INFINITE, &fair("each "));
    let [unmarked_fair] = fairness(&unmarked.wire, clause_node(&unmarked.wire))[..] else {
        panic!("one fairness node");
    };
    let [whole_fair] = fairness(&whole.wire, clause_node(&whole.wire))[..] else {
        panic!("one fairness node");
    };
    assert_eq!(jcs(&unmarked_fair["body"]), jcs(&whole_fair["body"]));
    assert_eq!(unmarked_fair["node_id"], whole_fair["node_id"]);
    assert_eq!(unmarked_key, whole_key);
    let [each_fair] = fairness(&each.wire, clause_node(&each.wire))[..] else {
        panic!("one fairness node");
    };
    assert_eq!(
        each_fair["body"]["operation"]["member"]["granularity"],
        "each"
    );

    let bounded = "fair weak Config::ConfigVersion::attemptUpdate;\n\
         always eventually[0,5] holds(c.versionNumber = 2)";
    let (interval, _) = identity_with(INFINITE, bounded);
    // The root is `always`; the interval belongs to the `eventually` it holds.
    let always = formula_root(&interval.wire, clause_node(&interval.wire));
    let eventually = operand(&interval.wire, always, 0);
    assert_eq!(
        eventually["body"]["operation"]["member"]["interval"],
        json!({"lower": "0", "upper": "5"})
    );
}

/// The `temporal_interval` member of the formula root of `wire`'s clause.
fn root_interval(wire: &Value) -> Value {
    formula_root(wire, clause_node(wire))["body"]["operation"]["member"].clone()
}

/// TC-524 step 3: under event-position false-extension `eventually[0,5]`
/// emits `filament.op.temporal.eventually` with `{lower: "0", upper: "5"}` and
/// an empty fairness argument; `once[1,1]`, the encoding FR-337 gives
/// strong previous, emits `filament.op.temporal.once` with `{lower: "1",
/// upper: "1"}`; under infinite-trace `eventually[3,*]` emits `{lower: "3",
/// upper: null}`. Each package is admitted by FSL's I2 read.
#[trace("TC-524", "FR-337-AC-24")]
#[test]
fn each_interval_form_emits_its_temporal_interval_member() {
    let cases = [
        (
            EVENT,
            "eventually[0,5] holds(c.versionNumber = 2)",
            "filament.op.temporal.eventually",
            json!({"lower": "0", "upper": "5"}),
        ),
        (
            "filament.temporal.timestamped-event.finite-window/v1",
            "eventually[0,5] holds(c.versionNumber = 2)",
            "filament.op.temporal.eventually",
            json!({"lower": "0", "upper": "5"}),
        ),
        (
            EVENT,
            "once[1,1] holds(c.versionNumber = 2)",
            "filament.op.temporal.once",
            json!({"lower": "1", "upper": "1"}),
        ),
        (
            INFINITE,
            "eventually[3,*] holds(c.versionNumber = 2)",
            "filament.op.temporal.eventually",
            json!({"lower": "3", "upper": null}),
        ),
    ];
    for (profile, body, identity, interval) in cases {
        let (compiled, _) = identity_with(profile, body);
        let wire = &compiled.wire;
        let clause = clause_node(wire);
        assert_eq!(
            formula_root(wire, clause)["body"]["operation"]["identity"],
            identity,
            "{body}"
        );
        assert_eq!(
            root_interval(wire),
            json!({"kind": "temporal_interval", "interval": interval}),
            "{body}"
        );
        assert_eq!(
            clause["body"]["arguments"][4],
            json!({"term": "aggregate", "members": []}),
            "{body}"
        );
        assert!(
            matches!(
                read_bytes(compiled.emission.package().bytes(), wire),
                Read::Verified { .. }
            ),
            "{body}: the I2 read admits it"
        );
    }
}

/// `compiled`'s wire with one structurally keyed node edited by `edit`.
fn edited(compiled: &Compiled, key: &Value, edit: impl FnOnce(&mut Value)) -> Value {
    let mut envelope = compiled.wire.clone();
    let node = envelope["semantic_graph"]["nodes"]
        .as_array_mut()
        .expect("nodes")
        .iter_mut()
        .find(|node| &node["node_id"] == key)
        .expect("the edited node");
    edit(node);
    envelope
}

/// FSL's I2 read of `envelope`, expected to refuse in IR's reader.
fn ir_refusal(
    compiled: &Compiled,
    envelope: &Value,
) -> filament_contract_model::CheckedPackageRefusal {
    match read_bytes(&jcs(envelope), &compiled.wire) {
        Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) => *refusal,
        other => panic!("an IR refusal, not {other:?}"),
    }
}

/// The JSON pointer IR reported, as text.
fn path(refusal: &filament_contract_model::CheckedPackageRefusal) -> String {
    refusal.loci[0]
        .path
        .as_ref()
        .map(|pointer| pointer.as_str().to_owned())
        .unwrap_or_default()
}

/// The position in `envelope`'s graph of the node keyed `key`.
fn position(envelope: &Value, key: &Value) -> usize {
    nodes(envelope)
        .iter()
        .position(|node| &node["node_id"] == key)
        .expect("the node is in the graph")
}

/// FR-337-AC-4: fed to FSL's I2 read, AC-1's node with its arguments
/// reordered fails the schema; a `null` interval under a bounded profile
/// refuses `invalid_package`/`operation-member-mismatch` at the formula
/// node; a fairness member naming an absent operation refuses
/// `missing_declaration`/`missing-name` at the target's name; and a
/// reference to a `temporal`/`fairness` node inside the formula refuses
/// `ill_typed`/`operator-ineligible` at the referencing node.
#[trace("TC-524", "FR-337-AC-4")]
#[test]
fn the_i2_read_refuses_each_fr370_defect_at_its_locus() {
    use filament_contract_model::CheckedPackageRefusalCause as Cause;
    let compiled = compile(&unit(
        INFINITE,
        &reaches_two("fair weak each Config::ConfigVersion::attemptUpdate;\n"),
    ));
    let wire = &compiled.wire;
    let clause = clause_node(wire);
    let clause_key = clause["node_id"].clone();

    // Arguments reordered: over and clock swapped. The read refuses at the
    // first misplaced argument. FR-370 calls this a schema failure; IR's
    // reader, at the revision this workspace locks, reports it from the
    // operation catalog's operand check as `ill_typed`/`operator-ineligible`
    // at the same argument, so only the refusal and its locus are pinned.
    let envelope = edited(&compiled, &clause_key, |node| {
        node["body"]["arguments"]
            .as_array_mut()
            .expect("arguments")
            .swap(0, 1);
    });
    let refusal = ir_refusal(&compiled, &envelope);
    let clause_at = position(&envelope, &clause_key);
    assert_eq!(
        path(&refusal),
        format!("/semantic_graph/nodes/{clause_at}/body/arguments/0"),
        "{refusal:?}"
    );

    // A fairness member naming an operation `ConfigVersion` does not have.
    let [fair] = fairness(wire, clause)[..] else {
        panic!("one fairness node");
    };
    let fair_key = fair["node_id"].clone();
    let envelope = edited(&compiled, &fair_key, |node| {
        node["body"]["operation"]["member"]["target"]["name"] = json!("Absent");
    });
    let refusal = ir_refusal(&compiled, &envelope);
    assert_eq!(
        (refusal.code, refusal.cause),
        (
            CheckedPackageRefusalCode::MissingDeclaration,
            Some(Cause::MissingName)
        ),
        "{refusal:?}"
    );
    let fair_at = position(&envelope, &fair_key);
    assert_eq!(
        path(&refusal),
        format!("/semantic_graph/nodes/{fair_at}/body/operation/member/target/name")
    );

    // A reference to the fairness node as `eventually`'s operand.
    let always = formula_root(wire, clause);
    let eventually = operand(wire, always, 0);
    let eventually_key = eventually["node_id"].clone();
    let envelope = edited(&compiled, &eventually_key, |node| {
        node["body"]["arguments"][0]["target"] = fair_key.clone();
        node["dependencies"] = json!([fair["node_id"]]);
    });
    let refusal = ir_refusal(&compiled, &envelope);
    assert_eq!(
        (refusal.code, refusal.cause),
        (
            CheckedPackageRefusalCode::IllTyped,
            Some(Cause::OperatorIneligible)
        ),
        "{refusal:?}"
    );
    let eventually_at = position(&envelope, &eventually_key);
    assert_eq!(
        path(&refusal),
        format!("/semantic_graph/nodes/{eventually_at}")
    );

    // A `null` interval under a bounded profile.
    let bounded = compile(&unit(
        EVENT,
        &declared("Bounded", "eventually[0,5] holds(c.versionNumber = 2)"),
    ));
    let root = formula_root(&bounded.wire, clause_node(&bounded.wire));
    let root_key = root["node_id"].clone();
    let envelope = edited(&bounded, &root_key, |node| {
        node["body"]["operation"]["member"]["interval"] = Value::Null;
    });
    let refusal = ir_refusal(&bounded, &envelope);
    assert_eq!(
        (refusal.code, refusal.cause),
        (
            CheckedPackageRefusalCode::InvalidPackage,
            Some(Cause::OperationMemberMismatch)
        ),
        "{refusal:?}"
    );
    let root_at = position(&envelope, &root_key);
    assert_eq!(
        path(&refusal),
        format!("/semantic_graph/nodes/{root_at}/body")
    );
}

/// FR-337-AC-24 (TC-524), the I2 reader half: a clause node selecting the
/// finite-window profile whose interval member is mutated is refused
/// `invalid_package`/`operation-member-mismatch` (FR-370-AC-3). An open
/// `temporal_interval` with `upper: null` is refused at the application's
/// `/body`; a `timed_interval` member, a member kind the node does not admit
/// there, is refused at `/body/operation/member`.
#[trace("TC-524", "FR-337-AC-24")]
#[test]
fn the_i2_reader_refuses_a_finite_window_interval_it_does_not_admit() {
    use filament_contract_model::CheckedPackageRefusalCause as Cause;
    let compiled = compile(&unit(
        "filament.temporal.timestamped-event.finite-window/v1",
        &declared("Bounded", "eventually[0,5] holds(c.versionNumber = 2)"),
    ));
    let root = formula_root(&compiled.wire, clause_node(&compiled.wire));
    let root_key = root["node_id"].clone();
    let timed = json!({
        "kind": "timed_interval",
        "interval": {
            "lower": {"numerator": "0", "denominator": "1"},
            "upper": {"numerator": "5", "denominator": "1"},
            "lower_end": "open",
            "upper_end": "closed",
        },
    });
    let open_upper = json!({
        "kind": "temporal_interval",
        "interval": {"lower": "0", "upper": null},
    });
    for (member, suffix) in [(open_upper, "/body"), (timed, "/body/operation/member")] {
        let envelope = edited(&compiled, &root_key, |node| {
            node["body"]["operation"]["member"] = member.clone();
        });
        let refusal = ir_refusal(&compiled, &envelope);
        assert_eq!(
            (refusal.code, refusal.cause),
            (
                CheckedPackageRefusalCode::InvalidPackage,
                Some(Cause::OperationMemberMismatch)
            ),
            "{member}: {refusal:?}"
        );
        let root_at = position(&envelope, &root_key);
        assert_eq!(
            path(&refusal),
            format!("/semantic_graph/nodes/{root_at}{suffix}"),
            "{member}"
        );
    }
}

/// FR-337-AC-5 (TC-1079 steps 1 and 2): for ADR-018 §6's `ReachesTwo` the
/// I2 lookup returns the triple `[node, "claim", ordinal]`, `node` the
/// emitted clause node, and the `over` node `c`'s parameter node; the
/// triple resolves to the same clause in the recompiled package.
#[trace("TC-1079", "FR-337-AC-5")]
#[test]
fn the_i2_lookup_returns_the_clause_triple_and_its_over_node() {
    let text = unit(
        INFINITE,
        &reaches_two("fair weak each Config::ConfigVersion::attemptUpdate;\n"),
    );
    let compiled = compile(&text);
    let [checked] = compiled.clauses.as_slice() else {
        panic!("one emitted clause");
    };
    let clause = clause_node(&compiled.wire);
    assert_eq!(
        node_key(&compiled.wire, &clause["node_id"]),
        checked.identity().clone()
    );
    let over = node_with(&compiled.wire, target(&clause["body"]["arguments"][0]));
    assert_eq!(
        node_key(&compiled.wire, &over["node_id"]),
        checked.over().clone()
    );

    let admitted = admit(&compiled);
    let [root] = clause_roots(&admitted)
        .expect("the roots read")
        .try_into()
        .unwrap_or_else(|roots: Vec<ClauseRoot>| panic!("one root: {roots:?}"));
    let triple = root.occurrence().clone();
    assert_eq!(triple.node(), checked.identity());
    assert_eq!(triple.origin().role().as_str(), "claim");
    assert_eq!(triple.origin(), checked.claim());
    assert_eq!(root.over(), Some(checked.over()));

    let recompiled = admit(&compile(&text));
    assert_eq!(resolve_clause_root(&recompiled, &triple), Ok(root));
}

/// FR-337-AC-5 (TC-1079 step 3): two structurally identical clause
/// declarations share one node; the I2 lookup returns two triples with
/// distinct ordinals, each the `claim` occurrence of its own declaration
/// and each resolving.
#[trace("TC-1079", "FR-337-AC-5")]
#[test]
fn identical_declarations_share_one_node_and_keep_their_own_triples() {
    let body = format!("fair weak each Config::ConfigVersion::attemptUpdate;\n{EVENTUALLY_TWO}");
    let compiled = compile(&unit(
        INFINITE,
        &format!(
            "{}\n{}",
            declared("ReachesTwo", &body),
            declared("ReachesTwoAgain", &body)
        ),
    ));
    let [first, second] = compiled.clauses.as_slice() else {
        panic!("two emitted clauses");
    };
    assert_eq!(first.clause().name(), "ReachesTwo");
    assert_eq!(second.clause().name(), "ReachesTwoAgain");
    assert_eq!(first.identity(), second.identity());
    assert_ne!(first.claim(), second.claim());
    let clause = clause_node(&compiled.wire);
    assert_eq!(clause["occurrences"].as_array().map(Vec::len), Some(2));

    let admitted = admit(&compiled);
    let roots = clause_roots(&admitted).expect("the roots read");
    let triples: Vec<&OccurrenceKey> = roots.iter().map(ClauseRoot::occurrence).collect();
    let declared: Vec<OccurrenceKey> = [first, second]
        .iter()
        .map(|declaration| {
            OccurrenceKey::new(declaration.identity().clone(), declaration.claim().clone())
        })
        .collect();
    assert_eq!(triples, declared.iter().collect::<Vec<_>>());
    for (root, declaration) in roots.iter().zip([first, second]) {
        assert_eq!(
            resolve_clause_root(&admitted, root.occurrence()),
            Ok(root.clone())
        );
        assert_eq!(root.over(), Some(declaration.over()));
    }
}

/// FR-337-AC-5 (TC-1079 step 4): a triple with an unknown node, with a
/// non-temporal node, with role `invariant` and with another ordinal each
/// return `clause-root-unresolved` at that triple.
#[trace("TC-1079", "FR-337-AC-5")]
#[test]
fn a_foreign_clause_root_is_unresolved_at_its_triple() {
    let compiled = compile(&unit(INFINITE, &reaches_two("")));
    let [checked] = compiled.clauses.as_slice() else {
        panic!("one emitted clause");
    };
    let admitted = admit(&compiled);
    let node = checked.identity().clone();
    let ordinal = checked.claim().ordinal();
    let claim = |ordinal| Origin::new(Role::new("claim"), ordinal);
    let foreign = [
        OccurrenceKey::new(
            NodeKey::new("pkg", vec![PathSegment::Text("missing".into())], 0).unwrap(),
            claim(ordinal),
        ),
        OccurrenceKey::new(checked.over().clone(), claim(0)),
        OccurrenceKey::new(node.clone(), Origin::new(Role::new("invariant"), ordinal)),
        OccurrenceKey::new(node, claim(ordinal + 1)),
    ];
    for triple in foreign {
        assert_eq!(
            resolve_clause_root(&admitted, &triple),
            Err(crate::read::ClauseRootUnresolved {
                root: triple.clone()
            }),
            "{triple}"
        );
    }
    assert_eq!(
        crate::read::ClauseRootUnresolved::TAG,
        "clause-root-unresolved"
    );
}

/// The checked graph of `unit`, with its one temporal clause and that
/// clause's `temporal-satisfaction` record.
fn record_of(
    unit: &str,
) -> (
    SourceCheckedGraph,
    filament_semantic_value::bound::DomainKey,
    fsl_semantics::family::Requirements,
) {
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let [checked] = clauses_of(&graph) else {
        panic!("one emitted clause");
    };
    let clause = filament_semantic_value::bound::DomainKey::Node {
        node: checked.identity().clone(),
        path: Vec::new(),
    };
    let key = OccurrenceKey::new(checked.identity().clone(), checked.claim().clone());
    let record = graph.requirements().get(&key).expect("the clause's record");
    let requirements = record.requirements().clone();
    (graph, clause, requirements)
}

/// FR-336-AC-1 through the real emission: the compiled `ReachesTwo`'s
/// `temporal-satisfaction` record is `Unbounded` with exactly the
/// population's domain and the formula's infinite-trace domain, no domain
/// of any universe; the unit's `bound` on `config_history` takes the
/// population out.
#[trace("TC-846", "FR-336-AC-1")]
#[test]
fn the_emitted_record_carries_the_population_domain_and_no_universe() {
    use fsl_foundation::bound::DomainKind;
    use fsl_semantics::family::ClaimExtent;

    let text = unit(INFINITE, &reaches_two(""));
    let (graph, clause, requirements) = record_of(&text);
    let population = graph
        .population_domain(
            &filament_exact::Identifier::new("Config").expect("an identifier"),
            &filament_exact::Identifier::new("config_history").expect("an identifier"),
        )
        .expect("keyed")
        .expect("config_history resolves");
    assert_eq!(
        requirements.kind(),
        filament_checked::model::capability::Capability::TemporalSatisfaction
    );
    let ClaimExtent::Unbounded(domains) = requirements.extent() else {
        panic!("unbounded: {:?}", requirements.extent());
    };
    assert_eq!(domains.len(), 2);
    assert_eq!(domains.kind(&population), Some(DomainKind::Population));
    assert_eq!(domains.kind(&clause), Some(DomainKind::InfiniteTrace));

    let bounded = unit(
        INFINITE,
        &format!(
            "bound Cap on Config::config_history [3]\n{}",
            reaches_two("")
        ),
    );
    let (graph, _, requirements) = record_of(&bounded);
    let ClaimExtent::Unbounded(domains) = requirements.extent() else {
        panic!("the formula is infinite-trace");
    };
    assert_eq!(domains.len(), 1);
    let [checked] = clauses_of(&graph) else {
        panic!("one bounded temporal clause");
    };
    let Some([population]) = graph.temporal_clause_populations(checked.identity(), checked.claim())
    else {
        panic!("the exact temporal claim carries its population authority");
    };
    let (label, maximum, _) = population.bound.as_ref().expect("the authored population bound");
    assert_eq!((label.as_str(), *maximum), ("Cap", 3));
}

/// The body of the `Over` clause every activation test shares.
const BODY: &str = "always holds(c.versionNumber <= 1)";

/// `ONE` compiled `on each (q: Config::ConfigVersion)` under `suffix`.
fn each(binder: &str, suffix: &str) -> String {
    format!("on each ({binder}: Config::ConfigVersion){suffix}")
}

/// Whether `term` reaches `key` through graph references.
pub(super) fn reaches(wire: &Value, term: &Value, key: &Value) -> bool {
    match term {
        Value::Object(fields) => {
            if fields.get("term").and_then(Value::as_str) == Some("reference") {
                let target = target(term);
                return target == key || reaches(wire, &node_with(wire, target)["body"], key);
            }
            fields.values().any(|value| reaches(wire, value, key))
        }
        Value::Array(items) => items.iter().any(|item| reaches(wire, item, key)),
        _ => false,
    }
}

/// The member of `activation` named `name`.
fn member<'a>(activation: &'a Value, name: &str) -> Option<&'a Value> {
    activation["members"]
        .as_array()
        .expect("an activation aggregate")
        .iter()
        .find(|member| member["name"] == name)
}

/// The structural clause node key of `activation`.
fn key_of(activation: &str, body: &str) -> (Compiled, Value) {
    let compiled = compile(&unit(INFINITE, &declared_on("Each", activation, body)));
    let key = clause_node(&compiled.wire)["node_id"].clone();
    (compiled, key)
}

/// FR-337-AC-6 (TC-1265 steps 1 and 2): an `on each` clause emits with no
/// `NotEmitted` refusal; its activation binds `kind` `each`, `trigger` the
/// level-1 parameter node `q` typed as `over` is, and `guard` only when
/// written, the guard's read of `c` referencing the level-0 `over` node. The
/// guard-less, `when (true)`, guarded and `on origin` clauses have four
/// keys; the guard and the binder name each change the key, formatting does
/// not; the I2 read admits each package and returns its triple and `over`.
#[trace("TC-1265", "FR-337-AC-6")]
#[test]
fn an_on_each_clause_emits_its_trigger_and_guard() {
    let guarded = each("q", " when (c.versionNumber >= 3)");
    let (compiled, _) = key_of(&guarded, BODY);
    let wire = &compiled.wire;
    let clause = clause_node(wire);
    let arguments = clause["body"]["arguments"].as_array().expect("arguments");
    let over = node_with(wire, target(&arguments[0]));
    let activation = &arguments[2];
    assert_eq!(
        member(activation, "kind").unwrap()["value"]["value"],
        "each"
    );
    let trigger = node_with(
        wire,
        target(&member(activation, "trigger").unwrap()["value"]),
    );
    assert_eq!(trigger["node_tag"], "value");
    assert_eq!(trigger["semantic_form"], "parameter");
    assert_eq!(trigger["body"]["members"][0]["value"]["value"], "q");
    assert_eq!(trigger["body"]["members"][1]["value"]["value"], "1");
    assert_eq!(over["body"]["members"][1]["value"]["value"], "0");
    assert_eq!(trigger["semantic_type"], over["semantic_type"]);
    assert_ne!(trigger["node_id"], over["node_id"]);
    let over_key = &over["node_id"];
    let guard = &member(activation, "guard").expect("a guard")["value"];
    assert!(reaches(wire, guard, over_key), "the guard reads `c`");
    assert!(
        !reaches(wire, guard, &trigger["node_id"]),
        "the guard does not read `q`"
    );

    // The trigger node's `expression` occurrence and its type node's `type`
    // occurrence are located at the binder's name.
    let text = unit(INFINITE, &declared_on("Each", &guarded, BODY));
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    let declarations = assemble_with_models(text.as_bytes(), &packages).expect("assembles");
    let regions = declarations.regions();
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let at = u64::try_from(text.find("(q:").unwrap() + 1).unwrap();
    let located = |wire_key: &Value, role: &str| -> Vec<u64> {
        let sought = node_key(wire, wire_key);
        graph
            .occurrences()
            .filter(|(key, origin, _)| key == &sought && origin.role().as_str() == role)
            .map(|(_, _, location)| regions.region(location).expect("a region").start())
            .collect()
    };
    assert_eq!(located(&trigger["node_id"], "expression"), [at]);
    assert!(located(&over["semantic_type"], "type").contains(&at));

    let (none, _) = key_of(&each("q", ""), BODY);
    let (truth, _) = key_of(&each("q", " when (true)"), BODY);
    let (origin, _) = key_of("on origin", BODY);
    let [none_activation, truth_activation, origin_activation] = [&none, &truth, &origin]
        .map(|compiled| clause_node(&compiled.wire)["body"]["arguments"][2].clone());
    assert!(member(&none_activation, "trigger").is_some());
    assert!(member(&none_activation, "guard").is_none());
    assert!(member(&truth_activation, "guard").is_some());
    // `when (true)` lowers to the Boolean literal `true`, located at `true`.
    let truth_wire = &truth.wire;
    let truth_guard = node_with(
        truth_wire,
        target(&member(&truth_activation, "guard").unwrap()["value"]),
    );
    assert_eq!(truth_guard["body"]["term"], "literal");
    assert_eq!(truth_guard["body"]["value_kind"], "boolean");
    assert_eq!(truth_guard["body"]["value"], true);
    let truth_text = unit(
        INFINITE,
        &declared_on("Each", &each("q", " when (true)"), BODY),
    );
    let truth_packages = fsl_model_intake::package_input([document()]).unwrap();
    let truth_declarations =
        assemble_with_models(truth_text.as_bytes(), &truth_packages).expect("assembles");
    let truth_regions = truth_declarations.regions();
    let truth_graph = truth_declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let guard_key = node_key(truth_wire, &truth_guard["node_id"]);
    let guard_at: Vec<_> = truth_graph
        .occurrences()
        .filter(|(key, origin, _)| *key == guard_key && origin.role().as_str() == "expression")
        .map(|(_, _, location)| truth_regions.region(location).expect("a region").start())
        .collect();
    let literal_at = truth_text.find("when (true)").unwrap() + "when (".len();
    assert_eq!(guard_at, [u64::try_from(literal_at).unwrap()]);
    assert_eq!(
        origin_activation["members"].as_array().map(Vec::len),
        Some(1)
    );
    for compiled in [&compiled, &none, &truth, &origin] {
        let [checked] = compiled.clauses.as_slice() else {
            panic!("one emitted clause");
        };
        let admitted = admit(compiled);
        let [root] = clause_roots(&admitted)
            .expect("the roots read")
            .try_into()
            .unwrap_or_else(|roots: Vec<ClauseRoot>| panic!("one root: {roots:?}"));
        assert_eq!(root.occurrence().node(), checked.identity());
        assert_eq!(root.over(), Some(checked.over()));
    }
}

/// The code and tag of the one refusal of `activation` and `body`, and the
/// start offset of its region in the unit text.
fn refused_on(activation: &str, body: &str) -> (Code, Option<&'static str>, u64, String) {
    let text = unit(INFINITE, &declared_on("Each", activation, body));
    let (code, tag, start) = refused_in(&text);
    (code, tag, start, text)
}

/// The code and tag of the one refusal of the unit `text`, and the start
/// offset of its region.
fn refused_in(text: &str) -> (Code, Option<&'static str>, u64) {
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    let declarations = assemble_with_models(text.as_bytes(), &packages).expect("assembles");
    let regions = declarations.regions();
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the clause is refused");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    let start = regions.refusal_region(refusal).expect("a region").start();
    (refusal.cause.code(), refusal.cause.cause(), start)
}

/// FR-337-AC-7 (TC-1265 steps 3 and 4): S3 checks the guard as a `holds`
/// condition, reads of `q` resolve in the guard alone, the binder is typed as
/// `over` is and named otherwise.
#[trace("TC-1265", "FR-337-AC-7")]
#[test]
fn s3_checks_the_on_each_guard_and_binder() {
    // A guard reading `q` checks, and its read references the trigger node.
    let (compiled, _) = key_of(&each("q", " when (q.versionNumber = 1)"), BODY);
    let wire = &compiled.wire;
    let activation = &clause_node(wire)["body"]["arguments"][2];
    let trigger = target(&member(activation, "trigger").unwrap()["value"]);
    assert!(reaches(
        wire,
        &member(activation, "guard").unwrap()["value"],
        trigger
    ));

    // Each case: the activation, the body, the refusal's code and tag, and
    // the text it is located at with the index of that text's occurrence.
    let cases: [(String, &str, Code, &str, &str, usize); 6] = [
        (
            each("q", " when (c.versionNumber)"),
            BODY,
            Code::IllTyped,
            "non-boolean-root",
            "c.versionNumber)",
            0,
        ),
        (
            each("q", ""),
            "always holds(q.versionNumber <= 1)",
            Code::MissingDeclaration,
            "missing-name",
            "q.versionNumber",
            0,
        ),
        (
            each("q", " when (c.versionNumber = c.versionNumber + 1)"),
            BODY,
            Code::UndefinedExpression,
            "unproved-range",
            "c.versionNumber + 1",
            0,
        ),
        (
            "on each (q: Config::Absent)".to_owned(),
            BODY,
            Code::MissingDeclaration,
            "missing-name",
            "Config::Absent",
            0,
        ),
        (
            "on each (q: Integer)".to_owned(),
            BODY,
            Code::IllTyped,
            "type-mismatch",
            "Integer",
            0,
        ),
        (
            each("c", ""),
            BODY,
            Code::ConflictingDeclaration,
            "duplicate-declaration",
            "c:",
            1,
        ),
    ];
    for (activation, body, code, tag, at, nth) in cases {
        let (found, found_tag, start, text) = refused_on(&activation, body);
        assert_eq!((found, found_tag), (code, Some(tag)), "{activation}");
        let (offset, _) = text.match_indices(at).nth(nth).expect("the refused text");
        assert_eq!(start, u64::try_from(offset).unwrap(), "{activation}");
    }

    // In a unit that selects the complete value layer through a function, a
    // divisor the guard proves nonzero checks and one it does not is refused.
    let with_function = |condition: &str| {
        let activation = each("q", &format!(" when ({condition})"));
        unit(
            INFINITE,
            &format!(
                "function Noop using v(): Boolean pure {{ true }}\n{}",
                declared_on("Each", &activation, BODY)
            ),
        )
    };
    compile(&with_function(
        "c.versionNumber != 0 and 6 mod c.versionNumber = 0",
    ));
    let text = with_function("6 mod (2 - c.versionNumber) = 0");
    let (code, tag, start) = refused_in(&text);
    assert_eq!(
        (code, tag),
        (Code::UndefinedExpression, Some("unproved-nonzero"))
    );
    let offset = text.find("6 mod (2 - c.versionNumber)").unwrap();
    assert_eq!(start, u64::try_from(offset).unwrap());

    // A guard that is not Boolean and a `holds` condition that is not refuse
    // once, at the guard.
    let (code, tag, start, text) = refused_on(
        &each("q", " when (c.versionNumber)"),
        "always holds(c.versionNumber)",
    );
    assert_eq!((code, tag), (Code::IllTyped, Some("non-boolean-root")));
    assert_eq!(
        start,
        u64::try_from(text.find("c.versionNumber)").unwrap()).unwrap()
    );
}

/// The one refusal of `activation` and `body` and the unit text it refuses.
fn refusal_of(
    activation: &str,
    body: &str,
) -> (fsl_semantics::check::SemanticCheckRefusal, String) {
    let text = unit(INFINITE, &declared_on("Each", activation, body));
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    let refusals = assemble_with_models(text.as_bytes(), &packages)
        .expect("assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the clause is refused");
    let [refusal] = <[_; 1]>::try_from(refusals).unwrap_or_else(|refusals| {
        panic!("one refusal: {refusals:?}");
    });
    (refusal, text)
}

/// FR-337-AC-7: a binder that repeats the `over` parameter's name refuses
/// `duplicate-declaration` at the binder, and the cause's `first` is the
/// `over` parameter's name, so that both declarations are named.
#[trace("TC-1265", "FR-337-AC-7")]
#[test]
fn a_repeated_binder_name_refuses_naming_both_declarations() {
    use fsl_semantics::check::{CheckCause, TemporalCause};

    let (refusal, text) = refusal_of(&each("c", ""), BODY);
    let CheckCause::Temporal(cause) = &*refusal.cause else {
        panic!("a temporal refusal: {refusal:?}");
    };
    let TemporalCause::DuplicateTrigger { name, first, span } = cause.as_ref() else {
        panic!("a duplicate trigger: {cause:?}");
    };
    assert_eq!(name, "c");
    let over = text.find("(c:").unwrap() + 1;
    let binder = text.match_indices("c:").nth(1).unwrap().0;
    assert_eq!((first.start, first.end), (over, over + 1));
    assert_eq!((span.start, span.end), (binder, binder + 1));
}

/// FR-337-AC-7 "checked in source order": the activation binder is checked
/// before the captures, and the guard before the interval and the fairness
/// constraints, so the first defect in source order is the one refusal.
#[trace("TC-1265", "FR-337-AC-7")]
#[test]
fn the_activation_is_checked_before_the_captures_and_the_body() {
    let guard = " when (c.versionNumber)";
    let cases: [(String, &str, Code, &str, &str); 5] = [
        // The binder's type before an ill-typed capture.
        (
            "on each (q: Integer)".to_owned(),
            "capture n: Config::Absent = c.versionNumber; always holds(c.versionNumber <= 1)",
            Code::IllTyped,
            "type-mismatch",
            "Integer",
        ),
        // The binder's name before an ill-typed capture.
        (
            each("c", ""),
            "capture n: Config::Absent = c.versionNumber; always holds(c.versionNumber <= 1)",
            Code::ConflictingDeclaration,
            "duplicate-declaration",
            "c:",
        ),
        // The guard before an unresolved fairness operation.
        (
            each("q", guard),
            "fair weak each Config::ConfigVersion::nothing; always holds(c.versionNumber <= 1)",
            Code::IllTyped,
            "non-boolean-root",
            "c.versionNumber)",
        ),
        // The guard before an inverted interval.
        (
            each("q", guard),
            "always[3, 1] holds(c.versionNumber <= 1)",
            Code::IllTyped,
            "non-boolean-root",
            "c.versionNumber)",
        ),
        // The guard before an ill-typed `holds` condition.
        (
            each("q", guard),
            "always holds(c.versionNumber)",
            Code::IllTyped,
            "non-boolean-root",
            "c.versionNumber)",
        ),
    ];
    for (activation, body, code, tag, at) in cases {
        let (found, found_tag, start, text) = refused_on(&activation, body);
        assert_eq!((found, found_tag), (code, Some(tag)), "{activation} {body}");
        let nth = usize::from(at == "c:");
        let (offset, _) = text.match_indices(at).nth(nth).expect("the refused text");
        assert_eq!(start, u64::try_from(offset).unwrap(), "{activation} {body}");
    }
}

/// The captures of AC-8, as a clause body written with `holds` conditions
/// that read them.
const CAPTURES: &str = "capture n: Int[0, 1000] = c.versionNumber; \
    capture m: Int[0, 1000] = q.versionNumber; \
    always (holds(c.versionNumber >= n) and holds(m = n))";

/// The `Int[0, 1000]` captures `n` and `m` under `activation`, written
/// before `rest`.
fn captured(rest: &str) -> String {
    format!(
        "capture n: Int[0, 1000] = c.versionNumber; \
         capture m: Int[0, 1000] = q.versionNumber; {rest}"
    )
}

/// FR-337-AC-8 (TC-1267 steps 1 and 2): S3 types each capture like a `holds`
/// condition, keeps `n` then `m` with their slot counts, and a `holds`
/// condition counts the captures after `c` and `q`.
#[trace("TC-1267", "FR-337-AC-8")]
#[test]
fn s3_checks_and_keeps_each_capture() {
    for (activation, slots, holds) in [
        (each("q", " when (c.versionNumber >= 1)"), [2, 3], 4),
        (each("q", ""), [2, 3], 4),
        ("on origin".to_owned(), [1, 2], 3),
    ] {
        let text = unit(
            INFINITE,
            &declared_on(
                "Each",
                &activation,
                &captured("always (holds(c.versionNumber >= n) and holds(m = n))").replace(
                    "q.versionNumber",
                    if activation == "on origin" {
                        "c.versionNumber"
                    } else {
                        "q.versionNumber"
                    },
                ),
            ),
        );
        let compiled = compile(&text);
        let [node] = compiled.clauses.as_slice() else {
            panic!("one clause");
        };
        let names: Vec<_> = node
            .clause()
            .captures()
            .iter()
            .map(|(name, _)| name)
            .collect();
        assert_eq!(names, ["n", "m"], "{activation}");
        for (index, expected) in slots.into_iter().enumerate() {
            let (_, found) = node.captures().get(index).expect("a typed initializer");
            assert_eq!(*found, expected, "{activation} capture {index}");
        }
        assert!(node.captures().get(2).is_none());
        let counts: Vec<usize> = (0..node.clause().formula().nodes().len())
            .filter_map(|index| node.clause().formula().node_id(index))
            .filter_map(|atom| node.conditions().get(&atom.index()))
            .map(|(_, count)| *count)
            .collect();
        assert_eq!(counts, [holds, holds], "{activation}");
    }
}

/// FR-337-AC-8 (TC-1267 step 2): each defect refuses with its existing code
/// and tag at the stated text, and the first in the order activation,
/// captures, `holds` conditions is the one refusal.
#[trace("TC-1267", "FR-337-AC-8", "FR-524-AC-23")]
#[test]
fn s3_refuses_each_capture_defect_at_its_locus() {
    let tail = "always holds(c.versionNumber <= 1)";
    let guard = " when (c.versionNumber)";
    // The activation, the body, code and tag, the text the refusal is
    // located at and the index of that text's occurrence.
    let cases: [(String, String, Code, &str, &str, usize); 11] = [
        (
            each("q", ""),
            format!("capture b: Boolean = c.versionNumber; {tail}"),
            Code::IllTyped,
            "type-mismatch",
            "c.versionNumber;",
            0,
        ),
        (
            each("q", ""),
            format!("capture x: Config::Absent = c.versionNumber; {tail}"),
            Code::MissingDeclaration,
            "missing-name",
            "Config::Absent",
            0,
        ),
        (
            each("q", ""),
            format!("capture n: Int[0, 1000] = c.versionNumber + 1; {tail}"),
            Code::UndefinedExpression,
            "unproved-range",
            "c.versionNumber + 1",
            0,
        ),
        (
            each("q", ""),
            format!(
                "capture a: Int[0, 1000] = b; capture b: Int[0, 1000] = c.versionNumber; {tail}"
            ),
            Code::MissingDeclaration,
            "missing-name",
            "b;",
            0,
        ),
        (
            each("q", ""),
            format!("capture a: Int[0, 1000] = a; {tail}"),
            Code::MissingDeclaration,
            "missing-name",
            "a;",
            0,
        ),
        (
            each("q", " when (n = 1)"),
            format!("capture n: Int[0, 1000] = c.versionNumber; {tail}"),
            Code::MissingDeclaration,
            "missing-name",
            "n = 1",
            0,
        ),
        (
            each("q", ""),
            format!("capture c: Int[0, 1000] = 1; {tail}"),
            Code::ConflictingDeclaration,
            "duplicate-declaration",
            "c: Int",
            0,
        ),
        (
            each("q", ""),
            format!("capture q: Int[0, 1000] = 1; {tail}"),
            Code::ConflictingDeclaration,
            "duplicate-declaration",
            "q: Int",
            0,
        ),
        (
            each("q", ""),
            format!("capture n: Int[0, 1000] = 1; capture n: Int[0, 1000] = 2; {tail}"),
            Code::ConflictingDeclaration,
            "duplicate-declaration",
            "n: Int",
            1,
        ),
        (
            each("q", guard),
            format!("capture b: Boolean = c.versionNumber; {tail}"),
            Code::IllTyped,
            "non-boolean-root",
            "c.versionNumber)",
            0,
        ),
        (
            each("q", ""),
            "capture b: Boolean = c.versionNumber; always holds(c.versionNumber)".to_owned(),
            Code::IllTyped,
            "type-mismatch",
            "c.versionNumber;",
            0,
        ),
    ];
    for (activation, body, code, tag, at, nth) in cases {
        let (found, found_tag, start, text) = refused_on(&activation, &body);
        assert_eq!((found, found_tag), (code, Some(tag)), "{activation} {body}");
        let (offset, _) = text.match_indices(at).nth(nth).expect("the refused text");
        assert_eq!(start, u64::try_from(offset).unwrap(), "{activation} {body}");
    }
}

/// FR-337-AC-8: a capture that repeats an earlier declaration names both.
#[trace("TC-1267", "FR-337-AC-8")]
#[test]
fn a_repeated_capture_name_refuses_naming_both_declarations() {
    use fsl_semantics::check::{CheckCause, TemporalCause};

    let (refusal, text) = refusal_of(
        &each("q", ""),
        "capture n: Int[0, 1000] = 1; capture n: Int[0, 1000] = 2; always holds(true)",
    );
    let CheckCause::Temporal(cause) = &*refusal.cause else {
        panic!("a temporal refusal: {refusal:?}");
    };
    let TemporalCause::DuplicateCapture { name, first, span } = cause.as_ref() else {
        panic!("a duplicate capture: {cause:?}");
    };
    assert_eq!(name, "n");
    let mut names = text.match_indices("n: Int").map(|(at, _)| at);
    let (one, two) = (names.next().unwrap(), names.next().unwrap());
    assert_eq!((first.start, span.start), (one, two));
}

/// The node of `wire` that is a `value`/`parameter` named `name`.
pub(super) fn parameter_named<'w>(wire: &'w Value, name: &str) -> &'w Value {
    nodes(wire)
        .iter()
        .find(|node| {
            node["node_tag"] == "value"
                && node["semantic_form"] == "parameter"
                && node["body"]["members"][0]["value"]["value"] == name
        })
        .unwrap_or_else(|| panic!("a parameter named {name}"))
}

/// The captures aggregate of the clause node of `wire`.
fn captures_of(wire: &Value) -> &Value {
    &clause_node(wire)["body"]["arguments"][3]
}

/// FR-337-AC-9 (TC-1267 step 3): the captures aggregate binds each capture to
/// its initializer's term, each capture has its own parameter node at level
/// `1 + e + j` typed by its declared type, a `holds` read references the
/// node, the nodes are located at the capture names, and the I2 reader
/// returns the clause's `over` node.
#[trace("TC-1267", "FR-337-AC-9")]
#[test]
fn the_captures_aggregate_and_nodes_are_emitted() {
    let activation = each("q", " when (c.versionNumber >= 1)");
    let (compiled, _) = key_of(&activation, CAPTURES);
    let wire = &compiled.wire;
    let aggregate = captures_of(wire);
    let members = aggregate["members"].as_array().expect("an aggregate");
    let names: Vec<_> = members
        .iter()
        .map(|member| member["name"].clone())
        .collect();
    assert_eq!(names, ["n", "m"]);
    let over = parameter_named(wire, "c");
    let trigger = parameter_named(wire, "q");
    let n = parameter_named(wire, "n");
    let m = parameter_named(wire, "m");
    assert_eq!(n["body"]["members"][1]["value"]["value"], "2");
    assert_eq!(m["body"]["members"][1]["value"]["value"], "3");
    assert_eq!(n["semantic_type"], m["semantic_type"]);
    assert_ne!(n["semantic_type"], over["semantic_type"]);
    fn key(node: &Value) -> &Value {
        &node["node_id"]
    }
    assert!(reaches(wire, &members[0]["value"], key(over)));
    assert!(!reaches(wire, &members[0]["value"], key(trigger)));
    assert!(reaches(wire, &members[1]["value"], key(trigger)));
    let formula = formula_root(wire, clause_node(wire));
    assert!(reaches(wire, &formula["body"], key(n)), "a holds reads n");
    assert!(reaches(wire, &formula["body"], key(m)));

    // The capture node and its type node are located at the capture's name.
    let text = unit(INFINITE, &declared_on("Each", &activation, CAPTURES));
    let packages = fsl_model_intake::package_input([document()]).unwrap();
    let declarations = assemble_with_models(text.as_bytes(), &packages).expect("assembles");
    let regions = declarations.regions();
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let located = |wire_key: &Value, role: &str| -> Vec<u64> {
        let sought = node_key(wire, wire_key);
        graph
            .occurrences()
            .filter(|(key, origin, _)| key == &sought && origin.role().as_str() == role)
            .map(|(_, _, location)| regions.region(location).expect("a region").start())
            .collect()
    };
    let start = |needle: &str| u64::try_from(text.find(needle).unwrap()).unwrap();
    assert!(located(key(n), "expression").contains(&start("n: Int")));
    assert!(located(key(m), "expression").contains(&start("m: Int")));
    let at_types = located(&n["semantic_type"], "type");
    assert!(at_types.contains(&start("n: Int")) && at_types.contains(&start("m: Int")));

    // Under `on origin` the nodes are at levels 1 and 2, and a clause with no
    // capture binds the empty aggregate.
    let origin_body = CAPTURES.replace("q.versionNumber", "c.versionNumber");
    let (origin, _) = key_of("on origin", &origin_body);
    assert_eq!(
        parameter_named(&origin.wire, "n")["body"]["members"][1]["value"]["value"],
        "1"
    );
    assert_eq!(
        parameter_named(&origin.wire, "m")["body"]["members"][1]["value"]["value"],
        "2"
    );
    let (none, _) = key_of(&activation, BODY);
    assert_eq!(
        captures_of(&none.wire)["members"].as_array().map(Vec::len),
        Some(0)
    );

    // The I2 reader admits each package and returns the clause's triple and
    // `over` node, never a capture node.
    for compiled in [&compiled, &origin, &none] {
        let [checked] = compiled.clauses.as_slice() else {
            panic!("one emitted clause");
        };
        let admitted = admit(compiled);
        let [root] = clause_roots(&admitted)
            .expect("the roots read")
            .try_into()
            .unwrap_or_else(|roots: Vec<ClauseRoot>| panic!("one root: {roots:?}"));
        assert_eq!(root.occurrence().node(), checked.identity());
        assert_eq!(root.over(), Some(checked.over()));
    }
}

/// FR-337-AC-10 (TC-1267 step 4): the node a clause's `temporal-satisfaction`
/// record (the requirements set `requires temporal Due;` reads) holds is the
/// emitted clause node: its key is the clause key, it is the same each time
/// the clause is emitted, and it differs with and without the captures.
#[trace("TC-1267", "FR-337-AC-10")]
#[test]
fn the_requirement_node_is_the_clause_node_and_changes_with_the_captures() {
    use fsl_foundation::bound::DomainKind;
    use fsl_semantics::family::ClaimExtent;

    let activation = each("q", " when (c.versionNumber >= 1)");
    let requirement = |activation: &str, body: &str| {
        let text = unit(INFINITE, &declared_on("Each", activation, body));
        let (graph, clause, requirements) = record_of(&text);
        let ClaimExtent::Unbounded(domains) = requirements.extent() else {
            panic!("infinite-trace: {:?}", requirements.extent());
        };
        assert_eq!(domains.kind(&clause), Some(DomainKind::InfiniteTrace));
        // The record is keyed by the emitted clause's identity.
        let (compiled, key) = key_of(activation, body);
        let [checked] = clauses_of(&graph) else {
            panic!("one emitted clause");
        };
        assert_eq!(checked.identity(), compiled.clauses[0].identity());
        assert_eq!(*checked.identity(), node_key(&compiled.wire, &key));
        clause
    };
    let captured = requirement(&activation, CAPTURES);
    assert_eq!(captured, requirement(&activation, CAPTURES));
    requirement(&activation, BODY);
    for body in [CAPTURES, BODY] {
        requirement(
            "on origin",
            &body.replace("q.versionNumber", "c.versionNumber"),
        );
    }
}

/// FSpec FR-322 "Clause source unit" (AC-359): in a two-unit package whose
/// units both select the model, the clause row's `source_unit` is the unit
/// that declares the clause, whichever of the two it is, never the other
/// unit that selects the same model.
#[trace("FSpec-FR-322-AC-359")]
#[test]
fn a_clause_row_names_the_unit_that_declares_the_clause() {
    let clause = declared("Bound", "eventually[0,1] holds(true)");
    for declaring in ["a", "b"] {
        let text = |name: &str| unit(EVENT, if name == declaring { &clause } else { "" });
        let (a, b) = (text("a"), text("b"));
        let declarations = super::clock_places::assemble_units_with_models(
            &[("a", a.as_str()), ("b", b.as_str())],
            &[document()],
        )
        .expect("the units assemble");
        let mut owner =
            crate::UseEmissionBudget::new(EmitLimits::fixture(), &filament_exact::Cancel::new());
        let graph = owner
            .check_source(
                declarations,
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
                false,
            )
            .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
        let selections = clauses_of(&graph)
            .iter()
            .map(|temporal| {
                let location = graph
                    .checked()
                    .occurrences()
                    .resolve(&temporal.identity().clone(), temporal.claim())
                    .expect("the clause occurrence");
                let source = graph.region(location).expect("the region").source().clone();
                crate::emit::temporal_clock_selection(
                    source,
                    crate::emit::tests::temporal_span(&graph, temporal),
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: "test-events".into(),
                    },
                )
            })
            .collect::<Vec<_>>();
        let emission = emit_selected(
            &crate::link_prepared(graph, owner).expect("source owner links"),
            &selections,
            crate::EmitLimits::fixture(),
        )
        .expect("the package emits");
        let wire = wire(&emission);
        let sources = wire["lock"]["sources"].as_array().expect("lock sources");
        assert_eq!(sources.len(), 2, "{sources:?}");
        let declaring_source = sources
            .iter()
            .find(|source| source["identity"] == declaring)
            .unwrap_or_else(|| panic!("a lock source for unit {declaring}: {sources:?}"));
        let rows = wire["temporal_bindings"].as_array().expect("clause rows");
        assert_eq!(rows.len(), 1, "{rows:?}");
        assert_eq!(&rows[0]["source_unit"], declaring_source);
    }
}

/// FSpec "Formula intervals": an unbounded operator contributes no
/// interval operand, a bounded one holds its canonical text right after the
/// operator name.
#[test]
fn an_unbounded_operator_has_no_interval_operand_and_a_bounded_one_has_its_text() {
    let compiled = compile(&unit(INFINITE, &declared("Free", EVENTUALLY_TWO)));
    let paths = |wire: &Value| -> Vec<String> {
        nodes(wire)
            .iter()
            .filter(|node| node["node_tag"] == "temporal" && node["semantic_form"] == "formula")
            .map(|node| node["node_id"]["path"].to_string())
            .collect()
    };
    let free = paths(&compiled.wire);
    assert!(!free.is_empty());
    assert!(free.iter().all(|path| !path.contains("steps:")), "{free:?}");
    let bounded = compile(&unit(EVENT, &declared("Bound", "always[0,2] holds(true)")));
    let bounded = paths(&bounded.wire);
    assert!(
        bounded.iter().any(|path| path.contains("\"steps:0..2\"")),
        "{bounded:?}"
    );
}

fn assert_graph_only_identity_budget(source_text: &str, expected: &crate::EmissionGraph) {
    use fsl_foundation::Setting;
    #[derive(Default)]
    struct Spend {
        checkpoints: [(u64, u64); 2],
        seen: usize,
        cancel_on_producer: Option<filament_exact::Cancel>,
    }
    impl EmitProbe for Spend {
        fn event(&mut self, _: EmitProbeEvent<'_>) {}
        fn use_location_spend(&mut self, work: u64, storage: u64) {
            self.checkpoints[self.seen] = (work, storage);
            self.seen += 1;
            if let Some(cancel) = self.cancel_on_producer.take() {
                cancel.cancel(filament_exact::CancelCause::Deadline);
            }
        }
    }
    let cancel = filament_exact::Cancel::new();
    let run = |source: &str, limits, spend: &mut Spend, cancel: &filament_exact::Cancel| {
        let mut retained = AnalysisGraphCapture::default();
        let package = match prepared_package(source, limits, cancel) {
            Ok(package) => package,
            Err(refusal) => return (Err(refusal), retained, None),
        };
        let graph = package.checker_record();
        let result = {
            let mut original = crate::UseEmissionBudget::from_shared(Arc::clone(
                crate::test_support::source_use_owner_for_test(&package)
                    .expect("original owner"),
            ));
            emit_package_nodes(
                &package,
                |location| graph.region(location),
                |_| None,
                cancel,
                EmitPackagePlan {
                    decodes: &ir_decodes,
                    temporal_selections: &[],
                    limits,
                    accounting_policy: AccountingPolicy::V1,
                },
                false,
                Some(&mut retained),
                spend,
                Some(&mut original),
            )
        };
        (result, retained, Some(package))
    };
    let mut measured = Spend::default();
    let (result, retained, _) = run(source_text, EmitLimits::fixture(), &mut measured, &cancel);
    assert!(matches!(
        result,
        Err(EmitRefusal::MissingTemporalClockSelection { .. })
    ));
    assert_eq!(
        retained.graph.unwrap().graph().keys(),
        expected.graph().keys()
    );
    assert_eq!(measured.seen, 2);
    let (before, total) = (measured.checkpoints[0], measured.checkpoints[1]);
    assert!(before.0 > 0 && before.1 > 0);
    assert!(
        total.0 > before.0 && total.1 > before.1,
        "index work/storage adds to the same already-spent producer ledger"
    );
    let exact = EmitLimits::fixture().with_use_location_limits(total.0, total.1);
    let mut exact_spend = Spend::default();
    let (result, retained, _) = run(source_text, exact, &mut exact_spend, &cancel);
    assert!(matches!(
        result,
        Err(EmitRefusal::MissingTemporalClockSelection { .. })
    ));
    let actual = retained.graph.unwrap();
    assert_eq!(actual.graph().keys(), expected.graph().keys());
    assert_eq!(actual.unavailable(), expected.unavailable());
    assert_eq!(exact_spend.checkpoints[1], total);
    let delta = (total.0 - before.0, total.1 - before.1);
    for (setting, work, storage, bound) in [
        (
            Setting::EmitUseLocationWorkUnits,
            total.0 - 1,
            total.1,
            total.0 - 1,
        ),
        (
            Setting::EmitUseLocationStorage,
            total.0,
            total.1 - 1,
            total.1 - 1,
        ),
        (
            Setting::EmitUseLocationWorkUnits,
            before.0.max(delta.0),
            total.1,
            before.0.max(delta.0),
        ),
        (
            Setting::EmitUseLocationStorage,
            total.0,
            before.1.max(delta.1),
            before.1.max(delta.1),
        ),
    ] {
        let limits = EmitLimits::fixture().with_use_location_limits(work, storage);
        let mut spend = Spend::default();
        let (result, retained, package) = run(source_text, limits, &mut spend, &cancel);
        let refusal = result.expect_err("combined producer/index limit refuses");
        let diagnostic = refusal.limit().expect("original typed resource cause");
        assert_eq!(diagnostic.setting(), setting);
        assert_eq!(diagnostic.configured_bound(), bound);
        assert!(diagnostic.actual() > u128::from(bound));
        assert_eq!(spend.seen, 2, "denial occurs in the index phase");
        assert_eq!(spend.checkpoints[0], before);
        assert!(spend.checkpoints[1].0 <= work && spend.checkpoints[1].1 <= storage);
        assert!(
            retained.graph.is_none(),
            "no partial identity graph escapes"
        );
        assert!(matches!(
            refusal,
            EmitRefusal::UseLocationLimit {
                locus: fsl_semantics::check::SourceUseLocus::CanonicalNode(_),
                ..
            }
        ));
        let package = package.expect("the denial occurs after original source preparation");
        assert!(matches!(emit_analysis(&package, &[], limits),
            crate::AnalysisEmission::Refused(EmitRefusal::UseLocationLimit { limit, .. })
                if limit.setting() == setting && limit.configured_bound() == bound));
    }
    for (work, storage) in [(0, total.1), (total.0, 0)] {
        let limits = EmitLimits::fixture().with_use_location_limits(work, storage);
        assert!(matches!(
            prepared_package(source_text, limits, &cancel),
            Err(EmitRefusal::UseLocationLimit { .. })
        ));
    }
    let extra = format!(
        "{source_text}\n{}",
        declared("Third", "always[0,1] holds(c.versionNumber = 1)")
    );
    let mut extra_spend = Spend::default();
    let (_, retained, _) = run(&extra, EmitLimits::fixture(), &mut extra_spend, &cancel);
    assert!(retained.graph.is_some());
    let extra_delta = (
        extra_spend.checkpoints[1].0 - extra_spend.checkpoints[0].0,
        extra_spend.checkpoints[1].1 - extra_spend.checkpoints[0].1,
    );
    assert!(
        extra_delta.0 > delta.0 && extra_delta.1 > delta.1,
        "additional genuine declarations increase accounted index costs"
    );
    let cancellation = filament_exact::Cancel::new();
    let mut spent = Spend {
        cancel_on_producer: Some(cancellation.clone()),
        ..Spend::default()
    };
    let (result, retained, _) = run(
        source_text,
        EmitLimits::fixture(),
        &mut spent,
        &cancellation,
    );
    assert!(matches!(
        result,
        Err(EmitRefusal::Cancelled {
            cause: filament_exact::CancelCause::Deadline
        })
    ));
    assert!(retained.graph.is_none());
    assert_eq!(spent.seen, 2);
    assert_eq!(
        spent.checkpoints[0], spent.checkpoints[1],
        "cancelled before the first unpaid index operation"
    );
}
