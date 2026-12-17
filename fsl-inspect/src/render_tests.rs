// SPDX-License-Identifier: AGPL-3.0-or-later
#[test]
#[trace("FSpec-FR-331-AC-95")]
fn proof_text_lines_keep_basis_scope_and_tool_version() {
    let scope = serde_json::json!([
        {"kind":"effective-range", "locus":{"kind":"occurrence", "occurrence":"claim/0"}, "lower":"0", "upper":"1000"},
        {"kind":"authored-precondition", "locus":{"kind":"occurrence", "occurrence":"claim/1"}},
        {"kind":"state-constraint", "locus":{"kind":"occurrence", "occurrence":"claim/2"}}
    ]);
    for (basis, tool_name, version) in [
        (
            serde_json::json!({"type":"verus", "function":["Store", "update"],
                "tool":{"name":"verus", "version":"0.2026.12.17", "options":[]}}),
            "verus",
            "0.2026.12.17",
        ),
        (
            serde_json::json!({"type":"bounded-proof", "checks":17}),
            "cargo-kani",
            "0.67.0",
        ),
    ] {
        let item = serde_json::json!({
            "record":{"basis":basis, "scope":scope},
            "accounting":{"tool":{"name":tool_name,"version":version}}
        });
        let lines = proof_evidence_lines(&item).concat();
        assert!(lines.contains(&canonical_json(&basis)), "{lines}");
        assert!(
            lines.contains(
                "effective range at {\"kind\":\"occurrence\",\"occurrence\":\"claim/0\"}: 0..=1000"
            ),
            "{lines}"
        );
        assert!(
            lines.contains(
                "authored premise at {\"kind\":\"occurrence\",\"occurrence\":\"claim/1\"}"
            ),
            "{lines}"
        );
        assert!(lines.contains(
            "proof holds only where the state constraint at {\"kind\":\"occurrence\",\"occurrence\":\"claim/2\"} holds"
        ), "{lines}");
        assert!(
            lines.contains(&format!("tool: {tool_name} {version}")),
            "{lines}"
        );
    }
}

#[test]
#[trace("FR-865-AC-2")]
fn text_witness_renders_shop_paid_short_operands_in_source_order() {
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_foundation::source::provenance::PackageSourceMap;

    let text = "self.charged = 4000; self.total = 4200";
    let source = source_under("paid-short", "rules/paid-in-full.fsl", text);
    let region_for = |spelling: &str| {
        let start = text.find(spelling).expect("spelling is in fixture");
        source
            .region(Span {
                start,
                end: start + spelling.len(),
            })
            .expect("fixture span is valid")
    };
    let receiver = filament_exact::NodeKey::new(
        "paid-short",
        vec![filament_exact::PathSegment::Text("receiver".to_owned())],
        0,
    )
    .expect("receiver key is valid");
    let int_type = filament_exact::NodeKey::new(
        "paid-short",
        vec![filament_exact::PathSegment::Text("scalar_type".to_owned())],
        0,
    )
    .expect("type key is valid");
    let record_type = filament_exact::NodeKey::new(
        "paid-short",
        vec![filament_exact::PathSegment::Text(
            "composite_type".to_owned(),
        )],
        0,
    )
    .expect("record key is valid");
    let field = |name: &str| {
        filament_exact::NodeKey::new(
            "paid-short",
            vec![
                filament_exact::PathSegment::Text("expression".to_owned()),
                filament_exact::PathSegment::Text("query".to_owned()),
                filament_exact::PathSegment::Node(receiver.clone()),
                filament_exact::PathSegment::Text("filament.op.record.project".to_owned()),
                filament_exact::PathSegment::Node(record_type.clone()),
                filament_exact::PathSegment::Text(name.to_owned()),
                filament_exact::PathSegment::Text("false".to_owned()),
                filament_exact::PathSegment::Text("query".to_owned()),
                filament_exact::PathSegment::Node(int_type.clone()),
                filament_exact::PathSegment::Node(int_type.clone()),
            ],
            0,
        )
        .expect("field key is valid")
    };
    let charged = field("charged");
    let total = field("total");
    let comparison = filament_exact::NodeKey::new(
        "paid-short",
        vec![
            filament_exact::PathSegment::Text("expression".to_owned()),
            filament_exact::PathSegment::Text("binary".to_owned()),
            filament_exact::PathSegment::Node(charged.clone()),
            filament_exact::PathSegment::Node(total.clone()),
            filament_exact::PathSegment::Text("filament.op.integer.eq".to_owned()),
            filament_exact::PathSegment::Text("binary".to_owned()),
            filament_exact::PathSegment::Node(int_type.clone()),
        ],
        0,
    )
    .expect("comparison key is valid");
    let occurrence = |node| {
        OccurrenceKey::new(
            node,
            filament_exact::Origin::new(filament_exact::Role::new("expression"), 0),
        )
    };
    let source_map = PackageSourceMap::from_entries([
        (
            occurrence(charged.clone()),
            vec![region_for("self.charged")],
        ),
        (occurrence(total.clone()), vec![region_for("self.total")]),
        (occurrence(int_type.clone()), vec![region_for("self.total")]),
    ])
    .expect("fixture source map is valid");
    let sources = RenderSources {
        sources: vec![source.clone()],
        source_map: Some(Arc::new(source_map)),
    };
    let witness = serde_json::json!({
        "deciding_comparison": {
            "node_id": fsl_foundation::node_wire::node_key_to_text(&comparison)
                .expect("comparison encodes"),
            "role": "expression",
            "ordinal": 0
        },
        "operands": [
            {"kind": "integer", "decimal": "4000"},
            {"kind": "integer", "decimal": "4200"}
        ]
    });

    assert_eq!(
        witness_line(&witness, &sources).as_deref(),
        Some("  witness: self.charged = 4000, self.total = 4200")
    );

    let literal_comparison = filament_exact::NodeKey::new(
        "paid-short",
        vec![
            filament_exact::PathSegment::Text("expression".to_owned()),
            filament_exact::PathSegment::Text("binary".to_owned()),
            filament_exact::PathSegment::Node(charged.clone()),
            filament_exact::PathSegment::Node(int_type.clone()),
            filament_exact::PathSegment::Text("7".to_owned()),
            filament_exact::PathSegment::Text("filament.op.integer.eq".to_owned()),
        ],
        0,
    )
    .expect("literal comparison key is valid");
    let literal_witness = serde_json::json!({
        "deciding_comparison": {
            "node_id": fsl_foundation::node_wire::node_key_to_text(&literal_comparison)
                .expect("literal comparison encodes")
        },
        "operands": [
            {"kind": "integer", "decimal": "4000"},
            {"kind": "integer", "decimal": "7"}
        ]
    });
    assert_eq!(
        witness_line(&literal_witness, &sources).as_deref(),
        Some("  witness: self.charged = 4000, operand 2 = 7")
    );

    let long = "self.".to_owned() + &"a".repeat(61);
    let expected = "self.".to_owned() + &"a".repeat(55) + "...";
    assert_eq!(truncate_spelling(&long), expected);

    let many_operands = serde_json::json!({
        "operands": (0..10)
            .map(|index| serde_json::json!({"kind": "integer", "decimal": index.to_string()}))
            .collect::<Vec<_>>()
    });
    assert_eq!(
            witness_line(&many_operands, &RenderSources::from_sources([])).as_deref(),
            Some("  witness: operand 1 = 0, operand 2 = 1, operand 3 = 2, operand 4 = 3, operand 5 = 4, operand 6 = 5, operand 7 = 6, operand 8 = 7, ... (2 more)")
        );

    let without_map = RenderSources::from_sources(Vec::new());
    assert_eq!(
        witness_line(&witness, &without_map).as_deref(),
        Some("  witness: operand 1 = 4000, operand 2 = 4200")
    );

    let partial_map =
        PackageSourceMap::from_entries([(occurrence(charged), vec![region_for("self.charged")])])
            .expect("partial fixture source map is valid");
    let partial_sources = RenderSources {
        sources: vec![source],
        source_map: Some(Arc::new(partial_map)),
    };
    assert_eq!(
        witness_line(&witness, &partial_sources).as_deref(),
        Some("  witness: self.charged = 4000, operand 2 = 4200")
    );
}

/// Fixture for witness naming: a comparison node over `children` (each an
/// expression node, ordinal = position) with a source map built from
/// `entries` (node ordinal, occurrence ordinal, start, end) over `text`.
struct WitnessFixture {
    witness: serde_json::Value,
    sources: RenderSources,
}

fn witness_fixture(
    text: &str,
    child_count: usize,
    entries: &[(usize, u64, u64, u64)],
    comparison_region: Option<(u64, u64)>,
    operand_count: usize,
) -> WitnessFixture {
    use filament_semantic_value::provenance::OccurrenceKey;

    let source = source_under("fixture", "rules/fixture.fsl", text);
    let region = |start: u64, end: u64| {
        SourceRegion::new(source.reference().clone(), start, end).expect("region is ordered")
    };
    let key = |path: Vec<filament_exact::PathSegment>, ordinal| {
        filament_exact::NodeKey::new("fixture", path, ordinal).expect("fixture key is valid")
    };
    let text_segment = |text: &str| filament_exact::PathSegment::Text(text.to_owned());
    let children: Vec<_> = (0..child_count)
        .map(|ordinal| {
            key(
                vec![text_segment("expression"), text_segment("query")],
                ordinal as u64,
            )
        })
        .collect();
    let mut path = vec![text_segment("expression"), text_segment("binary")];
    path.extend(
        children
            .iter()
            .cloned()
            .map(filament_exact::PathSegment::Node),
    );
    path.push(text_segment("filament.op.integer.eq"));
    let comparison = key(path, 0);
    let occurrence = |node: filament_exact::NodeKey, ordinal| {
        OccurrenceKey::new(
            node,
            filament_exact::Origin::new(filament_exact::Role::new("expression"), ordinal),
        )
    };
    let mut map_entries: Vec<(OccurrenceKey, Vec<SourceRegion>)> = entries
        .iter()
        .map(|&(child, ordinal, start, end)| {
            (
                occurrence(children[child].clone(), ordinal),
                vec![region(start, end)],
            )
        })
        .collect();
    if let Some((start, end)) = comparison_region {
        map_entries.push((occurrence(comparison.clone(), 0), vec![region(start, end)]));
    }
    let map = PackageSourceMap::from_entries(map_entries).expect("fixture map is valid");
    let witness = serde_json::json!({
        "deciding_comparison": {
            "node_id": fsl_foundation::node_wire::node_key_to_text(&comparison)
                .expect("comparison encodes"),
            "role": "expression",
            "ordinal": 0
        },
        "operands": (0..operand_count)
            .map(|value| serde_json::json!({"kind": "integer", "decimal": value.to_string()}))
            .collect::<Vec<_>>()
    });
    WitnessFixture {
        witness,
        sources: RenderSources {
            sources: vec![source],
            source_map: Some(Arc::new(map)),
        },
    }
}

fn line_of(fixture: &WitnessFixture) -> Option<String> {
    witness_line(&fixture.witness, &fixture.sources)
}

/// Provenance: QSL-2871.
#[test]
#[trace("FR-865-AC-2")]
fn witness_operand_count_mismatch_names_no_operand() {
    let text = "aaaa = bbbb";
    let entries = [(0, 0, 0, 4), (1, 0, 7, 11)];
    let matching = witness_fixture(text, 2, &entries, None, 2);
    assert_eq!(
        line_of(&matching).as_deref(),
        Some("  witness: aaaa = 0, bbbb = 1")
    );
    let one = witness_fixture(text, 2, &entries, None, 1);
    assert_eq!(line_of(&one).as_deref(), Some("  witness: operand 1 = 0"));
    let three = witness_fixture(text, 2, &entries, None, 3);
    assert_eq!(
        line_of(&three).as_deref(),
        Some("  witness: operand 1 = 0, operand 2 = 1, operand 3 = 2")
    );
}

/// Provenance: QSL-2871.
#[test]
#[trace("FR-865-AC-2")]
fn witness_spelling_collapses_whitespace_and_caps_characters() {
    let multi_line = "self.charged  +\n\t   self.fee  = self.total";
    let end_first = multi_line.find("  =").expect("fixture has the operator") as u64;
    let start_second = multi_line
        .find("self.total")
        .expect("fixture has the total") as u64;
    let fixture = witness_fixture(
        multi_line,
        2,
        &[
            (0, 0, 0, end_first),
            (1, 0, start_second, multi_line.len() as u64),
        ],
        None,
        2,
    );
    assert_eq!(
        line_of(&fixture).as_deref(),
        Some("  witness: self.charged + self.fee = 0, self.total = 1")
    );

    // The cap counts characters, not bytes: 61 two-byte characters cut to 60.
    let wide = "é".repeat(61);
    let text = format!("{wide} = x");
    let fixture = witness_fixture(
        &text,
        2,
        &[
            (0, 0, 0, wide.len() as u64),
            (1, 0, text.len() as u64 - 1, text.len() as u64),
        ],
        None,
        2,
    );
    let expected = format!("  witness: {}... = 0, x = 1", "é".repeat(60));
    assert_eq!(line_of(&fixture), Some(expected));
}

/// Provenance: QSL-2871.
#[test]
#[trace("FR-865-AC-2")]
fn witness_without_operands_prints_no_line() {
    let sources = RenderSources::from_sources([]);
    for witness in [
        serde_json::json!({"quantifier": "forall"}),
        serde_json::json!({"operands": null, "deciding_comparison": null}),
        serde_json::json!({"operands": []}),
    ] {
        assert_eq!(witness_line(&witness, &sources), None);
    }
}

/// Provenance: QSL-2871.
#[test]
#[trace("FR-865-AC-2")]
fn witness_shared_node_names_only_from_the_comparisons_own_region() {
    // Operand 0 also occurs in a different rule with another spelling.
    let text = "aaaa = bbbb; zzzz";
    let entries = [(0, 0, 0, 4), (0, 1, 13, 17), (1, 0, 7, 11)];
    let bounded = witness_fixture(text, 2, &entries, Some((0, 11)), 2);
    assert_eq!(
        line_of(&bounded).as_deref(),
        Some("  witness: aaaa = 0, bbbb = 1")
    );
    // Region unknown: the differing spellings are a doubt for that operand.
    let unbounded = witness_fixture(text, 2, &entries, None, 2);
    assert_eq!(
        line_of(&unbounded).as_deref(),
        Some("  witness: operand 1 = 0, bbbb = 1")
    );
    // Differing spellings inside the region are a doubt too.
    let both_inside = witness_fixture(text, 2, &entries, Some((0, 17)), 2);
    assert_eq!(
        line_of(&both_inside).as_deref(),
        Some("  witness: operand 1 = 0, bbbb = 1")
    );
}

/// Provenance: QSL-2871.
#[test]
#[trace("FR-865-AC-2")]
fn witness_unreadable_regions_fall_back_without_panicking() {
    let text = "é = bbbb";
    // Out of range, and a region starting inside the two-byte character.
    let out_of_range = witness_fixture(text, 2, &[(0, 0, 0, 500), (1, 0, 5, 9)], None, 2);
    assert_eq!(
        line_of(&out_of_range).as_deref(),
        Some("  witness: operand 1 = 0, bbbb = 1")
    );
    let split = witness_fixture(text, 2, &[(0, 0, 1, 2), (1, 0, 5, 9)], None, 2);
    assert_eq!(
        line_of(&split).as_deref(),
        Some("  witness: operand 1 = 0, bbbb = 1")
    );

    // A region in a source that was not provided (a multi-file package).
    let mut other = witness_fixture(text, 2, &[(0, 0, 0, 2), (1, 0, 5, 9)], None, 2);
    other.sources.sources = vec![source_under("elsewhere", "rules/other.fsl", text)];
    assert_eq!(
        line_of(&other).as_deref(),
        Some("  witness: operand 1 = 0, operand 2 = 1")
    );
}

/// Provenance: QSL-2871.
#[test]
#[trace("FR-865-AC-2")]
fn json_outcome_render_does_not_consult_optional_witness_source_map() {
    let document = OutcomeDocument::settled(
        fsl_replay::Operation::Monitor,
        Some(fsl_replay::OutcomeStage::S6a),
        vec![fsl_replay::OutcomeItem::undefined_evaluation(
            fsl_foundation::RequestIndex::new(0),
            "position 1",
            "division-by-zero",
        )],
    );
    let without_map = render_outcome(
        &document,
        RenderForm::Json,
        &RenderSources::from_sources([]),
        RenderLimits::default(),
        &Cancel::new(),
    )
    .expect("the JSON document renders");
    let with_map = render_outcome(
        &document,
        RenderForm::Json,
        &RenderSources::from_sources([]).with_source_map(Arc::new(
            fsl_foundation::source::provenance::PackageSourceMap::default(),
        )),
        RenderLimits::default(),
        &Cancel::new(),
    )
    .expect("the JSON document renders with retained source correspondence");

    assert_eq!(with_map.value().bytes(), without_map.value().bytes());
}

#[test]
#[trace("TC-2455", "FR-865-AC-2")]
fn text_outcome_renders_execute_results_and_indeterminate_exit_code() {
    use fsl_replay::spine::{CallIncomplete, CallOutcome, CallValue};

    let completed = OutcomeDocument::from_call(
        &mut CallOutcome::Completed(CallValue::Written(serde_json::json!({"integer": "7"}))),
        None,
    )
    .expect("non-semantic outcome serializes");
    let undefined = OutcomeDocument::from_call(
        &mut CallOutcome::Undefined {
            reason: "sum-out-of-domain",
            location: None,
        },
        None,
    )
    .expect("non-semantic outcome serializes");
    let incomplete = OutcomeDocument::from_call(
        &mut CallOutcome::Incomplete(CallIncomplete {
            record: filament_exact::Incomplete {
                limit_kind: filament_exact::LimitKind::WorkUnits,
                limit: 0,
                consumed: 0,
                next_charge: filament_exact::Integer::from(1_u64),
                charge_point: filament_exact::ChargePoint::FunctionCall,
            },
            location: None,
        }),
        None,
    )
    .expect("non-semantic outcome serializes");
    let render = |document: &OutcomeDocument| text_of(document, &RenderSources::from_sources([]));

    assert!(render(&completed).ends_with("result: completed {\"value\":{\"integer\":\"7\"}}\n"));
    assert!(render(&undefined).ends_with("result: undefined {\"reason\":\"sum-out-of-domain\"}\n"));
    let incomplete_text = render(&incomplete);
    assert!(incomplete_text.starts_with("execute: incomplete (exit 22) at stage execution\n"));
    assert!(
        incomplete_text.contains("result: incomplete "),
        "{incomplete_text}"
    );
    assert!(
        incomplete_text.contains("accounting.work_units"),
        "{incomplete_text}"
    );

    let indeterminate = OutcomeDocument::new(
        fsl_replay::Operation::Analyze,
        None,
        Category::Indeterminate,
    );
    assert!(render(&indeterminate).starts_with("analyze: indeterminate (exit 11)\n"));
}

#[test]
fn replay_text_faults_on_missing_results_and_row_labels() {
    use fsl_replay::{Operation, OutcomeDocument, OutcomeStage};

    let limits = RenderLimits::default();
    let cancel = Cancel::new();
    let render = |result| {
        let document =
            OutcomeDocument::new(Operation::Replay, Some(OutcomeStage::S8), Category::Success)
                .with_raw_result_for_test(result);
        render_outcome(
            &document,
            RenderForm::Text,
            &RenderSources::from_sources([]),
            limits,
            &cancel,
        )
    };

    assert!(render(serde_json::json!({"kind": "replayed"})).is_err());
    assert!(render(serde_json::json!({
        "kind": "replayed",
        "results": [{"settlement": "inconclusive"}]
    }))
    .is_err());
    assert!(render(serde_json::json!({
        "kind": "replayed",
        "results": [{"arm": "input"}]
    }))
    .is_err());
}

fn document_at(stage: Option<fsl_replay::OutcomeStage>) -> OutcomeDocument {
    OutcomeDocument::new(fsl_replay::Operation::Check, stage, Category::Success)
}

/// FR-865-AC-9, AC-10, AC-11 (TC-3197): the header names each stage in
/// words, the function maps the labels and leaves an unknown one alone, and
/// the JSON keeps the label.
#[test]
#[trace("TC-3197", "FR-865-AC-9", "FR-865-AC-10", "FR-865-AC-11")]
fn header_names_the_stage_in_words_and_json_keeps_the_label() {
    use fsl_replay::OutcomeStage as Stage;
    let table = [
        (Stage::S0, "S0", "source"),
        (Stage::S1, "S1", "syntax"),
        (Stage::S2, "S2", "forms"),
        (Stage::I1, "I1", "intake"),
        (Stage::S3, "S3", "checking"),
        (Stage::S4, "S4", "packaging"),
        (Stage::S5, "S5", "contract"),
        (Stage::S6a, "S6a", "execution"),
        (Stage::S6b, "S6b", "proof"),
        (Stage::S6c, "S6c", "model-checking"),
        (Stage::S7, "S7", "witness"),
        (Stage::S8, "S8", "replay"),
    ];
    for (stage, label, word) in table {
        let document = document_at(Some(stage));
        let text = text_of(&document, &RenderSources::from_sources([]));
        assert_eq!(
            text,
            format!("check: success (exit 0) at stage {word}\n"),
            "{label}"
        );
        assert!(!text.contains(label), "{text}");
        assert_eq!(stage_word(label), word);
        let wire = json_of(&document);
        assert_eq!(wire["last_stage"], label);
    }
    assert_eq!(
        text_of(&document_at(None), &RenderSources::from_sources([])),
        "check: success (exit 0)\n"
    );
    assert_eq!(stage_word("I2"), "imports");
    assert_eq!(stage_word("X9"), "X9");
    assert_eq!(stage_word(""), "");
}

/// FR-865-AC-12 to AC-15 (TC-3198): the text of a `packaged` result is
/// written from the document alone.
#[test]
#[trace(
    "TC-3198",
    "FR-865-AC-12",
    "FR-865-AC-13",
    "FR-865-AC-14",
    "FR-865-AC-15"
)]
fn packaged_result_text_says_what_was_produced_and_where() {
    use fsl_replay::OutcomeStage as Stage;
    let package = |stage| {
        OutcomeDocument::new(
            fsl_replay::Operation::Package,
            Some(stage),
            Category::Success,
        )
    };
    let sources = RenderSources::from_sources([]);
    let header = "package: success (exit 0) at stage packaging\n";
    assert_eq!(
        text_of(
            &package(Stage::S4).with_packaged(
                1234,
                Some("reqs/spine.package.json".to_owned()),
                None
            ),
            &sources
        ),
        format!(
            "{header}produced: checked package (1234 bytes)\nwritten to: reqs/spine.package.json\n"
        )
    );
    assert_eq!(
            text_of(&package(Stage::S4).with_packaged(1234, None, None), &sources),
            format!("{header}produced: checked package (1234 bytes)\nnothing written: no --output option, output member or handoff member was given\n")
        );
    assert_eq!(
        text_of(
            &package(Stage::S4).with_packaged(1234, None, Some("reqs/handoff".to_owned())),
            &sources
        ),
        format!(
            "{header}produced: checked package (1234 bytes)\nhandoff written to: reqs/handoff\n"
        )
    );
    assert_eq!(
            text_of(
                &package(Stage::S4).with_packaged(
                    0,
                    Some("p.json".to_owned()),
                    Some("h".to_owned())
                ),
                &sources
            ),
            format!("{header}produced: checked package (0 bytes)\nwritten to: p.json\nhandoff written to: h\n")
        );
    assert_eq!(
            text_of(&package(Stage::I1).with_packaged(9, None, None), &sources),
            "package: success (exit 0) at stage intake\nproduced: checked package (9 bytes)\nnothing written: no --output option, output member or handoff member was given\n"
        );
    assert_eq!(
        text_of(&package(Stage::I1), &sources),
        "package: success (exit 0) at stage intake\n"
    );
}

/// FR-865-AC-23, AC-24 (TC-3199): the text renders the hint of each of the
/// nine kinds byte for byte as the JSON `hint` holds it, and never the
/// pair's old catalog text.
#[test]
#[trace("TC-3199", "FR-865-AC-23", "FR-865-AC-24")]
fn each_selection_hint_renders_as_the_json_hint() {
    use fsl_replay::outcome::hint::MissingSelection;
    for kind in MissingSelection::ALL {
        let document = OutcomeDocument::new(
            fsl_replay::Operation::Check,
            Some(fsl_replay::OutcomeStage::I1),
            Category::Refusal,
        )
        .with_diagnostics(vec![fsl_replay::OutcomeDiagnostic::new(
            Some("missing-selection"),
            "missing_import",
            None,
            "missing",
        )
        .with_selection(Some(kind))]);
        let wire = json_of(&document);
        let hint = wire["diagnostics"][0]["hint"].as_str().expect("a hint");
        let text = text_of(&document, &RenderSources::from_sources([]));
        assert!(
            text.lines().any(|line| line == format!("  hint: {hint}")),
            "{kind:?}: {text}"
        );
        assert!(!text.contains("Import the package that supplies the selected name."));
    }
}
