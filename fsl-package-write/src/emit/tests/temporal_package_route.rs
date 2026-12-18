// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-337 (TC-1326 step 5), FR-515 (TC-1310 rows 19 to 23): what the emitter
//! returns for each temporal clause occurrence, and what the checked package
//! views read from the emitted bytes.

use std::sync::Arc;

use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedPackageV2, ClockConfiguration, TemporalForm,
};

use super::temporal_clause::{
    compile, compile_with, declared, declared_on, emit_selected, evidence, fixture_clock,
    prepared_graph, unit, EVENT,
};
use super::*;
use crate::checked_views::{instance_bound_atoms, temporal_subject};

/// FSL's I2 read of `bytes`, and IR's admitted package.
fn admit_bytes(bytes: &[u8], wire: &Value) -> Arc<CheckedPackageV2> {
    let read = crate::read::read_checked_package_v2(
        bytes,
        library(),
        V2ReadLimits::fixture(),
        &evidence(wire),
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure:?}"));
    read.into_value().admitted
}

fn clause_ids(package: &CheckedPackageV2) -> Vec<CheckedNodeId> {
    package
        .resolved_graph()
        .nodes
        .iter()
        .zip(package.node_kinds())
        .filter(|(_, kind)| **kind == CheckedNodeKind::Temporal(TemporalForm::TemporalClause))
        .map(|(node, _)| node.node_id.clone())
        .collect()
}

/// A clock of its own for each clause name.
fn authority(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
) -> Option<ClockConfiguration> {
    Some(ClockConfiguration::EventPosition {
        sequence_authority: format!("authority-{}", clause.name()).into(),
    })
}

fn sequence_authority(row: &filament_contract_model::TemporalBinding) -> &str {
    match &row.clock {
        ClockConfiguration::EventPosition { sequence_authority } => sequence_authority,
        other => panic!("an event-position clock: {other:?}"),
    }
}

const BODY: &str = "eventually[0,1] holds(true)";

/// Each expected expression is deliberately unique in the authored unit;
/// source offsets and native source occurrences are independent of wire rows.
fn native_use_slot_corpus(
    text: &str,
    timestamp_unit: Option<&str>,
    expected: &[(&str, filament_contract_model::CheckedUseLocationSlot, &str)],
    empty_threshold: Option<&str>,
) -> std::collections::BTreeSet<filament_contract_model::CheckedUseLocationSlot> {
    use filament_contract_model::{CheckedTerm, CheckedUseLocationSlot as Slot, NativeJoinBudget};
    use fsl_semantics::check::BodyTerm;
    let (graph, owner) =
        prepared_graph(text, EmitLimits::fixture(), &filament_exact::Cancel::new())
            .expect("source preparation is admitted");
    let mut selections = graph
        .checked()
        .temporal_clauses()
        .iter()
        .filter_map(|clause| {
            let clock = timestamp_unit
                .map(|unit| ClockConfiguration::TimestampedEvent {
                    timestamp_unit: unit.into(),
                })
                .or_else(|| fixture_clock(clause.clause().profile()))?;
            Some(crate::emit::temporal_clock_selection(
                graph.source().clone(),
                crate::emit::tests::temporal_span(&graph, clause),
                clock,
            ))
        })
        .collect::<Vec<_>>();
    selections.extend(graph.finite_hyper_clauses().iter().filter_map(|clause| {
        let clock = timestamp_unit
            .map(|unit| ClockConfiguration::TimestampedEvent {
                timestamp_unit: unit.into(),
            })
            .or_else(|| fixture_clock(clause.profile()))?;
        Some(crate::emit::temporal_clock_selection(
            graph.source().clone(),
            clause.span(),
            clock,
        ))
    }));
    let checked = crate::link_prepared(graph, owner).expect("source owner links");
    let emission = emit_selected(&checked, &selections, EmitLimits::fixture())
        .expect("native corpus emits a complete use channel");
    let wire = wire(&emission);
    let admitted = admit_bytes(emission.package().bytes(), &wire);
    let rows = admitted
        .checked_term_data()
        .unwrap()
        .use_locations
        .as_ref()
        .expect("complete sidecar");
    let named = |name: &str| {
        let mut claims = Vec::new();
        for row in admitted
            .temporal_clause_names()
            .into_iter()
            .flatten()
            .filter(|row| row.name.as_ref() == name)
        {
            claims.push((row.declaration.clone(), row.occurrence));
        }
        for row in admitted.claim_names().into_iter().flatten().filter(|row| {
            row.qualified_name
                .last()
                .is_some_and(|part| part.as_ref() == name)
        }) {
            claims.push((row.declaration.clone(), row.occurrence.ordinal));
        }
        assert_eq!(claims.len(), 1, "one actual named claim: {name}");
        claims.pop().unwrap()
    };
    let mut covered = std::collections::BTreeSet::new();
    for &(name, slot, expression) in expected {
        let spans = text.match_indices(expression).collect::<Vec<_>>();
        assert_eq!(
            spans.len(),
            1,
            "independent authored span is unique: {expression}"
        );
        let start = u64::try_from(spans[0].0).unwrap();
        let end = start + u64::try_from(expression.len()).unwrap();
        let (declaration, occurrence) = named(name);
        let selected = rows
            .iter()
            .filter(|row| {
                row.root.declaration == declaration
                    && row.root.occurrence == occurrence
                    && row.root.slot == slot
            })
            .collect::<Vec<_>>();
        assert!(!selected.is_empty(), "nonempty native slot {name}/{slot:?}");
        assert!(
            selected
                .iter()
                .enumerate()
                .all(|(visit, row)| row.visit == u64::try_from(visit).unwrap()),
            "raw visits stay consecutive"
        );
        let first = selected[0];
        assert_eq!(
            (first.region.start, first.region.end),
            (start, end),
            "authored selected region for {name}/{slot:?}"
        );
        let application = admitted
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.node_id == first.application)
            .unwrap();
        let CheckedTerm::Application { operation, .. } = &application.body else {
            panic!("row application");
        };
        let identity = operation.identity().unwrap();
        let originals = checked
            .checker_record()
            .occurrences()
            .filter(|(key, origin, location)| {
                origin.role().as_str() == "expression"
                    && checked
                        .checker_record()
                        .region(location)
                        .is_some_and(|region| region.start() == start && region.end() == end)
                    && checked
                        .checker_record()
                        .semantic_graph()
                        .node(key.clone())
                        .is_some_and(|node| match node.body() {
                            BodyTerm::Application(application) => {
                                application.operation.identity() == identity
                            }
                            _ => false,
                        })
            })
            .collect::<Vec<_>>();
        assert_eq!(
            originals.len(),
            1,
            "one original application at authored span for {name}/{slot:?}"
        );
        assert_eq!(
            first.occurrence.ordinal,
            originals[0].1.ordinal(),
            "actual selected Expression origin"
        );
        let mut path = crate::occurrence_source::UsePathState::new(
            filament_semantic_value::location::ExpressionLocation::root(
                filament_semantic_value::location::ExpressionOwner::Expression,
            ),
        );
        let actual = path
            .advance(
                &first.location,
                &mut NativeJoinBudget::new(10_000_000, 10_000_000),
            )
            .unwrap();
        assert_eq!(
            actual.path(),
            originals[0].2.path(),
            "independent original semantic path"
        );
        covered.insert(slot);
    }
    if let Some(name) = empty_threshold {
        let (declaration, occurrence) = named(name);
        let subject = temporal_subject(&admitted, &declaration).unwrap();
        let aggregate = subject
            .formula_graph()
            .iter()
            .find(|entry| entry.kind() == Some(crate::checked_views::FormulaOperation::Aggregate))
            .unwrap();
        let CheckedTerm::Aggregate { members, .. } = aggregate.aggregate.unwrap() else {
            panic!("aggregate argument");
        };
        assert!(members.iter().any(|member| matches!(member,
            CheckedTerm::Binding { name, value, .. } if name.as_ref() == "threshold" && matches!(value.as_ref(), CheckedTerm::Literal { .. }))),
            "the valid empty threshold is actually inline literal data");
        assert!(
            !rows.iter().any(|row| row.root.declaration == declaration
                && row.root.occurrence == occurrence
                && matches!(row.root.slot, Slot::AggregateThreshold { .. })),
            "literal thresholds legitimately have no application rows"
        );
    }
    covered
}

#[trace("FR-531-AC-65", "FR-531-AC-66")]
#[test]
fn consuming_native_corpus_covers_all_eleven_slots_with_original_source_oracles() {
    use filament_contract_model::CheckedUseLocationSlot as S;
    let mut covered = std::collections::BTreeSet::new();
    let temporal = unit(EVENT, &format!("{}\npost StateUse using v on Config::ConfigVersion::attemptUpdate {{ self.versionNumber >= 4 }}",
        declared_on("GuardCapture", "on each (q: Config::ConfigVersion) when (q.versionNumber >= 2)",
            "capture n: Int[0, 1000] = c.versionNumber; always[0,5] holds(n >= 1)")));
    covered.extend(native_use_slot_corpus(
        &temporal,
        None,
        &[
            ("GuardCapture", S::ActivationGuard, "q.versionNumber >= 2"),
            ("GuardCapture", S::Capture { index: 0 }, "c.versionNumber"),
            ("GuardCapture", S::Formula, "always[0,5] holds(n >= 1)"),
            ("GuardCapture", S::Holds { formula_ordinal: 1 }, "n >= 1"),
            ("StateUse", S::StateCondition, "self.versionNumber >= 4"),
        ],
        None,
    ));
    let hyper = unit(super::temporal_clause::INFINITE,
        "hyper MatchUse using t over behaviours (c: Config::ConfigVersion) forall trace a of Config forall trace b of Config \
         match { a.step.op = b.step.op } { always holds(c.versionNumber @ a = c.versionNumber @ b) }");
    covered.extend(native_use_slot_corpus(
        &hyper,
        None,
        &[(
            "MatchUse",
            S::HyperMatch { index: 0 },
            "a.step.op = b.step.op",
        )],
        None,
    ));
    let finite = unit(
        EVENT,
        "record Obs { inp: Int[0, 3]; res: Int[0, 3]; }\n\
         hyper BodyUse using t over t in Obs bounded 3 forall trace a forall trace b \
         { (a.inp = b.inp) implies (a.res = b.res) }",
    );
    covered.extend(native_use_slot_corpus(
        &finite,
        None,
        &[(
            "BodyUse",
            S::HyperBody,
            "(a.inp = b.inp) implies (a.res = b.res)",
        )],
        None,
    ));
    let aggregates = unit(
        EVENT,
        "record Sample { v: Int[0, 9]; w: Int[0, 9]; }\n\
         temporal SumValueUse using t over (e: Sample) clock \"events\" on origin \
         { always[0,3] (sum of e.v + 1 over past[0,2] <= 15) }\n\
         temporal FilterUse using t over (e: Sample) clock \"events\" on origin \
         { always[0,3] (sum of e.v where holds(e.w = 1) over past[0,2] <= 15) }\n\
         temporal PredicateUse using t over (e: Sample) clock \"events\" on origin \
         { always[0,3] (fraction holds(e.w = 2) over past[0,3] >= 1/2) }",
    );
    covered.extend(native_use_slot_corpus(
        &aggregates,
        None,
        &[
            (
                "SumValueUse",
                S::AggregateValue { formula_ordinal: 1 },
                "e.v + 1",
            ),
            (
                "FilterUse",
                S::AggregateFilter { formula_ordinal: 1 },
                "e.w = 1",
            ),
            (
                "PredicateUse",
                S::AggregatePredicate { formula_ordinal: 1 },
                "e.w = 2",
            ),
        ],
        Some("SumValueUse"),
    ));
    let quantity = unit(
        "filament.temporal.timestamped-event.finite-window/v1",
        "dimension Time; unit s : Time = rational(1, 1); unit ms : Time = rational(1, 1000) * s;\n\
         temporal ThresholdUse using t over (c: Quantity<ms>) clock \"events\" on origin \
         { always[0,2] (quantile 0.95 of c over past[0 ms, 300 s] <= 1 s) }",
    );
    covered.extend(native_use_slot_corpus(
        &quantity,
        Some("ms"),
        &[(
            "ThresholdUse",
            S::AggregateThreshold { formula_ordinal: 1 },
            "1 s",
        )],
        None,
    ));
    let kinds = covered
        .iter()
        .map(|slot| match slot {
            S::StateCondition => "state",
            S::ActivationGuard => "guard",
            S::Capture { .. } => "capture",
            S::Formula => "formula",
            S::Holds { .. } => "holds",
            S::HyperBody => "hyper_body",
            S::HyperMatch { .. } => "hyper_match",
            S::AggregatePredicate { .. } => "predicate",
            S::AggregateValue { .. } => "value",
            S::AggregateFilter { .. } => "filter",
            S::AggregateThreshold { .. } => "threshold",
            S::TemporalInterval { .. } => "interval",
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        kinds.len(),
        11,
        "all eleven term-consuming slots have a nonempty native source oracle; interval members are qualified separately"
    );
}

#[trace("FR-531-AC-65", "FR-531-AC-66")]
#[test]
fn consuming_formula_rows_keep_original_descending_occurrences() {
    use filament_contract_model::{CheckedUseLocationRoot, CheckedUseLocationSlot};
    let compiled = compile(&unit(
        EVENT,
        &declared(
            "Repeated",
            "holds(c.versionNumber = 2) and holds(c.versionNumber = 2)",
        ),
    ));
    let rows = compiled.wire["checked_term_data"]["use_locations"]
        .as_array()
        .expect("complete producer channel");
    let formula: Vec<_> = rows
        .iter()
        .filter(|row| row["root"]["slot"]["kind"] == "formula")
        .collect();
    assert_eq!(formula.len(), 3, "the shared holds node is reached twice");
    assert_eq!(
        formula
            .iter()
            .map(|row| row["occurrence"]["ordinal"].as_u64().expect("ordinal"))
            .collect::<Vec<_>>(),
        [0, 1, 0]
    );
    assert_eq!(formula[1]["application"], formula[2]["application"]);
    let admitted = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let mut root: CheckedUseLocationRoot =
        serde_json::from_value(formula[0]["root"].clone()).expect("typed exact root");
    for (ordinal, selected) in [(1, 1), (2, 0)] {
        root.slot = CheckedUseLocationSlot::Holds {
            formula_ordinal: ordinal,
        };
        let mut cursor = admitted
            .use_locations(&root, 1_000_000)
            .expect("admitted exact holds root");
        let first = cursor
            .next_location()
            .expect("bounded row")
            .expect("comparison row");
        assert_eq!(
            first.row.occurrence.ordinal, selected,
            "the original lowered comparison occurrence is selected"
        );
    }
}

#[trace("FR-531-AC-66")]
#[test]
fn consuming_rows_retain_selected_region_when_it_is_not_first() {
    use filament_contract_model::CheckedUseLocationRoot;
    let compiled = compile(&unit(
        EVENT,
        &declared("Region", "holds(c.versionNumber = 2)"),
    ));
    let mut wire = raw_wire(&compiled.emission);
    let row = wire["checked_term_data"]["use_locations"][0].clone();
    let selected = row["region"].clone();
    let entry = wire["source_map"]
        .as_array_mut()
        .expect("source map")
        .iter_mut()
        .find(|entry| {
            entry["node_id"] == row["application"]
                && entry["role"] == row["occurrence"]["role"]
                && entry["ordinal"] == row["occurrence"]["ordinal"]
        })
        .expect("the selected exact source-map occurrence");
    let mut other = selected.clone();
    assert!(selected["start"].as_u64().expect("start") >= 1);
    other["start"] = Value::from(0);
    other["end"] = Value::from(1);
    assert_ne!(other, selected);
    entry["regions"]
        .as_array_mut()
        .expect("region set")
        .insert(0, other);
    let bytes = serde_json::to_vec(&wire).expect("modified region set");
    let admitted = admit_bytes(&bytes, &wire);
    let root: CheckedUseLocationRoot =
        serde_json::from_value(row["root"].clone()).expect("typed root");
    let mut cursor = admitted
        .use_locations(&root, 1_000_000)
        .expect("exact root");
    let actual = cursor
        .next_location()
        .expect("bounded row")
        .expect("formula row");
    assert_eq!(
        serde_json::to_value(&actual.row.region).expect("region value"),
        selected
    );
}

#[trace("FR-531-AC-65", "FR-531-AC-66")]
#[test]
fn consuming_rows_are_required_by_strict_admission() {
    let compiled = compile(&unit(
        EVENT,
        &declared("Complete", "holds(c.versionNumber = 2)"),
    ));
    let _admitted = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let mut wire = raw_wire(&compiled.emission);
    assert!(wire["checked_term_data"]["use_locations"]
        .as_array_mut()
        .expect("complete use rows")
        .pop()
        .is_some());
    let bytes = serde_json::to_vec(&wire).expect("one missing use row");
    let result = filament_contract_model::CheckedPackageV2::read(
        &bytes,
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        &evidence(&compiled.wire),
    );
    let filament_contract_model::CheckedPackageV2ReadResult::Refused(refusal) = result else {
        panic!("missing producer row must refuse: {result:?}");
    };
    assert_eq!(
        refusal
            .loci
            .first()
            .and_then(|locus| locus.path.as_ref())
            .map(|path| path.as_str()),
        Some("/checked_term_data/use_locations")
    );
}

/// FR-940-AC-39: a package selecting a built-in temporal profile is admitted
/// by the checked package route with the package's model evidence.
#[trace("FR-940-AC-39")]
#[test]
fn checked_package_admission_recognizes_builtin_temporal_selections() {
    let compiled = compile_with(&unit(EVENT, &declared("Only", BODY)), &authority);
    let mut wire: Value = serde_json::from_slice(compiled.emission.package().bytes())
        .expect("emitted checked package JSON");
    let selections = wire["lock"]["definition_selections"]
        .as_array_mut()
        .expect("definition selections");
    for role in fsl_semantics::value::TemporalRole::ALL {
        let identity = role.identity();
        if !selections.iter().any(|selection| {
            selection["authority"] == "agent-ix" && selection["identity"] == identity
        }) {
            selections.push(serde_json::json!({
                "authority": "agent-ix",
                "identity": identity,
            }));
        }
    }
    let bytes = serde_json::to_vec(&wire).expect("checked package JSON");
    let mut budget = filament_contract_model::NativeJoinBudget::new(100_000_000, 100_000_000)
        .with_read_storage_limit(100_000_000);
    let admitted = crate::package_admission::admit_checked_package_with_catalog(
        &bytes,
        &evidence(&compiled.wire),
        &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        V2ReadLimits::fixture(),
        &mut budget,
    );

    assert!(
        admitted.is_ok(),
        "built-in temporal selection should be admitted: {admitted:?}"
    );
}

/// The two structurally equal clauses `First` and `Second` in `order`.
fn twins(order: [&str; 2]) -> String {
    unit(
        EVENT,
        &format!("{}\n{}", declared(order[0], BODY), declared(order[1], BODY)),
    )
}

/// FR-337-AC-23 (TC-1326 step 5): for two structurally equal clauses with
/// ordinals 0 and 1 under a clocked profile, the emission's
/// `TemporalClauseRef` values equal the `temporal_clause_names` rows read
/// back, name the two declarations of the checked graph by `clause`, and its
/// `profile_selections` and `temporal_bindings` rows equal the lock's and the
/// package's byte for byte; reordering the declarations changes `clause` and
/// no `declaration`.
#[trace("FR-337-AC-23", "TC-1326")]
#[test]
fn the_emission_returns_the_clause_refs_and_rows_it_wrote() {
    let mut refs = Vec::new();
    for order in [["First", "Second"], ["Second", "First"]] {
        let compiled = compile_with(&twins(order), &authority);
        let rows = compiled.emission.temporal_rows();
        let package = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);

        let names = package.temporal_clause_names().expect("name rows");
        assert_eq!(rows.clauses().len(), names.len());
        for (found, row) in rows.clauses().iter().zip(names) {
            assert_eq!(found.declaration, row.declaration);
            assert_eq!(found.occurrence, row.occurrence);
            assert_eq!(
                compiled.clauses[found.clause].clause().name(),
                row.name.as_ref(),
                "`clause` names the declaration the row names"
            );
        }
        assert_eq!(
            crate::emit::tests::wire_bytes(&rows.profile_selections()).unwrap(),
            crate::emit::tests::wire_bytes(&package.lock().profile_selections).unwrap()
        );
        assert_eq!(
            rows.bindings(),
            package.temporal_bindings().expect("binding rows")
        );
        assert_eq!(
            serde_json::to_value(rows.bindings()).unwrap(),
            compiled.wire["temporal_bindings"]
        );
        // Each declaration by its clause's name: the id, the occurrence and
        // the position in the checked graph.
        let mut named: Vec<_> = rows
            .clauses()
            .iter()
            .map(|found| {
                (
                    compiled.clauses[found.clause].clause().name().to_owned(),
                    found.declaration.clone(),
                    found.clause,
                )
            })
            .collect();
        named.sort();
        refs.push(named);
    }
    let [original, reversed] = &refs[..] else {
        panic!("two compiles");
    };
    for (before, after) in original.iter().zip(reversed) {
        assert_eq!(before.0, after.0);
        assert_eq!(before.1, after.1, "no declaration changes");
        assert_ne!(before.2, after.2, "`clause` changes");
    }
}

/// FR-515-AC-19 (TC-1310 row 19): two clauses of different nodes with
/// different clock rows each read their own row as `clock()`.
#[trace("FR-515-AC-19", "TC-1310")]
#[test]
fn each_node_reads_its_own_clock_row() {
    let compiled = compile_with(
        &unit(
            EVENT,
            &format!(
                "{}\n{}",
                declared("First", "eventually[0,1] holds(true)"),
                declared("Second", "eventually[0,2] holds(true)")
            ),
        ),
        &authority,
    );
    let package = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let ids = clause_ids(&package);
    assert_eq!(ids.len(), 2, "two nodes");
    let mut seen = Vec::new();
    for id in &ids {
        let view = temporal_subject(&package, id).expect("the clause reads");
        let row = view.clock().expect("a clocked clause has its row");
        assert_eq!(row.declaration, *id);
        seen.push(sequence_authority(row).to_owned());
    }
    seen.sort();
    assert_eq!(seen, ["authority-First", "authority-Second"]);
}

/// The wire of the twins of one node with their occurrences' ordinals,
/// clock rows and name rows renumbered as `[(old, new)]`, the node's
/// `occurrences` array in the order given and the lock rows ascending.
fn renumbered(
    compiled: &super::temporal_clause::Compiled,
    map: [(u64, u64); 2],
) -> (Vec<u8>, Value) {
    let renumber = |ordinal: &Value| {
        let old = ordinal.as_u64().expect("an ordinal");
        let (_, new) = map.iter().find(|(from, _)| *from == old).expect("mapped");
        Value::from(*new)
    };
    let mut wire = compiled.wire.clone();
    let id = wire["temporal_bindings"][0]["declaration"].clone();
    for node in wire["semantic_graph"]["nodes"].as_array_mut().unwrap() {
        if node["node_id"] == id {
            for occurrence in node["occurrences"].as_array_mut().unwrap() {
                occurrence["ordinal"] = renumber(&occurrence["ordinal"]);
            }
        }
    }
    for entry in wire["source_map"].as_array_mut().unwrap() {
        if entry["node_id"] == id && entry["role"] == "claim" {
            entry["ordinal"] = renumber(&entry["ordinal"]);
        }
    }
    for member in ["temporal_bindings", "temporal_clause_names"] {
        let rows = wire[member].as_array_mut().unwrap();
        for row in rows.iter_mut() {
            row["occurrence"] = renumber(&row["occurrence"]);
        }
        rows.sort_by_key(|row| row["occurrence"].as_u64());
    }
    // Only the owning claim ordinals change; expression occurrences and
    // captured source facts retain their original associations.
    let uses = wire["checked_term_data"]["use_locations"]
        .as_array_mut()
        .expect("the emitted twins retain consuming-use rows");
    assert!(
        uses.iter().all(|row| row["root"]["declaration"] == id),
        "the twins share the only owning clause"
    );
    assert_eq!(
        uses.iter()
            .map(|row| row["root"]["occurrence"].as_u64().expect("claim ordinal"))
            .collect::<std::collections::BTreeSet<_>>(),
        map.iter()
            .map(|(old, _)| *old)
            .collect::<std::collections::BTreeSet<_>>(),
        "both original owning claim occurrences have genuine use rows"
    );
    for row in uses.iter_mut() {
        row["root"]["occurrence"] = renumber(&row["root"]["occurrence"]);
    }
    // Stable sorting moves whole claim groups, preserving each slot's visits.
    uses.sort_by_key(|row| row["root"]["occurrence"].as_u64());
    // FSpec FR-825: a requirement row's claim is one of its node's
    // occurrences, and the rows of one claim node, contiguous in package
    // order, are ordered by occurrence role, then ordinal, then kind.
    if let Some(rows) = wire
        .get_mut("requirement_items")
        .and_then(Value::as_array_mut)
    {
        let clause_rows: Vec<usize> = (0..rows.len())
            .filter(|&at| rows[at]["claim"]["node"] == id)
            .collect();
        for &at in &clause_rows {
            let occurrence = &mut rows[at]["claim"]["occurrence"];
            if occurrence["role"] == "claim" {
                occurrence["ordinal"] = renumber(&occurrence["ordinal"]);
            }
        }
        if let (Some(&first), Some(&last)) = (clause_rows.first(), clause_rows.last()) {
            let order = |row: &Value| {
                (
                    row["claim"]["occurrence"]["role"]
                        .as_str()
                        .map(str::to_owned),
                    row["claim"]["occurrence"]["ordinal"].as_u64(),
                    row["kind"].as_str().map(str::to_owned),
                )
            };
            rows[first..=last].sort_by_key(order);
        }
    }
    let bytes = crate::emit::tests::wire_bytes(&wire).expect("the wire encodes");
    (bytes, wire)
}

/// FR-515-AC-20 (TC-1310 row 20): twins of one node whose `occurrences`
/// array runs ordinal 7 then 3 while the lock's rows ascend 3 then 7, with
/// different clock configurations, read through the reader: `clock_of`
/// returns the row keyed by each ordinal and `clock()` is `None`.
#[trace("FR-515-AC-20", "TC-1310")]
#[test]
fn twin_clock_rows_pair_by_key_and_not_by_position() {
    let compiled = compile_with(&twins(["First", "Second"]), &authority);
    // First (ordinal 0) becomes ordinal 7, Second (ordinal 1) ordinal 3.
    let (bytes, wire) = renumbered(&compiled, [(0, 7), (1, 3)]);
    let package = admit_bytes(&bytes, &wire);
    let [node] = clause_ids(&package).try_into().expect("one shared node");
    let view = temporal_subject(&package, &node).expect("the twins read");

    let ordinals: Vec<_> = view.occurrences().iter().map(|o| o.ordinal).collect();
    assert_eq!(ordinals, [7, 3], "the node's own order");
    let rows = package.temporal_bindings().expect("rows");
    assert_eq!(
        rows.iter().map(|row| row.occurrence).collect::<Vec<_>>(),
        [3, 7],
        "the lock's order"
    );
    assert_eq!(view.clock(), None, "several occurrences");
    let [seven, three] = view.occurrences() else {
        panic!("two occurrences");
    };
    assert_eq!(
        sequence_authority(view.clock_of(three).expect("ordinal 3")),
        "authority-Second"
    );
    assert_eq!(
        sequence_authority(view.clock_of(seven).expect("ordinal 7")),
        "authority-First"
    );
    // A pairing by position would give the first occurrence the first row.
    assert_ne!(
        view.clock_of(seven).map(sequence_authority),
        Some(sequence_authority(&rows[0]))
    );
    let missing = crate::checked_views::ClauseOccurrence {
        ordinal: 5,
        ..seven.clone()
    };
    assert_eq!(view.clock_of(&missing), None);
}

/// FR-515-AC-23 (TC-1310 row 23, the view's part): `formula_graph()` lists
/// every formula node with the positions of its operands, while `formula()`
/// lists the same nodes without the edges, as AC-3 states.
#[trace("FR-515-AC-23", "FR-515-AC-3", "TC-1310")]
#[test]
fn the_formula_graph_lists_each_node_with_its_operand_positions() {
    let compiled = compile(&unit(
        EVENT,
        &declared("Due", "always[0,30] holds(c.versionNumber <= 1)"),
    ));
    let package = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let [node] = clause_ids(&package).try_into().expect("one clause");
    let view = temporal_subject(&package, &node).unwrap();
    let graph: Vec<_> = view
        .formula_graph()
        .iter()
        .map(|used| (used.operation, used.operands.clone()))
        .collect();
    assert_eq!(
        graph,
        [
            ("filament.op.temporal.always", vec![1]),
            ("filament.op.temporal.holds", vec![]),
        ]
    );
    assert_eq!(
        view.formula()
            .iter()
            .map(|used| used.operation)
            .collect::<Vec<_>>(),
        ["filament.op.temporal.always", "filament.op.temporal.holds"]
    );

    let compiled = compile(&unit(
        EVENT,
        &declared(
            "Three",
            "always[0,5] (holds(c.versionNumber >= 11) and holds(c.versionNumber >= 12) \
             and holds(c.versionNumber >= 13))",
        ),
    ));
    let package = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let [node] = clause_ids(&package).try_into().expect("one clause");
    let view = temporal_subject(&package, &node).unwrap();
    let graph: Vec<_> = view
        .formula_graph()
        .iter()
        .map(|used| (used.operation, used.operands.clone()))
        .collect();
    assert_eq!(
        graph,
        [
            ("filament.op.temporal.always", vec![1]),
            ("filament.op.temporal.and", vec![2, 5]),
            ("filament.op.temporal.and", vec![3, 4]),
            ("filament.op.temporal.holds", vec![]),
            ("filament.op.temporal.holds", vec![]),
            ("filament.op.temporal.holds", vec![]),
        ]
    );
}

/// The `holds` atoms of a clause with a guard that reads the trigger binder:
/// one reads a capture, one reads only `over`, one reads neither, one reads
/// `over` and the capture.
fn atoms(order: [usize; 4]) -> String {
    let atoms = [
        "holds(n >= 1)",
        "holds(c.versionNumber <= 5)",
        "holds(true)",
        "holds(c.versionNumber >= n)",
    ];
    let [a, b, c, d] = order.map(|index| atoms[index]);
    unit(
        EVENT,
        &declared_on(
            "Due",
            "on each (q: Config::ConfigVersion) when (q.versionNumber >= 2)",
            &format!(
                "capture n: Int[0, 1000] = c.versionNumber; always[0,5] ({a} and {b} and {c} and {d})"
            ),
        ),
    )
}

fn bound(unit: &str) -> Vec<bool> {
    let compiled = compile(unit);
    let package = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let [node] = clause_ids(&package).try_into().expect("one clause");
    let view = temporal_subject(&package, &node).unwrap();
    assert_eq!(view.predicate_leaves().len(), 4, "the guard is no atom");
    instance_bound_atoms(&view).expect("the clause reads")
}

/// FR-515-AC-22 (TC-1310 row 22): the instance-bound atoms are derived from
/// the checked predicate's binders, by formula order: the atom reading a
/// capture and the one reading `over` and a capture are bound, the one
/// reading only `over` and the one reading neither are not, the guard has no
/// index, and swapping the formula order of the first two atoms moves the
/// indices with them.
#[trace("FR-515-AC-22", "TC-1310")]
#[test]
fn instance_bound_atoms_are_derived_by_formula_order() {
    assert_eq!(bound(&atoms([0, 1, 2, 3])), [true, false, false, true]);
    assert_eq!(bound(&atoms([1, 0, 2, 3])), [false, true, false, true]);
}

/// FR-532-AC-11: aggregate capture dependence survives package reading.
#[trace("FR-532-AC-11", "FR-516-AC-47")]
#[test]
fn aggregate_formula_graph_retains_members_and_capture_binding() {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"{EVENT}\";\n\
         temporal Due using t over (e: Int[0, 9]) clock \"events\" on origin {{\
           capture n: Int[0, 9] = e; always[0,5] (sum of n over past[0,2] <= 15)\
         }}\n"
    );
    let compiled = compile(&source);
    let package = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let node = clause_ids(&package).pop().expect("one temporal clause");
    let view = temporal_subject(&package, &node).expect("aggregate is a readable formula atom");
    let aggregate = view
        .formula_graph()
        .iter()
        .find(|entry| entry.kind() == Some(crate::checked_views::FormulaOperation::Aggregate))
        .expect("one aggregate atom");
    let filament_contract_model::CheckedTerm::Aggregate { members, .. } =
        aggregate.aggregate.unwrap()
    else {
        panic!("aggregate bindings");
    };
    let names = members
        .iter()
        .filter_map(|member| match member {
            filament_contract_model::CheckedTerm::Binding { name, .. } => Some(name.as_ref()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        names.join(","),
        "kind,value,window_kind,lower,upper,min_count,comparison,threshold"
    );
    assert_eq!(
        instance_bound_atoms(&view).expect("aggregate binder scan"),
        [true]
    );
}

#[trace("FR-531-AC-68", "FR-255-AC-50")]
#[test]
fn consuming_producer_has_one_exact_caller_allowance_for_all_roots() {
    use fsl_foundation::Setting;
    #[derive(Default)]
    struct Spend {
        work: u64,
        storage: u64,
    }
    impl EmitProbe for Spend {
        fn event(&mut self, _: EmitProbeEvent<'_>) {}
        fn use_location_spend(&mut self, work: u64, storage: u64) {
            self.work = work;
            self.storage = storage;
        }
    }
    let declarations = format!(
        "{}\n{}",
        declared(
            "First",
            "holds(c.versionNumber = 2) and holds(c.versionNumber = 2)"
        ),
        declared("Second", "eventually[0,1] holds(c.versionNumber = 2)")
    );
    let text = unit(EVENT, &declarations);
    let run = |limits: EmitLimits, probe: &mut Spend| {
        // A new owner bypasses complete-emission reuse on every boundary.
        let cancel = filament_exact::Cancel::new();
        let (graph, owner) = prepared_graph(&text, limits, &cancel)?;
        let selections = graph
            .checked()
            .temporal_clauses()
            .iter()
            .map(|node| {
                crate::emit::temporal_clock_selection(
                    graph.source().clone(),
                    crate::emit::tests::temporal_span(&graph, node),
                    fixture_clock(node.clause().profile()).expect("supported clock"),
                )
            })
            .collect::<Vec<_>>();
        let package = crate::link_prepared(graph, owner)?;
        let graph = package.checker_record();
        let mut owner = crate::UseEmissionBudget::from_shared(Arc::clone(
            crate::test_support::source_use_owner_for_test(&package)
                .expect("original owner"),
        ));
        emit_package_nodes(
            &package,
            |location| graph.region(location),
            |_| None,
            &cancel,
            EmitPackagePlan {
                decodes: &ir_decodes,
                temporal_selections: &selections,
                limits,
                accounting_policy: AccountingPolicy::V1,
            },
            false,
            None,
            probe,
            Some(&mut owner),
        )
    };
    let mut measured = Spend::default();
    let (expected, _) =
        run(EmitLimits::fixture(), &mut measured).expect("measure a complete emission");
    assert!(measured.work > 1 && measured.storage > 1);
    let exact = EmitLimits::fixture().with_use_location_limits(measured.work, measured.storage);
    let (actual, _) = run(exact, &mut Spend::default()).expect("both exact allowances admit");
    assert_eq!(actual.package().bytes(), expected.package().bytes());
    for (setting, work, storage, bound) in [
        (
            Setting::EmitUseLocationWorkUnits,
            measured.work - 1,
            measured.storage,
            measured.work - 1,
        ),
        (
            Setting::EmitUseLocationStorage,
            measured.work,
            measured.storage - 1,
            measured.storage - 1,
        ),
        (Setting::EmitUseLocationWorkUnits, 0, measured.storage, 0),
        (Setting::EmitUseLocationStorage, measured.work, 0, 0),
    ] {
        let refusal = run(
            EmitLimits::fixture().with_use_location_limits(work, storage),
            &mut Spend::default(),
        )
        .expect_err("the shared operation allowance denies");
        let (native, _) = refusal.native_use_charge().expect("original owner charge");
        let EmitRefusal::UseLocationLimit { limit, .. } = refusal else {
            panic!("typed producer limit: {refusal:?}");
        };
        assert_eq!(limit.setting(), setting);
        assert_eq!(limit.configured_bound(), bound);
        assert!(limit.actual() > u128::from(bound));
        assert!(
            native.amount > 0,
            "original first unpaid charge is retained"
        );
        assert_eq!(
            native.kind,
            if setting == Setting::EmitUseLocationWorkUnits {
                filament_contract_model::NativeJoinChargeKind::Work
            } else {
                filament_contract_model::NativeJoinChargeKind::Storage
            }
        );
    }
    let defaults = EmitLimits::new(123);
    assert_eq!(
        defaults.use_location_work_units,
        fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS
    );
    assert_eq!(
        defaults.use_location_storage,
        fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE
    );
}

#[trace("FR-531-AC-69")]
#[test]
fn consuming_use_source_preserves_current_setup_accounting_boundary() {
    use crate::occurrence_source::{use_source, UseSourceCoordinate, UseSourceRefusal};
    use filament_contract_model::{
        CheckedUseLocationRoot, CheckedUseLocationSlot, NativeJoinBudget,
    };
    let compiled = compile(&unit(
        EVENT,
        &declared("ExactUse", "holds(c.versionNumber = 2)"),
    ));
    let admitted = admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
    let row = compiled.wire["checked_term_data"]["use_locations"][0].clone();
    let root: CheckedUseLocationRoot = serde_json::from_value(row["root"].clone()).unwrap();
    let mut original = NativeJoinBudget::new(10_000_000, 10_000_000);
    let source = use_source(
        &admitted,
        UseSourceCoordinate {
            root: &root,
            visit: 0,
        },
        &mut original,
    )
    .expect("admitted row selection uses original allowance");
    assert_eq!(
        source.region.start() as u64,
        row["region"]["start"].as_u64().unwrap()
    );
    let before = original.consumed();
    let again = use_source(
        &admitted,
        UseSourceCoordinate {
            root: &root,
            visit: 0,
        },
        &mut original,
    )
    .unwrap();
    assert_eq!(source, again);
    assert!(
        original.consumed().work > before.work,
        "same original ledger retains cumulative work"
    );
    let mut missing = root.clone();
    missing.slot = CheckedUseLocationSlot::Capture { index: u64::MAX };
    for _ in 0..2 {
        let before = original.consumed().work;
        assert!(matches!(
            use_source(
                &admitted,
                UseSourceCoordinate {
                    root: &missing,
                    visit: 0
                },
                &mut original
            ),
            Err(UseSourceRefusal::Source(
                crate::occurrence_source::OccurrenceSourceRefusal::Use(
                    filament_contract_model::CheckedUseLocationReadError::MissingRow
                )
            ))
        ));
        assert!(
            original.consumed().work > before,
            "missing-row scans stay on the same original ledger"
        );
    }
    use crate::AnalysisView;
    let view = crate::BarePackage::new(&admitted);
    let before = original.consumed();
    for _ in 0..2 {
        assert!(matches!(
            view.use_location_cursor(&root, &mut original),
            Err(UseSourceRefusal::SetupAccountingUnavailable {
                followup: "QSL-3930"
            })
        ));
        assert_eq!(
            original.consumed(),
            before,
            "unavailable reconstruction never enters the provider or creates uncertain spend"
        );
    }
}

/// FSpec FR-322 "Authored temporal interval members" (FR-531-AC-65): a
/// written `always[0,3]` interval emits one source-map pair at its operator
/// occurrence and one interval-use row, and strict admission accepts both.
#[trace("FR-531-AC-65")]
#[test]
fn an_authored_interval_emits_its_pair_and_its_interval_row() {
    let compiled = compile(&unit(
        EVENT,
        &declared("Window", "always[0,3] holds(c.versionNumber = 2)"),
    ));
    let pairs: Vec<_> = compiled.wire["source_map"]
        .as_array()
        .expect("source map")
        .iter()
        .filter_map(|entry| entry.get("temporal_intervals"))
        .filter(|pairs| !pairs.is_null())
        .collect();
    assert_eq!(pairs.len(), 1, "one authored interval: {pairs:?}");
    let pair = &pairs[0][0];
    assert!(pair["region"]["end"].as_u64() > pair["region"]["start"].as_u64());
    let rows = compiled.wire["checked_term_data"]["use_locations"]
        .as_array()
        .expect("complete producer channel");
    let interval_rows = rows
        .iter()
        .filter(|row| row["root"]["slot"]["kind"] == "temporal_interval")
        .count();
    assert_eq!(interval_rows, 1, "one interval-use row");
    admit_bytes(compiled.emission.package().bytes(), &compiled.wire);
}
