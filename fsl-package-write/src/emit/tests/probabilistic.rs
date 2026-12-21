// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-740: a checked random parameter, workload, delay and reward are emitted
//! as `probabilistic` nodes; a declaration that cannot be written is refused
//! at emission, with its locus, rather than written without it. FR-498: a
//! probabilistic claim is emitted as its own `claim`/`probabilistic_claim`
//! node and sidecar row.

use super::admission_corpus::config_version_unit;
use super::*;
use filament_semantic_value::checking::CheckMode;
use fsl_semantics::check::StateModelAssembly;

/// The ConfigVersion unit with a workload and a reward on `attemptUpdate`.
fn probabilistic_package() -> CheckedPackage {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = format!(
        "{}workload Steady on Config {{ weight ConfigVersion::attemptUpdate = 1; }}\n\
         reward cost on ConfigVersion::attemptUpdate = 1;\n",
        config_version_unit::unit_text()
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    assert!(!graph.checked().probabilistic_model().workloads().is_empty());
    CheckedPackage::link(graph)
}

/// The ConfigVersion unit with `declarations` appended.
pub(super) fn reward_package(declarations: &str) -> CheckedPackage {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = format!("{}{declarations}\n", config_version_unit::unit_text());
    check_linked_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"))
}

/// The ConfigVersion unit with `weights` written in a workload `Steady`.
pub(super) fn workload_package(weights: &str) -> CheckedPackage {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = format!(
        "{}workload Steady on Config {{ {weights} }}\n",
        config_version_unit::unit_text()
    );
    check_linked_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"))
}

/// The ConfigVersion unit under the event-position profile `ev`, with
/// `declarations` appended in order.
pub(super) fn claims_package(declarations: &[&str]) -> CheckedPackage {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n",
    );
    let unit = format!("{unit}{}\n", declarations.join("\n"));
    check_linked_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"))
}

/// [`claims_package`] for intervalless claims, linked without an original
/// source operation so the uncached raw emission route measures it.
pub(super) fn claims_package_plain(declarations: &[&str]) -> CheckedPackage {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n",
    );
    let unit = format!("{unit}{}\n", declarations.join("\n"));
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    CheckedPackage::link(graph)
}

/// The ConfigVersion fixture with the Boolean fields used by QSL-2656's
/// two same-path conditional expressions.
fn repeated_operand_claims_package(declarations: &[&str]) -> (CheckedPackage, Vec<u8>) {
    let mut document: Value = serde_json::from_str(config_version_unit::DOMAIN_PACKAGE)
        .expect("the ConfigVersion fixture is JSON");
    let config = "ix://example/config-version/ConfigVersion";
    let config_type = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == config)
        .expect("ConfigVersion");
    for name in ["ok", "done"] {
        let identity = format!("{config}/{name}");
        config_type["fields"]
            .as_array_mut()
            .expect("ConfigVersion fields")
            .push(json!({
                "identity": identity,
                "name": name,
                "typeRef": "ix://filament/native/Boolean",
                "presence": "required",
                "nullable": false,
                "defaultKind": "none",
                "multiplicity": {
                    "lower": 1,
                    "upper": 1,
                    "ordered": false,
                    "unique": true,
                },
                "origin": {
                    "generated": {
                        "generatorIdentity": identity,
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [identity],
                    }
                },
            }));
    }
    let document = serde_json::to_vec(&document).expect("the model stays JSON");
    let packages = crate::emit::tests::model_input([document.as_slice()])
        .expect("the extended model is admitted");
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n",
    );
    let unit = format!("{unit}{}\n", declarations.join("\n"));
    let package = check_linked_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
    )
    .unwrap_or_else(|refusals| panic!("the repeated-operand claims check: {refusals:?}"));
    (package, document)
}

/// `probabilistic name ... { probability >= threshold [ holds(true) ] }`.
pub(super) fn claim(name: &str, threshold: &str) -> String {
    format!(
        "probabilistic {name} using ev on Config under every scheduler on origin \
         {{ probability >= {threshold} [ holds(true) ] }}"
    )
}

fn claim_each(name: &str, threshold: &str) -> String {
    format!(
        "probabilistic {name} using ev on Config under every scheduler \
         on each (m: Config::ConfigVersion) \
         {{ probability >= {threshold} [ holds(true) ] }}"
    )
}

/// Each checked claim's emitted `{declaration, occurrence}`, as wire JSON,
/// by the label of the claim content it was declared with.
fn identities(package: &CheckedPackage, labels: &[(&str, &str)]) -> Vec<(String, Value)> {
    package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .zip(labels)
        .map(|(claim, (label, _))| {
            let occurrence = claim
                .occurrence()
                .expect("an assembled claim has an identity");
            let row = filament_contract_model::CheckedProbabilisticClaim {
                declaration: checked_node_id_of(occurrence.node()),
                occurrence: checked_occurrence(occurrence.origin()).expect("a claim occurrence"),
            };
            ((*label).to_owned(), serde_json::to_value(row).unwrap())
        })
        .collect()
}

/// The `probabilistic_claims` rows of `package` as the wire carries them.
fn raw_claim_rows(package: &CheckedPackage) -> Vec<Value> {
    let emission = emit_checked(package).expect("a claim-only package emits");
    wire(&emission)["checked_term_data"]["probabilistic_claims"]
        .as_array()
        .expect("the claims are carried")
        .clone()
}

/// The emitted `probabilistic_claims` rows, and each `claim` node's form and
/// occurrences by node id.
fn emitted_claims(package: &CheckedPackage) -> (Vec<Value>, Vec<(Value, Value)>) {
    emitted_claims_with_document(package, config_version_unit::DOMAIN_PACKAGE.as_bytes())
}

fn emitted_claims_with_document(
    package: &CheckedPackage,
    document: &[u8],
) -> (Vec<Value>, Vec<(Value, Value)>) {
    let emission = emit_checked(package).expect("a claim-only package emits");
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    let read = read_with(&emission, &evidence);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let wire = wire(&emission);
    // An operand index names a position, so ids compare through their
    // resolved form (FSpec FR-322 "Operand index segments").
    let rows: Vec<Value> = wire["checked_term_data"]["probabilistic_claims"]
        .as_array()
        .expect("the claims are carried")
        .iter()
        .map(|row| {
            let mut row = row.clone();
            row["declaration"] = resolved_id(&wire, &row["declaration"], 8);
            row
        })
        .collect();
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("the graph has nodes")
        .iter()
        // FSpec FR-825: the package also carries `claim`/`operation_contract`
        // record nodes for the unit's operations; only the probabilistic
        // claims are this helper's subject.
        .filter(|node| {
            node["node_tag"] == "claim" && node["semantic_form"] == "probabilistic_claim"
        })
        .map(|node| {
            (
                resolved_id(&wire, &node["node_id"], 8),
                node["occurrences"].clone(),
            )
        })
        .collect();
    (rows, nodes)
}

/// FR-186 "Outputs", FR-498: a package whose only probabilistic declaration
/// is a checked claim is emitted with the claim's node; one that also
/// declares a reward after it is emitted with the reward's node too.
#[trace("TC-621", "FR-186-AC-5")]
#[test]
fn a_checked_claim_and_a_reward_are_both_emitted() {
    let package = claims_package(&[&claim("Stable", "0.5")]);
    assert_eq!(package.checked().probabilistic_model().claims().len(), 1);
    let (rows, nodes) = emitted_claims(&package);
    assert_eq!((rows.len(), nodes.len()), (1, 1));

    let package = claims_package(&[
        &claim("Stable", "0.5"),
        "reward cost on ConfigVersion::attemptUpdate = 1;",
    ]);
    let (rows, nodes) = emitted_claims(&package);
    assert_eq!((rows.len(), nodes.len()), (1, 1));
    let emission = emit_checked(&package).expect("the reward emits beside the claim");
    let wire = wire(&emission);
    assert_eq!(
        super::owners::node_where(&wire, "probabilistic", "reward").len(),
        1
    );
}

/// FR-186 Activation and FR-498: the checked package retains the `on each`
/// claim as one declaration whose activation ranges over its population.
#[trace("TC-2166", "FR-186-AC-8")]
#[test]
fn probabilistic_on_each_emits_per_member() {
    let package = claims_package(&[&claim_each("PerVersion", "0.5")]);
    let [checked] = package.checked().probabilistic_model().claims() else {
        panic!("one checked claim per source declaration");
    };
    assert!(
        checked.activation().is_each(),
        "activation is carried by the checked claim"
    );
    let (rows, nodes) = emitted_claims(&package);
    assert_eq!((rows.len(), nodes.len()), (1, 1));
}

/// FR-498 (TC-1288): two claims sharing a name, and a third, emit one
/// `claim`/`probabilistic_claim` node with one `claim` occurrence and one
/// matching row each, rows in structural order. Permuting the declarations
/// keeps each claim's `{declaration, occurrence}`; the checked claim
/// exposes the row's identity; renaming a claim changes its identity, and
/// two identically written claims are still two declarations.
#[trace("FR-498-AC-1", "FR-498-AC-2", "FR-498-AC-4", "TC-1288")]
#[test]
fn probabilistic_claim_identity_survives_reordering() {
    let declared = [
        ("PC-01", claim("Stable", "0.5")),
        ("PC-02", claim("Steady", "0.25")),
        ("PC-03", claim("Other", "0.5")),
    ];
    let emit = |order: &[usize]| {
        let labels: Vec<(&str, &str)> = order
            .iter()
            .map(|&at| (declared[at].0, declared[at].1.as_str()))
            .collect();
        let texts: Vec<&str> = labels.iter().map(|(_, text)| *text).collect();
        let package = claims_package(&texts);
        let mut identities = identities(&package, &labels);
        let (rows, nodes) = emitted_claims(&package);
        // One node, one `claim` occurrence and one row per claim, and the
        // checked claim exposes exactly its row.
        assert_eq!((rows.len(), nodes.len()), (3, 3));
        for (_, identity) in &identities {
            assert_eq!(rows.iter().filter(|row| *row == identity).count(), 1);
            let (_, occurrences) = nodes
                .iter()
                .find(|(node, _)| *node == identity["declaration"])
                .expect("the row names an emitted claim node");
            let occurrences = occurrences.as_array().unwrap();
            assert_eq!(occurrences.len(), 1);
            assert_eq!(occurrences[0], identity["occurrence"]);
        }
        let mut sorted = rows.clone();
        sorted.sort_by_key(|row| {
            let id = &row["declaration"];
            (
                id["package"].to_string(),
                id["path"].to_string(),
                id["ordinal"].as_u64(),
            )
        });
        assert_eq!(rows, sorted, "rows are in structural order");
        identities.sort_by(|left, right| left.0.cmp(&right.0));
        (identities, rows, raw_claim_rows(&package))
    };
    let (forward, forward_rows, forward_raw) = emit(&[0, 1, 2]);
    let (reversed, reversed_rows, reversed_raw) = emit(&[2, 1, 0]);
    let (shuffled, _, _) = emit(&[1, 2, 0]);
    assert_eq!(forward, reversed, "each claim keeps its identity");
    assert_eq!(forward, shuffled, "each claim keeps its identity");
    assert_eq!(forward_rows, reversed_rows, "the rows resolve identically");
    assert_eq!(forward_raw, reversed_raw, "the rows are byte-identical");
    assert_ne!(
        forward[0].1, forward[1].1,
        "distinct names are distinct claims"
    );
    // Each name is its own path, so each claim is the first of its name.
    assert_eq!(forward[1].1["declaration"]["ordinal"], 0, "Steady@0.25");
    assert_eq!(forward[0].1["declaration"]["ordinal"], 0, "Stable@0.5");

    // Renaming a claim changes its identity and no other claim's.
    let renamed = claims_package(&[
        &claim("Stable", "0.5"),
        &claim("Steady", "0.25"),
        &claim("Renamed", "0.5"),
    ]);
    let renamed = identities(&renamed, &[("PC-01", ""), ("PC-02", ""), ("PC-03", "")]);
    assert_eq!(renamed[..2], forward[..2]);
    assert_ne!(renamed[2].1, forward[2].1);

    // Two identically written claims with distinct names are two
    // declarations.
    let twins = claims_package(&[&claim("Stable", "0.5"), &claim("Steady", "0.5")]);
    let twins = identities(&twins, &[("a", ""), ("b", "")]);
    assert_ne!(twins[0].1, twins[1].1);
    let (rows, nodes) = emitted_claims(&claims_package(&[
        &claim("Stable", "0.5"),
        &claim("Steady", "0.5"),
    ]));
    assert_eq!((rows.len(), nodes.len()), (2, 2));
}

/// FR-498-AC-1: same-path expression nodes retain repeated operand
/// positions, so changing declaration order cannot swap their ordinals or
/// alter the claims' checked identities.
#[trace("TC-1288", "FR-498-AC-1")]
#[test]
fn probabilistic_claims_with_repeated_expression_operands_keep_identity_when_reordered() {
    let claims = [
        ("RepeatedTrue", "if s.ok then s.ok else s.done"),
        ("RepeatedFalse", "if s.ok then s.done else s.done"),
    ];
    let declaration = |(name, expression): (&str, &str)| {
        format!(
            "probabilistic {name} using ev on Config over (s: Config::ConfigVersion) \
             under every scheduler on origin \
             {{ probability >= 0.5 [ always[0,2] holds({expression}) ] }}"
        )
    };
    let emit = |order: &[usize]| {
        let sources: Vec<_> = order.iter().map(|&at| declaration(claims[at])).collect();
        let labels: Vec<_> = order
            .iter()
            .zip(&sources)
            .map(|(&at, source)| (claims[at].0, source.as_str()))
            .collect();
        let (package, document) = repeated_operand_claims_package(
            &sources.iter().map(String::as_str).collect::<Vec<_>>(),
        );
        let mut ids = identities(&package, &labels);
        let (rows, nodes) = emitted_claims_with_document(&package, &document);
        assert_eq!((rows.len(), nodes.len()), (2, 2));
        ids.sort_by(|left, right| left.0.cmp(&right.0));
        (ids, rows)
    };

    let (forward, forward_rows) = emit(&[0, 1]);
    let (reversed, reversed_rows) = emit(&[1, 0]);
    assert_ne!(
        forward[0].1, forward[1].1,
        "the two claims retain distinct identities"
    );
    assert_eq!(forward, reversed, "each claim keeps its checked identity");
    assert_eq!(
        forward_rows, reversed_rows,
        "the rows remain byte-identical"
    );
}

/// FR-940-AC-9 (TC-3015): a second probabilistic claim named as an earlier
/// one is refused `ambiguous_declaration`/`ambiguous-name` at the second,
/// naming both; with the second renamed the unit checks and its package
/// carries one `claim_names` row per claim.
#[trace("FR-940-AC-9", "TC-3015")]
#[test]
fn a_second_same_named_probabilistic_claim_is_ambiguous() {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n",
    );
    let unit = format!(
        "{unit}{}\n{}\n",
        claim("Stable", "0.5"),
        claim("Stable", "0.25")
    );
    let refusals = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .map(|_| ())
        .expect_err("two claims named Stable are ambiguous");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    let fsl_semantics::check::CheckCause::AmbiguousName { name, loci } = &*refusal.cause else {
        panic!("ambiguous-name: {refusal:?}");
    };
    assert_eq!(name, "Stable");
    assert_eq!(loci.len(), 2, "names both declarations");
    assert_eq!(loci[1], refusal.location, "located at the second");
    assert_ne!(loci[0], loci[1]);

    let package = claims_package(&[&claim("Stable", "0.5"), &claim("Other", "0.25")]);
    let wire = wire(&emit_checked(&package).expect("the package emits"));
    let names: Vec<&str> = wire["claim_names"]
        .as_array()
        .expect("claim_names rows")
        .iter()
        .filter_map(|row| row["name"].as_str())
        .collect();
    for declared in ["Stable", "Other"] {
        let rows = names.iter().filter(|name| **name == declared).count();
        assert_eq!(rows, 1, "one claim_names row for {declared}: {names:?}");
    }
}

/// The emission of `package` read back by the strict reader with `document`
/// as its domain package evidence, and the emitted wire.
fn emit_and_read(package: &CheckedPackage, document: &[u8]) -> (Value, Read) {
    let emission = emit_checked(package)
        .unwrap_or_else(|refusal| panic!("a probabilistic package emits: {refusal:?}"));
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    let read = read_with(&emission, &evidence);
    (wire(&emission), read)
}

/// TC-2062 (FR-740-AC-1, FR-185-AC-7): a checked workload and reward are
/// emitted as FSpec FR-640 `probabilistic`/`workload` and
/// `probabilistic`/`reward` nodes, each with one `declaration` occurrence,
/// and the strict reader admits the package.
#[trace("TC-2062", "FR-740-AC-1")]
#[trace("TC-2062", "FR-185-AC-7")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[test]
fn a_workload_and_a_reward_are_emitted_as_probabilistic_nodes() {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let (wire, read) = emit_and_read(&probabilistic_package(), document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let [workload] = super::owners::node_where(&wire, "probabilistic", "workload")[..] else {
        panic!("one workload node");
    };
    let [reward] = super::owners::node_where(&wire, "probabilistic", "reward")[..] else {
        panic!("one reward node");
    };
    for node in [workload, reward] {
        assert_eq!(
            node["occurrences"],
            json!([{"role": "declaration", "ordinal": 0}])
        );
    }
    let body = workload["body"].to_string();
    assert!(body.contains("Steady"), "{body}");
    assert!(body.contains("attemptUpdate"), "{body}");
    let body = reward["body"].to_string();
    assert!(body.contains("cost"), "{body}");
    assert!(body.contains("attemptUpdate"), "{body}");
}

/// The fixture model's document, and a unit with the random parameter
/// `attemptUpdate(n)` over `{ 3: 1, 1: 3 }`
pub(super) fn random_parameter_package() -> (Vec<u8>, CheckedPackage) {
    use super::abstraction::fixture;
    let document =
        crate::emit::tests::wire_bytes(&fixture::document()).expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {package:?};\n\
         random ConfigVersion::attemptUpdate(n) ~ {{ 3: 1, 1: 3 }};\n",
        package = fixture::PACKAGE,
    );
    let package = check_linked_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    (document, package)
}

/// The admitted package and source map of a verified read.
fn admitted_of(read: Read) -> (Arc<CheckedPackageV2>, Vec<CheckedSourceMapEntry>) {
    let Read::Verified { admitted, .. } = read else {
        panic!("the strict reader admits the package: {read:?}");
    };
    let source_map = admitted.source_map().to_vec();
    (admitted, source_map)
}

/// The declaration region of `node` in `source_map`.
fn declaration_region(source_map: &[CheckedSourceMapEntry], node: &CheckedNodeId) -> (u64, u64) {
    let [entry] = source_map
        .iter()
        .filter(|entry| entry.node_id == *node && entry.role == CheckedOccurrenceRole::Declaration)
        .collect::<Vec<_>>()[..]
    else {
        panic!("one declaration entry for the node");
    };
    (entry.regions[0].start, entry.regions[0].end)
}

/// TC-2062 (FR-740-AC-1): a unit with a random parameter on
/// `attemptUpdate(n)` emits one `probabilistic`/`random_parameter` node
/// whose support keeps the declared order and weights, and the strict reader
/// admits it.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn a_random_parameter_is_emitted_and_read_back() {
    let (document, package) = random_parameter_package();
    let (wire, read) = emit_and_read(&package, &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let [random] = super::owners::node_where(&wire, "probabilistic", "random_parameter")[..] else {
        panic!("one random_parameter node");
    };
    let body = random["body"].to_string();
    assert!(body.contains("attemptUpdate"), "{body}");
    let three = body.find("\"3\"").expect("the support value 3 is carried");
    let one = body.find("\"1\"").expect("the support value 1 is carried");
    assert!(three < one, "the support keeps its declared order: {body}");
}

/// TC-2062 (FR-740-AC-1): the typed read of the emitted package gives the
/// random parameter `n` of `attemptUpdate` with its support in declared
/// order, its exact weights and probabilities, and the declaration's region.
#[trace("TC-2062", "FR-740-AC-1")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[test]
fn random_parameter_round_trips() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (document, package) = random_parameter_package();
    let [checked] = package.checked().probabilistic_model().random_parameters() else {
        panic!("one checked random parameter");
    };
    let (_, read) = emit_and_read(&package, &document);
    let (admitted, source_map) = admitted_of(read);
    let declaring = crate::wire_id::structural_id(
        &fsl_semantics::model::key::object_type_node_key(
            checked.operation().declaring_key().unwrap(),
            &bounds,
            &storage,
        )
        .expect("the declaring type has a node key"),
    );
    let reads = admitted.random_parameters(&declaring, checked.operation().name());
    let [read] = &reads[..] else {
        panic!("one random parameter read: {reads:?}");
    };
    assert_eq!(read.parameter, checked.parameter());
    let spelled = |rational: &filament_contract_model::CheckedRational| {
        format!("{}/{}", rational.numerator, rational.denominator)
    };
    let values: Vec<(Value, String, String)> = read
        .support
        .iter()
        .map(|row| {
            (
                serde_json::to_value(row.value).expect("a literal term")["value"].clone(),
                spelled(&row.weight),
                spelled(&row.probability),
            )
        })
        .collect();
    assert_eq!(
        values,
        [
            (json!("3"), "1/1".to_owned(), "1/4".to_owned()),
            (json!("1"), "3/1".to_owned(), "3/4".to_owned()),
        ]
    );
    for (row, checked) in read.support.iter().zip(checked.support()) {
        assert_eq!(
            spelled(&row.weight),
            format!(
                "{}/{}",
                integer_text(checked.weight().numerator()),
                integer_text(checked.weight().denominator())
            )
        );
        assert_eq!(
            spelled(&row.probability),
            format!(
                "{}/{}",
                integer_text(checked.probability().numerator()),
                integer_text(checked.probability().denominator())
            )
        );
    }
    let region = package
        .checker_record()
        .region(&fsl_semantics::check::declaration_location(
            checked.declared(),
        ))
        .expect("the declaration has a region");
    assert_eq!(
        declaration_region(&source_map, read.node),
        (region.start(), region.end())
    );
}

/// TC-2062 (FR-740-AC-1): the typed read of the emitted package gives the
/// workload `Steady` with the weight of the model's operation and the
/// declaration's region.
#[trace("TC-2062", "FR-740-AC-1")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[test]
fn workload_round_trips() {
    let (bounds, storage) = crate::emit::tests::execution();
    let package = workload_package("weight ConfigVersion::attemptUpdate = 1.5;");
    let [checked] = package.checked().probabilistic_model().workloads() else {
        panic!("one checked workload");
    };
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let (_, read) = emit_and_read(&package, document);
    let (admitted, source_map) = admitted_of(read);
    let [(operation, _)] = checked.operations() else {
        panic!("one weighted operation");
    };
    let model = crate::wire_id::structural_id(
        &fsl_semantics::model::key::object_type_node_key(
            operation.declaring_key().unwrap(),
            &bounds,
            &storage,
        )
        .expect("the model type has a node key"),
    );
    let reads = admitted.workloads(&model);
    let [read] = &reads[..] else {
        panic!("one workload read: {reads:?}");
    };
    assert_eq!(read.name, checked.name());
    let [weight] = &read.weights[..] else {
        panic!("one weight");
    };
    assert_eq!(
        (weight.declaring, weight.operation),
        (&model, operation.name())
    );
    assert_eq!(
        (&*weight.weight.numerator, &*weight.weight.denominator),
        ("3", "2")
    );
    let region = package
        .checker_record()
        .region(&fsl_semantics::check::declaration_location(
            checked.declared(),
        ))
        .expect("the declaration has a region");
    assert_eq!(
        declaration_region(&source_map, read.node),
        (region.start(), region.end())
    );
}

/// The records the package route reads back from the emission of `package`
/// over the domain package `document`: the emitted nodes, joined to the
/// selected domain package's view.
///
/// `units` names the units the domain package's operation types use: the
/// package route reads none from the bytes yet, so a package whose operations
/// type a unit supplies them (and is joined over S3's type environment).
fn read_back(
    package: &CheckedPackage,
    document: &[u8],
    units: &BTreeMap<String, filament_exact::UnitId>,
) -> filament_checked::model::probabilistic::CheckedProbabilisticModel {
    try_read_back(package, document, units, |_| {})
        .unwrap_or_else(|refusal| panic!("the records rebuild: {refusal}"))
}

/// [`read_back`] over the package nodes after `edit`, with the join's refusal
/// returned.
fn try_read_back(
    package: &CheckedPackage,
    document: &[u8],
    units: &BTreeMap<String, filament_exact::UnitId>,
    edit: impl FnOnce(&mut fsl_semantics::check::PackageProbabilistic),
) -> Result<
    filament_checked::model::probabilistic::CheckedProbabilisticModel,
    fsl_semantics::check::PackageProbabilisticRefusal,
> {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_semantics::model::observation::ModelSelections;
    let emission = emit_checked(package)
        .unwrap_or_else(|refusal| panic!("a probabilistic package emits: {refusal:?}"));
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    let (admitted, _) = admitted_of(read_with(&emission, &evidence));
    let mut rows_budget = V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let rows = crate::emit::identity_rows::identity_rows(&emission, &admitted, &mut rows_budget)
        .expect("the identity rows join the package");
    let mut join_budget = V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds());
    let bare = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &rows,
                equality: None,
            },
            &mut join_budget,
        )
        .expect("the bytes view admits its supply");
    let world = bare
        .world(&bounds, &storage)
        .expect("the declarations read");
    // The bare world cannot type an operation that names a unit (the package
    // route reads no unit names from the bytes yet), so such a package is
    // joined over S3's own type environment: the same declarations.
    let types = if units.is_empty() {
        world.types()
    } else {
        package.checker_record().scope().types()
    };
    let selections = crate::AnalysisView::model_selections(&bare);
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let model = fsl_semantics::model::state::StateModel::new(
        ModelSelections::new(&selections, &[]),
        types
            .checked_copy(&bounds, &storage)
            .expect("a type environment copy"),
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the selected packages re-admit");
    let operations = model
        .operation_table(units, &bounds, &storage)
        .expect("the operations type");
    let mut nodes = bare
        .probabilistic(&bounds, &storage)
        .expect("the nodes read");
    edit(&mut nodes);
    fsl_semantics::check::package_probabilistic_model(
        &model,
        &operations,
        &nodes,
        Vec::new(),
        &bounds,
        &storage,
    )
    .map(|(model, _)| model)
}

/// The accessor-visible content of an operation, which is all of it but the
/// `model` alias a package does not carry.
fn operation_content(
    operation: &filament_checked::model::task::ProbabilisticOperation,
) -> (
    &filament_checked::key::DeclarationKey,
    &filament_exact::EffectiveId,
    Option<&filament_checked::key::DeclarationKey>,
    &str,
) {
    (
        operation.key(),
        operation.declaring(),
        operation.declaring_key(),
        operation.name(),
    )
}

/// FSL FR-740, FSpec FR-640-AC-1: the records read back from the emitted
/// package are the S3 records: the same operations, positions, parameter
/// types, support values with their weights and probabilities, and
/// workload weights.
fn assert_reads_back_equal(
    package: &CheckedPackage,
    document: &[u8],
    units: &BTreeMap<String, filament_exact::UnitId>,
) {
    let checked = package.checked().probabilistic_model();
    let read = read_back(package, document, units);
    assert_eq!(
        read.random_parameters().len(),
        checked.random_parameters().len()
    );
    assert_eq!(read.workloads().len(), checked.workloads().len());
    assert_eq!(read.delays().len(), checked.delays().len());
    for expected in checked.delays() {
        let found = read
            .delay(expected.operation().key())
            .unwrap_or_else(|| panic!("{} is read back", expected.operation().name()));
        assert_eq!(found, expected.distribution());
    }
    for expected in checked.random_parameters() {
        let found = read
            .random_parameter(expected.operation().key(), expected.parameter())
            .unwrap_or_else(|| panic!("{} is read back", expected.parameter()));
        assert_eq!(
            operation_content(found.operation()),
            operation_content(expected.operation())
        );
        assert_eq!(found.position(), expected.position());
        assert_eq!(found.value_type(), expected.value_type());
        assert_eq!(
            format!("{:?}", found.support()),
            format!("{:?}", expected.support())
        );
    }
    for expected in checked.workloads() {
        let found = read
            .workload(expected.name())
            .unwrap_or_else(|| panic!("{} is read back", expected.name()));
        assert_eq!(found.model_key(), expected.model_key());
        assert_eq!(found.operations().len(), expected.operations().len());
        for (expected, weight) in expected.operations() {
            let (found, read_weight) = found
                .operations()
                .iter()
                .find(|(operation, _)| operation.key() == expected.key())
                .expect("the operation is weighted");
            assert_eq!(operation_content(found), operation_content(expected));
            assert_eq!(read_weight, weight);
        }
    }
}

/// FSL FR-740: an integer-valued random parameter reads back as S3's record.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn a_random_parameter_reads_back_as_the_s3_record() {
    let (document, package) = random_parameter_package();
    assert_reads_back_equal(&package, &document, &BTreeMap::new());
}

/// FSL FR-740: a workload reads back as S3's record, with a weight that is
/// not an integer.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn a_workload_reads_back_as_the_s3_record() {
    let package = workload_package("weight ConfigVersion::attemptUpdate = 1.5;");
    assert_reads_back_equal(
        &package,
        config_version_unit::DOMAIN_PACKAGE.as_bytes(),
        &BTreeMap::new(),
    );
}

/// FSL FR-740: an enum-valued random parameter is emitted with an `enum`
/// support literal typed at the enumeration and naming each case, and the
/// strict reader admits it.
#[trace("TC-2062")]
#[test]
fn an_enum_valued_random_parameter_is_emitted_and_read_back() {
    use super::variant_types::fixture;
    let document = serde_json::to_vec(&fixture::document()).expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {package:?};\n\
         random Account::promote(t) ~ {{ M::Tier::Standard: 3, M::Tier::Gold: 1 }};\n",
        package = fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let (wire, read) = emit_and_read(&CheckedPackage::link(graph), &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let [random] = super::owners::node_where(&wire, "probabilistic", "random_parameter")[..] else {
        panic!("one random_parameter node");
    };
    let rows = random["body"]["members"][3]["value"]["members"]
        .as_array()
        .expect("the support rows");
    let cases: Vec<_> = rows
        .iter()
        .map(|row| {
            let value = &row["members"][0]["value"];
            assert_eq!(value["value_kind"], "enum", "{value}");
            value["value"].clone()
        })
        .collect();
    assert_eq!(cases, [json!("Standard"), json!("Gold")]);
}

/// FSL FR-740: a Boolean-valued random parameter is emitted with `boolean`
/// support literals `true` and `false` at their exact weights, and the strict
/// reader admits it.
#[trace("TC-2062")]
#[test]
fn a_boolean_valued_random_parameter_is_emitted_and_read_back() {
    use super::abstraction::fixture;
    let mut model = fixture::document();
    let parameter = model["types"]
        .as_array_mut()
        .expect("the types")
        .iter_mut()
        .find(|declaration| declaration["identity"] == fixture::id("ConfigVersion"))
        .map(|declaration| &mut declaration["operations"][0]["params"][0])
        .expect("the first parameter of attemptUpdate");
    parameter["typeRef"] = json!("ix://filament/native/Boolean");
    let document = crate::emit::tests::wire_bytes(&model).expect("the model serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {package:?};\n\
         random ConfigVersion::attemptUpdate(n) ~ {{ true: 999, false: 1 }};\n",
        package = fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let (wire, read) = emit_and_read(&CheckedPackage::link(graph), &document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let [random] = super::owners::node_where(&wire, "probabilistic", "random_parameter")[..] else {
        panic!("one random_parameter node");
    };
    let rows = random["body"]["members"][3]["value"]["members"]
        .as_array()
        .expect("the support rows");
    let supports: Vec<_> = rows
        .iter()
        .map(|row| {
            let value = &row["members"][0]["value"];
            assert_eq!(value["value_kind"], "boolean", "{value}");
            (
                value["value"].clone(),
                row["members"][1]["value"]["value"].clone(),
            )
        })
        .collect();
    assert_eq!(
        supports,
        [(json!(true), json!("999")), (json!(false), json!("1"))]
    );
}

/// FSL FR-740: a quantity-valued random parameter reads back as S3's record,
/// each value in the unit of its parameter's type, and the strict reader
/// admits the unit node as the literal's type.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn a_quantity_valued_random_parameter_reads_back_as_the_s3_record() {
    use super::abstraction::fixture;
    let document = crate::emit::tests::wire_bytes(&fixture::quantity_document())
        .expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {package:?};\n\
         dimension Time;\n\
         unit ms : Time = rational(1, 1);\n\
         random Timer::wait(d) ~ {{ 3 ms: 1, 1 ms: 3 }};\n",
        package = fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let package = CheckedPackage::link(graph);
    assert!(matches!(
        package.checked().probabilistic_model().random_parameters()[0].support()[0]
            .value()
            .0,
        filament_exact::Value::Quantity(_)
    ));
    let filament_exact::Value::Quantity(first) =
        &package.checked().probabilistic_model().random_parameters()[0].support()[0]
            .value()
            .0
    else {
        unreachable!("a quantity support value");
    };
    let units = BTreeMap::from([("ms".to_owned(), first.unit().clone())]);
    assert_reads_back_equal(&package, &document, &units);
}

/// The unit over the `Base`/`Leaf` lineage domain package with `declarations`
/// appended, and the domain document.
fn lineage_package(declarations: &str) -> (Vec<u8>, CheckedPackage) {
    lineage_package_with_profiles("", declarations)
}

/// [`lineage_package`] with `profiles` declared before the model.
fn lineage_package_with_profiles(profiles: &str, declarations: &str) -> (Vec<u8>, CheckedPackage) {
    use super::abstraction::fixture;
    let document = crate::emit::tests::wire_bytes(&fixture::lineage_document())
        .expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {profiles}\n\
         model M = {package:?};\n\
         {declarations}\n",
        package = fixture::PACKAGE,
    );
    let package = check_linked_prepared(
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles"),
    )
    .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    (document, package)
}

/// FSpec FR-640 (FSL FR-740): a workload over two object types that share a
/// supertype is emitted on the one type whose supertype lineage declares
/// every weighted operation (`Leaf`, whose lineage holds `Base::op` and
/// `Leaf::step`), is admitted by the strict reader, and reads back as S3's
/// record.
#[trace("TC-2062", "FR-740-AC-1")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[test]
fn a_workload_over_two_types_with_a_shared_supertype_names_the_lineage_type() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (document, package) =
        lineage_package("workload Mixed on M { weight Base::op = 1; weight Leaf::step = 3; }");
    let [checked] = package.checked().probabilistic_model().workloads() else {
        panic!("one checked workload");
    };
    let leaf = checked
        .model_key()
        .expect("one type covers the model")
        .clone();
    assert!(leaf.node.ends_with("/Leaf"), "{leaf:?}");
    let (_, read) = emit_and_read(&package, &document);
    let (admitted, _) = admitted_of(read);
    let model = crate::wire_id::structural_id(
        &fsl_semantics::model::key::object_type_node_key(&leaf, &bounds, &storage)
            .expect("a node key"),
    );
    let reads = admitted.workloads(&model);
    let [workload] = &reads[..] else {
        panic!("one workload on Leaf: {reads:?}");
    };
    assert_eq!(
        workload
            .weights
            .iter()
            .map(|weight| (weight.operation, &*weight.weight.numerator))
            .collect::<Vec<_>>(),
        [("op", "1"), ("step", "3")]
    );
    assert_reads_back_equal(&package, &document, &BTreeMap::new());
}

/// FSpec FR-640 (FSL FR-740-AC-9): a workload over unrelated selected-package
/// types references the package root and reads back as S3's checked record.
#[trace("TC-2062", "FR-740-AC-9")]
#[test]
fn a_workload_over_unrelated_types_uses_the_selected_model_root() {
    let document = include_bytes!("../../../../fsl-conformance/cases/mixed-workload-package.json");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = {package:?};\n\
         workload Both on M {{ weight A::step = 1; weight B::step = 1; }}\n",
        package = "test/mixed-workload",
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    let package = CheckedPackage::link(graph);
    let (wire, read) = emit_and_read(&package, document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    assert_reads_back_equal(&package, document, &BTreeMap::new());

    let [workload] = super::owners::node_where(&wire, "probabilistic", "workload")[..] else {
        panic!("one workload node");
    };
    let [root] = super::owners::node_where(&wire, "model", "model_root")[..] else {
        panic!("one selected model root");
    };
    assert_eq!(
        workload["body"]["members"][0]["value"]["target"],
        root["node_id"]
    );
    let rows = workload["body"]["members"][2]["value"]["members"]
        .as_array()
        .expect("the workload rows");
    assert_eq!(rows.len(), 2);
    assert_eq!(
        rows.iter()
            .map(|row| row["members"][1]["value"]["value"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["step", "step"]
    );
    let declaring = rows
        .iter()
        .map(|row| row["members"][0]["value"].to_string())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(declaring.len(), 2, "the equal names have distinct owners");
}

/// TC-2062 (FR-740-AC-3, FSpec FR-640-AC-3): writing `Steady`'s weight
/// lines in another order emits byte-identical output, and a workload with a
/// weight of 0 is emitted with that weight.
#[trace("TC-2062", "FR-740-AC-3")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
fn workload_weight_order_changes_no_bytes_and_weight_zero_is_emitted() {
    let package = workload_package;
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let (zero, read) = emit_and_read(
        &package("weight ConfigVersion::attemptUpdate = 0;"),
        document,
    );
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let [workload] = super::owners::node_where(&zero, "probabilistic", "workload")[..] else {
        panic!("one workload node");
    };
    assert!(workload["body"].to_string().contains("\"0\""), "{workload}");

    // Two operations (`Base::op`, `Leaf::step`) with the weight lines written
    // in both orders.
    let ordered = |weights: &str| {
        let (_, package) = lineage_package(&format!("workload Mixed on M {{ {weights} }}"));
        emit_checked(&package).expect("the package emits")
    };
    let forward = ordered("weight Base::op = 1; weight Leaf::step = 3;");
    let reverse = ordered("weight Leaf::step = 3; weight Base::op = 1;");
    assert_eq!(forward.package().bytes(), reverse.package().bytes());
}

/// FSpec FR-640-AC-3: changing one weight or one support value changes the
/// node's identity, while reordering weight lines (asserted separately in
/// `workload_weight_order_changes_no_bytes_and_weight_zero_is_emitted`)
/// does not.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
fn changing_one_weight_or_support_value_changes_the_node_identity() {
    let workload_id = |weights: &str| {
        let (document, package) = lineage_package(&format!("workload Mixed on M {{ {weights} }}"));
        let (wire, _) = emit_and_read(&package, &document);
        let [node] = super::owners::node_where(&wire, "probabilistic", "workload")[..] else {
            panic!("one workload node");
        };
        node["node_id"].clone()
    };
    let base = workload_id("weight Base::op = 1; weight Leaf::step = 3;");
    assert_ne!(
        base,
        workload_id("weight Base::op = 1; weight Leaf::step = 4;")
    );
    assert_eq!(
        base,
        workload_id("weight Leaf::step = 3; weight Base::op = 1;")
    );

    let random_id = |support: &str| {
        use super::abstraction::fixture;
        let document =
            crate::emit::tests::wire_bytes(&fixture::document()).expect("the fixture serializes");
        let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model M = {package:?};\n\
             random ConfigVersion::attemptUpdate(n) ~ {{ {support} }};\n",
            package = fixture::PACKAGE,
        );
        let graph = assemble_with_models(unit.as_bytes(), &packages)
            .expect("the unit assembles")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
        let (wire, _) = emit_and_read(&CheckedPackage::link(graph), &document);
        let [node] = super::owners::node_where(&wire, "probabilistic", "random_parameter")[..]
        else {
            panic!("one random_parameter node");
        };
        node["node_id"].clone()
    };
    let base = random_id("3: 1, 1: 3");
    assert_ne!(base, random_id("3: 1, 1: 2"), "one weight differs");
    assert_ne!(base, random_id("3: 1, 2: 3"), "one support value differs");
}

const STEADY: &str = "workload Steady on Config { weight ConfigVersion::attemptUpdate = 1; }";
const BURSTY: &str = "workload Bursty on Config { weight ConfigVersion::attemptUpdate = 3; }";
const HOLDS: &str = "{ probability >= 0.5 [ always[0,2] holds(true) ] }";

/// `probabilistic name ... under scheduler` over `body` with confidence.
fn claim_under(name: &str, scheduler: &str, body: &str) -> String {
    format!(
        "probabilistic {name} using ev on Config under {scheduler} on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 {body}"
    )
}

/// The claim nodes of `wire` by declared name.
fn claim_nodes(wire: &Value) -> Vec<(&str, &Value)> {
    super::owners::node_where(wire, "claim", "probabilistic_claim")
        .into_iter()
        .map(|node| (node["node_id"]["path"][2].as_str().expect("a name"), node))
        .collect()
}

fn claim_named<'w>(wire: &'w Value, name: &str) -> &'w Value {
    claim_nodes(wire)
        .into_iter()
        .find(|(declared, _)| *declared == name)
        .map(|(_, node)| node)
        .unwrap_or_else(|| panic!("claim {name}"))
}

/// The value of the binding `name` of the aggregate `term`, at any depth.
fn binding<'v>(term: &'v Value, name: &str) -> &'v Value {
    match term {
        Value::Object(object) => {
            if object.get("name").and_then(Value::as_str) == Some(name) {
                return &object["value"];
            }
            object
                .values()
                .map(|value| binding(value, name))
                .find(|found| !found.is_null())
                .unwrap_or(&Value::Null)
        }
        Value::Array(items) => items
            .iter()
            .map(|value| binding(value, name))
            .find(|found| !found.is_null())
            .unwrap_or(&Value::Null),
        _ => &Value::Null,
    }
}

/// Every reference target in `term`, in order.
fn targets(term: &Value) -> Vec<Value> {
    match term {
        Value::Object(object) => {
            let mut found: Vec<Value> = object.get("target").cloned().into_iter().collect();
            for (key, value) in object {
                if key != "target" {
                    found.extend(targets(value));
                }
            }
            found
        }
        Value::Array(items) => items.iter().flat_map(targets).collect(),
        _ => Vec::new(),
    }
}

fn node_ids(wire: &Value, tag: &str, form: &str) -> Vec<Value> {
    super::owners::node_where(wire, tag, form)
        .into_iter()
        .map(|node| node["node_id"].clone())
        .collect()
}

fn emit_wire(package: &CheckedPackage) -> Value {
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let (wire, read) = emit_and_read(package, document);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    wire
}

/// TC-2062 (FR-740-AC-4), TC-1288 (FR-498-AC-5), FSpec FR-640-AC-3: a claim
/// `under W` binds `W`'s workload node in `scheduler` and holds it as a path
/// operand; a claim `under every scheduler` binds an empty fairness set; a
/// changed weight of `Steady` changes the claim under it and no other;
/// writing the claims in another order changes no claim's resolved identity (the
/// weight-line order is asserted by `a_claim_keeps_its_identity_whichever_order_its_workload_weights_are_written`).
#[trace("TC-2062", "FR-740-AC-4")]
#[trace("TC-1288", "FR-498-AC-5")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
fn a_claim_binds_the_workload_it_is_stated_under() {
    let claims = |steady: &str, order: [usize; 3]| {
        let declared = [
            claim_under("A", "Steady", HOLDS),
            claim_under("B", "Bursty", HOLDS),
            "probabilistic C using ev on Config under every scheduler on origin \
             { probability >= 0.5 [ always[0,2] holds(true) ] }"
                .to_owned(),
        ];
        let mut texts = vec![steady.to_owned(), BURSTY.to_owned()];
        texts.extend(order.iter().map(|&at| declared[at].clone()));
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        claims_package(&texts)
    };
    let package = claims(STEADY, [0, 1, 2]);
    let wire = emit_wire(&package);
    assert_eq!(claim_nodes(&wire).len(), 3);
    let workload_named = |name: &str| {
        super::owners::node_where(&wire, "probabilistic", "workload")
            .into_iter()
            .find(|node| binding(&node["body"], "name").to_string().contains(name))
            .map(|node| node["node_id"].clone())
            .expect("the workload node")
    };
    let root = node_ids(&wire, "model", "model_root");
    let [root] = root.as_slice() else {
        panic!("one model root");
    };
    for (name, workload) in [("A", Some("Steady")), ("B", Some("Bursty")), ("C", None)] {
        let claim = claim_named(&wire, name);
        let body = &claim["body"];
        assert_eq!(
            &targets(binding(body, "subject"))[..],
            std::slice::from_ref(root)
        );
        let scheduler = targets(binding(body, "scheduler"));
        let path = claim["node_id"]["path"].to_string();
        match workload {
            Some(workload) => {
                assert_eq!(scheduler, [workload_named(workload)], "{name}");
            }
            None => {
                assert!(scheduler.is_empty(), "{name}: no workload");
                assert!(path.contains("\"every\""), "{name}: {path}");
                assert_eq!(
                    binding(binding(body, "scheduler"), "fairness")["members"],
                    json!([])
                );
            }
        }
        assert!(targets(binding(body, "reward")).is_empty(), "{name}");
        assert!(targets(binding(body, "delays")).is_empty(), "{name}");
        assert_eq!(claim["node_id"]["ordinal"], 0);
        assert_eq!(claim["dependencies"], json!(targets(body)));
    }

    // A changed weight of `Steady` changes A and no other claim.
    let heavier = emit_wire(&claims(
        "workload Steady on Config { weight ConfigVersion::attemptUpdate = 2; }",
        [0, 1, 2],
    ));
    let resolved =
        |wire: &Value, name: &str| resolved_id(wire, &claim_named(wire, name)["node_id"], 8);
    assert_ne!(resolved(&wire, "A"), resolved(&heavier, "A"));
    for name in ["B", "C"] {
        assert_eq!(resolved(&wire, name), resolved(&heavier, name), "{name}");
    }

    // The order the claims are written in changes no claim's identity.
    let reversed = emit_wire(&claims(STEADY, [2, 1, 0]));
    for name in ["A", "B", "C"] {
        assert_eq!(resolved(&wire, name), resolved(&reversed, name), "{name}");
    }
}

/// A unit over the abstraction fixture's model with `random` support
/// `support` and `claims`, as wire.
fn random_claims_wire(support: &str, claims: &[String]) -> Value {
    use super::abstraction::fixture;
    let document =
        crate::emit::tests::wire_bytes(&fixture::document()).expect("the fixture serializes");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
         model M = {package:?};\n\
         random ConfigVersion::attemptUpdate(n) ~ {{ {support} }};\n{}\n",
        claims.join("\n"),
        package = fixture::PACKAGE,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package checks: {refusals:?}"));
    emit_and_read(&CheckedPackage::link(graph), &document).0
}

/// TC-1288 (FR-498-AC-5), FSpec FR-640-AC-3: a claim's `distributions`
/// holds every `random_parameter` node of its subject's model, whatever its
/// scheduler, and a changed support weight or value changes every claim on
/// the subject.
#[trace("TC-1288", "FR-498-AC-5")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
fn a_claim_binds_every_random_parameter_of_its_subject() {
    let claims = [
        "probabilistic A using ev on M under every scheduler on origin \
         { probability >= 0.5 [ always[0,2] holds(true) ] }"
            .to_owned(),
        "probabilistic B using ev on M under every scheduler on origin \
         { probability >= 0.25 [ always[0,2] holds(true) ] }"
            .to_owned(),
    ];
    let base = random_claims_wire("3: 1, 1: 3", &claims);
    let randoms = node_ids(&base, "probabilistic", "random_parameter");
    assert_eq!(randoms.len(), 1);
    for (name, node) in claim_nodes(&base) {
        assert_eq!(
            targets(binding(&node["body"], "distributions")),
            randoms,
            "{name}"
        );
        assert!(node["node_id"]["path"]
            .to_string()
            .contains("\"distributions\""));
    }
    for support in ["3: 1, 1: 2", "3: 1, 2: 3"] {
        let changed = random_claims_wire(support, &claims);
        for name in ["A", "B"] {
            assert_ne!(
                resolved_id(&base, &claim_named(&base, name)["node_id"], 8),
                resolved_id(&changed, &claim_named(&changed, name)["node_id"], 8),
                "{name} under {support}"
            );
        }
    }
}

const REWARD_DECLARATION: &str = "reward cost on ConfigVersion::attemptUpdate = 1;";

/// The claim of each reward-reading form and of each form that reads none.
fn reward_forms() -> [(&'static str, String, bool); 5] {
    let on = |name: &str, body: &str| {
        format!("probabilistic {name} using ev on Config under every scheduler on origin {body}")
    };
    [
        (
            "Weighted",
            on(
                "Weighted",
                "{ long_run_fraction holds(true) weighted by cost >= 0.5 }",
            ),
            true,
        ),
        (
            "Expected",
            on(
                "Expected",
                "{ expected accumulate cost until holds(true) <= 3 }",
            ),
            true,
        ),
        (
            "Plain",
            on("Plain", "{ long_run_fraction holds(true) >= 0.5 }"),
            false,
        ),
        (
            "Avail",
            on(
                "Avail",
                "{ probability >= 0.5 [ always[0,2] holds(true) ] }",
            ),
            false,
        ),
        (
            "Steps",
            on(
                "Steps",
                "{ probability >= 0.5 [ steps from holds(true) until holds(true) within 10 >= 3 ] }",
            ),
            false,
        ),
    ]
}

/// TC-1288 (a part of FR-498-AC-6), FSpec FR-640-AC-3 and AC-8: a claim whose form reads
/// reward `cost` binds that reward's node in `reward`, a claim that reads none
/// binds an empty `reward`, and changing the reward's expression changes
/// exactly the claims that read it.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-8")]
#[test]
fn a_claim_binds_the_reward_its_form_reads() {
    let forms = reward_forms();
    let wire_of = |reward: &str| {
        let mut texts = vec![reward.to_owned()];
        texts.extend(forms.iter().map(|(_, text, _)| text.clone()));
        let texts: Vec<&str> = texts.iter().map(String::as_str).collect();
        emit_wire(&claims_package(&texts))
    };
    let base = wire_of(REWARD_DECLARATION);
    let rewards = node_ids(&base, "probabilistic", "reward");
    assert_eq!(rewards.len(), 1);
    let changed = wire_of("reward cost on ConfigVersion::attemptUpdate = 2;");
    let resolved_rewards = |wire: &Value| -> Vec<Value> {
        node_ids(wire, "probabilistic", "reward")
            .iter()
            .map(|id| resolved_id(wire, id, 8))
            .collect()
    };
    assert_ne!(resolved_rewards(&base), resolved_rewards(&changed));
    for (name, _, reads) in &forms {
        let claim = claim_named(&base, name);
        let bound = targets(binding(&claim["body"], "reward"));
        let moved = resolved_id(&base, &claim["node_id"], 8)
            != resolved_id(&changed, &claim_named(&changed, name)["node_id"], 8);
        if *reads {
            assert_eq!(bound, rewards, "{name}");
        } else {
            assert!(bound.is_empty(), "{name}");
        }
        assert_eq!(
            moved, *reads,
            "{name}: only a reading claim's identity moves"
        );
    }
}

/// FSpec FR-640-AC-3: changing a reward's expression changes the identity of
/// every claim that reads it.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
fn a_claim_that_reads_a_reward_changes_identity_with_the_reward_expression() {
    let claim_id = |reward: &str| {
        probabilistic_nodes_of(&[reward, &reward_forms()[1].1])
            .into_iter()
            .find(|node| node["node_tag"] == "claim")
            .map(|node| node["resolved_id"].clone())
            .expect("the claim node")
    };
    assert_ne!(
        claim_id("reward cost on ConfigVersion::attemptUpdate = 1;"),
        claim_id("reward cost on ConfigVersion::attemptUpdate = 2;"),
    );
}

/// FSpec FR-640-AC-8: a claim `under every scheduler` binds its fairness set,
/// one member per constraint with its kind, granularity and operation, so
/// `fair weak X` and `fair weak each X` are two members and a changed
/// constraint changes the claim's path.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-8")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-3")]
#[test]
fn a_claim_binds_its_fairness_set() {
    let operation = "Config::ConfigVersion::attemptUpdate";
    let fair = |constraints: &str| {
        let text = format!(
            "probabilistic Fair using ev on Config under every scheduler {constraints} \
             on origin {HOLDS}"
        );
        let wire = emit_wire(&claims_package(&[&text]));
        claim_named(&wire, "Fair").clone()
    };
    let weak = fair(&format!("fair weak {operation}"));
    let members = binding(binding(&weak["body"], "scheduler"), "fairness");
    assert_eq!(members["members"].as_array().map(Vec::len), Some(1));
    let path = weak["node_id"]["path"].to_string();
    assert!(
        path.contains("\"every\",\"weak\",\"whole\""),
        "whole when none is written: {path}"
    );
    for other in [
        format!("fair strong {operation}"),
        format!("fair weak each {operation}"),
    ] {
        assert_ne!(weak["node_id"], fair(&other)["node_id"], "{other}");
    }
    let both = fair(&format!("fair weak {operation} fair weak each {operation}"));
    let both_members = binding(binding(&both["body"], "scheduler"), "fairness");
    assert_eq!(both_members["members"].as_array().map(Vec::len), Some(2));
    assert_eq!(
        both["node_id"],
        fair(&format!("fair weak each {operation} fair weak {operation}"))["node_id"],
        "the order constraints are written in changes nothing"
    );
}

/// FSpec FR-640 Reader rule 6: a claim body that is not the nine bindings, or
/// whose `distributions` is not the subject's, is refused `invalid_package`.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-9")]
#[test]
fn the_reader_refuses_a_malformed_claim_body() {
    let package = claims_package(&[STEADY, &claim_under("A", "Steady", HOLDS)]);
    let dropped = refusal_summary(read_with_body_edit(&package, &|body| {
        body["members"].as_array_mut().unwrap().pop();
    }));
    assert_eq!(
        dropped,
        (
            "InvalidPackage".into(),
            "Some(InvalidValue)".into(),
            "/semantic_graph/nodes/1/body".into()
        )
    );
    let swapped = refusal_summary(read_with_body_edit(&package, &|body| {
        body["members"].as_array_mut().unwrap().swap(2, 3);
    }));
    assert_eq!(
        swapped,
        (
            "InvalidPackage".into(),
            "Some(InvalidValue)".into(),
            "/semantic_graph/nodes/1/body".into()
        )
    );
}

/// TC-1563 (FSpec FR-640-AC-4): a `workload` node whose weights name an
/// operation the model does not declare is refused by the strict reader.
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-4")]
#[test]
fn the_reader_refuses_a_workload_that_misnames_an_operation() {
    let package = workload_package("weight ConfigVersion::attemptUpdate = 1;");
    let emission = emit_checked(&package).expect("a probabilistic package emits");
    let mut wire = wire(&emission);
    let workload = wire["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["node_tag"] == "probabilistic" && node["semantic_form"] == "workload")
        .expect("a workload node");
    let body = workload["body"]
        .to_string()
        .replacen("attemptUpdate", "noSuchOperation", 1);
    workload["body"] = serde_json::from_str(&body).unwrap();
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(document), document)
        .expect("a fresh evidence key");
    let read = read_v2(&jcs(&wire), library(), V2ReadLimits::fixture(), &evidence);
    assert!(matches!(read, Read::Refused(_)), "{read:?}");
}

/// The ConfigVersion unit with `time Config dense unit ms` and the delay
/// declaration `delay`, over the domain package that declares `ms`; with the
/// document.
mod delay_reward;
pub(super) use delay_reward::*;

/// The canonical decimal text of an exact integer.
fn integer_text(value: &filament_exact::Integer) -> String {
    let (bounds, storage) = crate::emit::tests::execution();
    value
        .to_decimal_text(&bounds, &storage)
        .expect("decimal text")
        .as_str()
        .to_owned()
}
