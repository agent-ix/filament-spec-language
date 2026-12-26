// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-901: the Check operation over an FCD-authored spec artifact inventory.

use std::path::PathBuf;

use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::Category;
use fsl_foundation::source_map::{Layout, Segment, SourceMap};
use fsl_foundation::{Setting, Source, SourceIdentity, Span};
use fsl_replay_base::test_support::FixtureContext;
use ix_trace_rs::trace;

use super::{check_fences, CheckLimits, FenceArtifact, FenceCheckRequest, FilamentFenceCheckCause};

const ROOT: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/quire-fences"
);
const SPEC: &[u8] =
    b"---\norg: fixture\nname: domain\ntitle: Account test bundle\n---\n# Account test bundle\n";
const ACCOUNT_PREFIX: &str = "---\nid: account\ntitle: Account\nobject: entity\ntype: entity\nname: Account\n---\n# Account\n\n## Properties\n\n| Field | Type | Multiplicity | Constraints |\n|-------|------|--------------|-------------|\n| account_id | Integer | 1 | identity |\n| verified | Boolean | 1 | |\n| suspended | Boolean | 1 | |\n| first_order | Integer | 0..1 | |\n| suspended_at | Integer | 0..1 | |\n\n## Invariants\n\n";
const MODULE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/quire-fences/modules/fixture-domain"
);

struct Entry {
    path: String,
    bytes: Vec<u8>,
}

fn account(clauses: &[(&str, &str)], crlf: bool) -> Entry {
    let mut text = ACCOUNT_PREFIX.to_owned();
    for (id, expression) in clauses {
        text.push_str(&format!("### {id}\n\n```filament\n{expression}\n```\n\n"));
    }
    if crlf {
        text = text.replace('\n', "\r\n");
    }
    Entry {
        path: "spec/functional/account.md".to_owned(),
        bytes: text.into_bytes(),
    }
}

fn inventory(account: Entry, tier: Option<Entry>) -> Vec<Entry> {
    let mut entries = vec![Entry {
        path: "spec/spec.md".to_owned(),
        bytes: SPEC.to_vec(),
    }];
    entries.push(account);
    if let Some(tier) = tier {
        entries.push(tier);
    }
    entries
}

fn tier() -> Entry {
    Entry {
        path: "spec/functional/tier.md".to_owned(),
        bytes: b"---\nid: tier\ntitle: Tier\nobject: enumeration\ntype: enumeration\nname: Tier\n---\n# Tier\n\n## Values\n\n| Value | Description |\n|-------|-------------|\n| Standard | Standard tier |\n| Gold | Gold tier |\n".to_vec(),
    }
}

fn domain(id: &str, title: &str, members: &[&str]) -> Entry {
    let mut text = format!(
        "---\nid: {id}\ntitle: {title}\nobject: domain\ntype: domain\n---\n# {title}\n\n## Bounded Context\n\nA domain for the inventory fence tests.\n\n## Relationships\n\n| Name | Verb | Target | Multiplicity |\n|---|---|---|---|\n"
    );
    for member in members {
        text.push_str(&format!("| {member} | contains | {member} | 0..* |\n"));
    }
    Entry {
        path: format!("spec/functional/{id}.md"),
        bytes: text.into_bytes(),
    }
}

fn run(
    entries: &[Entry],
    limits: CheckLimits,
    cancel: &Cancel,
) -> Result<super::FenceReport, fsl_foundation::diagnostic::StageFailure<FilamentFenceCheckCause>> {
    run_with_alias(entries, limits, cancel, "Shop")
}

fn run_with_alias(
    entries: &[Entry],
    limits: CheckLimits,
    cancel: &Cancel,
    alias: &str,
) -> Result<super::FenceReport, fsl_foundation::diagnostic::StageFailure<FilamentFenceCheckCause>> {
    let admitted = admit(entries, limits, cancel).map_err(|failure| match *failure {
        fsl_model_intake::InventoryPackageFailure::InputLimit(limit) => {
            fsl_foundation::diagnostic::StageFailure::Limit(limit)
        }
        fsl_model_intake::InventoryPackageFailure::Cancelled(cause) => {
            fsl_foundation::diagnostic::StageFailure::Cancelled(cause)
        }
        fsl_model_intake::InventoryPackageFailure::Stopped(stop) => {
            fsl_foundation::diagnostic::StageFailure::Stopped(stop)
        }
        failure => {
            fsl_foundation::diagnostic::StageFailure::Refused(FilamentFenceCheckCause::Intake {
                code: fsl_foundation::Code::InvalidModelBinding,
                detail: format!("{failure:?}"),
            })
        }
    })?;
    check_admitted_inventory(entries, &admitted, limits, cancel, alias)
}

fn check_admitted_inventory(
    entries: &[Entry],
    admitted: &fsl_model_intake::InventoryPackage,
    limits: CheckLimits,
    cancel: &Cancel,
    alias: &str,
) -> Result<super::FenceReport, fsl_foundation::diagnostic::StageFailure<FilamentFenceCheckCause>> {
    let artifacts: Vec<_> = entries
        .iter()
        .map(|entry| FenceArtifact {
            path: &entry.path,
            bytes: &entry.bytes,
            identity: SourceIdentity::new("test", format!("ix://test/{}", entry.path)),
        })
        .collect();
    let metadata = admitted
        .artifacts
        .iter()
        .map(|(path, artifact)| {
            (
                path.clone(),
                super::FenceArtifactMetadata {
                    id: artifact.id.clone(),
                },
            )
        })
        .collect();
    let request = FenceCheckRequest {
        inventory: &artifacts,
        package: &admitted.input,
        artifacts: &metadata,
        alias,
    };
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let context = crate::route::route_ctx(fixture.bounds(), filament_eval::StorageLimits::default());
    check_fences::<fsl_package::UseEmissionBudget>(&request, limits, &context)
        .map(|staged| staged.into_value())
}

fn admit(
    entries: &[Entry],
    limits: CheckLimits,
    cancel: &Cancel,
) -> Result<fsl_model_intake::InventoryPackage, Box<fsl_model_intake::InventoryPackageFailure>> {
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let inventory: Vec<_> = entries
        .iter()
        .map(|entry| fsl_model_intake::ArtifactInput {
            path: &entry.path,
            bytes: &entry.bytes,
        })
        .collect();
    fsl_model_intake::package_input_from_inventory(
        std::path::Path::new(ROOT),
        &inventory,
        &[PathBuf::from(MODULE)],
        limits.spine.model.intake.input_bytes,
        cancel,
        fixture.bounds(),
        fixture.storage(),
    )
    .map_err(Box::new)
}

fn clauses() -> Vec<(&'static str, &'static str)> {
    vec![
        (
            "first_order_requires_verification",
            "present(self.first_order) implies self.verified",
        ),
        (
            "suspension_has_timestamp",
            "self.suspended = present(self.suspended_at)",
        ),
    ]
}

#[test]
#[trace("TC-901", "FR-355-AC-1", "FR-355-AC-2", "FR-355-AC-6")]
fn accepted_and_refused_invariants_are_reported_in_order_deterministically() {
    let mut valid_clauses = clauses();
    let valid = inventory(account(&valid_clauses, false), None);
    let first = run(&valid, CheckLimits::default(), &Cancel::new()).expect("valid inventory");
    assert_eq!(first.fences.len(), 2);
    assert!(
        first
            .fences
            .iter()
            .all(|fence| fence.category == Category::Success && fence.diagnostics.is_empty()),
        "successful fence results had unexpected diagnostics: {:#?}",
        first.fences
    );

    valid_clauses.extend([
        ("verified_is_not_optional", "present(self.verified)"),
        ("account_id_is_not_boolean", "self.account_id"),
        ("unknown_nickname", "self.nickname"),
        ("truncated_expression", "self.suspended and"),
    ]);
    let invalid = inventory(account(&valid_clauses, false), None);
    let report = run(&invalid, CheckLimits::default(), &Cancel::new()).expect("fence results");
    let repeated = run(&invalid, CheckLimits::default(), &Cancel::new()).expect("same report");
    assert_eq!(report, repeated);
    assert_eq!(report.fences.len(), 6);
    assert!(
        report.fences[..2]
            .iter()
            .all(|fence| fence.diagnostics.is_empty()),
        "valid fences had unexpected diagnostics: {:#?}",
        &report.fences[..2]
    );
    let errors = report.fences[2..]
        .iter()
        .map(|fence| {
            let diagnostic = &fence.diagnostics[0].diagnostic;
            (diagnostic.code(), diagnostic.cause())
        })
        .collect::<Vec<_>>();
    assert_eq!(
        errors,
        [
            ("ill_typed", Some("type-mismatch")),
            ("ill_typed", Some("non-boolean-root")),
            ("ill_typed", Some("type-mismatch")),
            ("invalid_syntax", Some("unexpected-token")),
        ]
    );
    assert!(report.fences[2..]
        .iter()
        .all(|fence| fence.diagnostics[0].diagnostic.locus().is_some_and(|locus| {
            matches!(locus, crate::OutcomeLocus::Located { file, span } if file == "spec/functional/account.md" && span.start.line == fence.first_line)
        })), "refusal lacks translated artifact path/line: {:#?}", &report.fences[2..]);

    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    assert!(matches!(
        run(&invalid, CheckLimits::default(), &cancelled),
        Err(fsl_foundation::diagnostic::StageFailure::Cancelled(_))
    ));
}

#[test]
#[trace("FR-355-AC-10")]
fn obsolete_only_and_mixed_clause_fences_refuse_the_whole_inventory() {
    for language in [
        "quire",
        "fsl",
        "Filament",
        "QUIRE",
        "",
        "unknown",
        "acme:",
        ":tla",
        "acme:tla:extra",
    ] {
        for mixed in [false, true] {
            let mut artifact = account(&[("obsolete", "true")], false);
            let text = String::from_utf8(artifact.bytes).expect("authored UTF-8");
            let mut text = text.replace("```filament", &format!("```{language}"));
            if mixed {
                text.push_str("\n### current\n\n```filament\ntrue\n```\n");
            }
            artifact.bytes = text.into_bytes();
            let error = run(
                &inventory(artifact, None),
                CheckLimits::default(),
                &Cancel::new(),
            )
            .expect_err("an obsolete clause language prevents the whole report");
            let fsl_foundation::diagnostic::StageFailure::Refused(cause) = error else {
                panic!("obsolete language must be a typed refusal");
            };
            assert_eq!(cause.code(), fsl_foundation::Code::InvalidModelBinding);
        }
    }
}

#[test]
#[trace("TC-901", "FR-355-AC-3")]
fn enumeration_references_are_checked_against_the_bundle() {
    let mut source_clauses = clauses();
    source_clauses.push((
        "enumeration_reference",
        "self.verified implies Accounts::tier::Gold = Accounts::tier::Gold",
    ));
    source_clauses.push((
        "enum_sequence_query",
        "let tiers: Sequence<Accounts::tier>[1, 1] = sequence[Accounts::tier::Gold] in size(filter(x in tiers: true)) = 1",
    ));
    source_clauses.push(("object_navigation", "deref(self).verified"));
    let mut entries = inventory(account(&source_clauses, false), Some(tier()));
    entries.push(domain("Accounts", "AccountContext", &["account"]));
    let report = run_with_alias(&entries, CheckLimits::default(), &Cancel::new(), "Shop")
        .expect("inventory intake");
    assert_eq!(report.fences.len(), 5);
    assert!(
        report.fences[..2]
            .iter()
            .all(|fence| fence.diagnostics.is_empty()),
        "valid account fences had unexpected diagnostics: {:#?}",
        &report.fences[..2]
    );
    assert_eq!(report.fences[2].category, Category::Success);
    assert!(report.fences[2].diagnostics.is_empty());
    assert_eq!(report.fences[3].category, Category::Success);
    assert!(report.fences[3].diagnostics.is_empty());

    assert_eq!(
        report.fences[4].category,
        Category::Success,
        "unexpected object-navigation result: {:#?}",
        report.fences[4]
    );
    assert!(report.fences[4].diagnostics.is_empty());
}

#[test]
#[trace("FR-355-AC-11", "FR-366-AC-13", "FSpec-FR-470-AC-3")]
fn owner_namespace_and_refusal_loci_do_not_depend_on_the_inventory_alias() {
    let mut entries = inventory(
        account(
            &[
                (
                    "admitted_namespace",
                    "Accounts::tier::Gold = Accounts::tier::Gold",
                ),
                ("first_importer", "Shop::tier::Gold = Accounts::tier::Gold"),
                (
                    "second_importer",
                    "External::tier::Gold = Accounts::tier::Gold",
                ),
                (
                    "display_title",
                    "AccountContext::tier::Gold = Accounts::tier::Gold",
                ),
                (
                    "foreign_owner",
                    "Billing::tier::Gold = Accounts::tier::Gold",
                ),
                (
                    "typed_binding",
                    "let tiers: Sequence<Shop::tier>[1, 1] = sequence[Accounts::tier::Gold] in size(tiers) = 1",
                ),
                (
                    "reference_literal",
                    "Shop::account#\"123\" = Accounts::account#\"123\"",
                ),
            ],
            true,
        ),
        Some(tier()),
    );
    entries.extend([
        domain("Accounts", "AccountContext", &["account"]),
        domain("Billing", "BillingContext", &["tier"]),
    ]);
    let limits = CheckLimits::default();
    let cancel = Cancel::new();
    let shop = run_with_alias(&entries, limits, &cancel, "Shop").expect("inventory as Shop");
    let external =
        run_with_alias(&entries, limits, &cancel, "External").expect("inventory as External");
    assert_eq!(shop, external);
    assert_eq!(shop.fences.len(), 7);
    assert_eq!(shop.fences[0].category, Category::Success);
    for (fence, (qualifier, column)) in shop.fences[1..].iter().zip([
        ("Shop", 1),
        ("External", 1),
        ("AccountContext", 1),
        ("Billing", 1),
        ("Shop", "let tiers: Sequence<".len() + 1),
        ("Shop", 1),
    ]) {
        let [diagnostic] = fence.diagnostics.as_slice() else {
            panic!("one unresolved qualifier for {fence:#?}");
        };
        assert_eq!(diagnostic.diagnostic.code(), "missing_declaration");
        assert_eq!(diagnostic.diagnostic.cause(), Some("missing-name"));
        assert!(
            diagnostic
                .diagnostic
                .message()
                .contains(&format!("`{qualifier}`")),
            "unresolved qualifier missing from the refusal: {diagnostic:#?}"
        );
        assert!(
            matches!(
                diagnostic.diagnostic.locus(),
                Some(crate::OutcomeLocus::Located { file, span })
                    if file == &entries[1].path && span.start.line == fence.first_line
                        && span.start.column == column && span.end.column == qualifier.len() + column
            ),
            "{qualifier} was not located at its authored token: {diagnostic:#?}"
        );
    }
}

#[test]
#[trace("TC-901", "FR-355-AC-12")]
fn model_alias_is_one_identifier_admitted_by_the_native_grammar() {
    let entries = inventory(account(&[("Check", "true")], false), None);
    let limits = CheckLimits::default();
    let cancel = Cancel::new();
    let admitted = admit(&entries, limits, &cancel).expect("inventory package");
    let report = check_admitted_inventory(&entries, &admitted, limits, &cancel, "_Shop2")
        .expect("ordinary identifier");
    assert_eq!(report.fences[0].category, Category::Success);
    for alias in ["", " Shop", "Shop::Other", "Shop; Other", "model"] {
        let error = check_admitted_inventory(&entries, &admitted, limits, &cancel, alias)
            .expect_err("alias must be exactly one allowed identifier");
        assert!(matches!(
            error,
            fsl_foundation::diagnostic::StageFailure::Refused(FilamentFenceCheckCause::Intake {
                code: fsl_foundation::Code::InvalidModelBinding,
                ..
            })
        ));
    }
}

fn check_carried(
    entries: &[Entry],
    alias: &str,
) -> Result<
    fsl_foundation::diagnostic::Staged<crate::spine::CheckedUnit>,
    crate::spine::FrontEndFailure,
> {
    let limits = CheckLimits::default();
    let cancel = Cancel::new();
    let admitted = admit(entries, limits, &cancel).expect("package of authored clauses");
    check_carried_package(&admitted.input, alias, limits, &cancel)
}

fn check_carried_package(
    input: &fsl_semantics::model::intake::ModelPackageInput,
    alias: &str,
    limits: CheckLimits,
    cancel: &Cancel,
) -> Result<
    fsl_foundation::diagnostic::Staged<crate::spine::CheckedUnit>,
    crate::spine::FrontEndFailure,
> {
    use crate::spine::{check, parse, select, DependencyInput, ParseRequest, UnitCheckOptions};
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nmodel {alias} = \"fixture/domain\";\n"
    );
    let identity = SourceIdentity::new("test", "carried");
    let parsed = parse(
        &ParseRequest {
            source: &identity,
            path: "carried.native",
            bytes: unit.as_bytes(),
        },
        limits.spine.source,
        cancel,
    )?
    .into_value();
    let models = select(
        &parsed,
        input,
        limits.spine.model,
        fixture.bounds(),
        fixture.storage(),
    )?
    .into_value();
    check::<fsl_package::UseEmissionBudget>(
        &parsed,
        UnitCheckOptions::new(
            "carried".to_owned(),
            &models,
            &DependencyInput::default(),
            limits.spine,
            fixture.bounds(),
            fixture.storage(),
        ),
    )
}

#[test]
#[trace("TC-901", "FR-355-AC-11", "FR-366-AC-13", "FSpec-FR-470-AC-3")]
fn package_owned_unit_and_type_argument_keep_their_meaning_under_importer_aliases() {
    use serde_json::json;

    let limits = CheckLimits::default();
    let cancel = Cancel::new();
    let mut entries = inventory(
        account(
            &[
                ("Measure", "3 Accounts::s = 3 Accounts::s"),
                (
                    "FoldMeasure",
                    "fold<Accounts::MeasureType>(acc, x in (let xs: Sequence<Boolean>[1, 1] = sequence[true] in xs): acc, identity: 0 Accounts::s) = 0 Accounts::s",
                ),
            ],
            false,
        ),
        None,
    );
    entries.push(domain("Accounts", "AccountContext", &["account"]));
    let mut admitted = admit(&entries, limits, &cancel).expect("authored package");
    let mut document = admitted
        .input
        .iter()
        .next()
        .expect("neutral package")
        .1
        .tree()
        .clone();
    let origin = document["types"][0]["origin"].clone();
    let time = "ix://fixture/domain/dimension/Time";
    let second = "ix://fixture/domain/unit/s";
    let measure = "ix://fixture/domain/MeasureType";
    document["dimensions"] = json!([{
        "identity": time, "name": "Time", "base": true, "terms": [], "origin": origin,
    }]);
    document["units"] = json!([{
        "identity": second, "name": "s", "dimension": time, "scale": "1", "offset": "0",
        "origin": origin,
    }]);
    document["types"].as_array_mut().expect("types").push(json!({
        "identity": measure, "displayName": "MeasureType", "kind": "alias", "roles": [],
        "origin": origin, "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "target": "ix://filament/unit/s",
    }));
    let bytes = serde_json::to_vec(&document).expect("neutral bytes");
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    admitted.input = fsl_model_intake::package_input(
        [bytes.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("neutral intake");

    for alias in ["Accounts", "Shop", "External"] {
        let checked = check_carried_package(&admitted.input, alias, limits, &cancel)
            .expect("carried clauses");
        let graph = checked.value().package().checker_record();
        let invariant = graph
            .checked()
            .type_invariants()
            .iter()
            .find(|invariant| invariant.clause().node.ends_with("/FoldMeasure"))
            .expect("fold invariant");
        let [fold, _] = invariant.body().children()[..] else {
            panic!("the fold is the left operand of equality");
        };
        let ty = graph
            .source_facts()
            .type_argument(fold)
            .expect("the fold retains its named type argument");
        assert_eq!(ty.node, measure);
        assert_eq!(ty.package, "fixture/domain");
    }

    entries[1].bytes = String::from_utf8(entries[1].bytes.clone())
        .expect("authored fence")
        .replace("3 Accounts::s", "3 Shop::s")
        .into_bytes();
    for alias in ["Shop", "External"] {
        let report = check_admitted_inventory(&entries, &admitted, limits, &cancel, alias)
            .expect("each fence has an outcome");
        let refused = &report.fences[0];
        let [diagnostic] = refused.diagnostics.as_slice() else {
            panic!("expected a single refused unit name: {refused:#?}");
        };
        assert_eq!(diagnostic.diagnostic.code(), "missing_declaration");
        assert!(matches!(
            diagnostic.diagnostic.locus(),
            Some(crate::OutcomeLocus::Located { file, span })
                if file == &entries[1].path && span.start.line == refused.first_line
                    && span.start.column == 3 && span.end.column == 7
        ));
        assert_eq!(report.fences[1].category, Category::Success);
    }
}

#[test]
#[trace("FR-366-AC-13", "FSpec-FR-470-AC-1", "FSpec-FR-470-AC-3")]
fn native_selection_carries_the_same_case_keys_under_both_aliases() {
    use filament_checked::node::{CheckedLiteral, NodeKind};
    use filament_exact::Value;

    let assert_case = |case_qualifier: &str, alias: &str| {
        let body = format!("{case_qualifier}::tier::Gold = {case_qualifier}::tier::Gold");
        let mut entries = inventory(account(&[("GoldCase", &body)], false), Some(tier()));
        entries.push(domain("Accounts", "AccountContext", &["account"]));
        entries.push(domain("Billing", "BillingContext", &["tier"]));
        check_carried(&entries, alias)
    };
    let mut prior = None;
    for alias in ["Shop", "External"] {
        let checked = assert_case("Accounts", alias).expect("owner namespace checks");
        let invariants = checked
            .value()
            .package()
            .checker_record()
            .checked()
            .type_invariants();
        let [invariant] = invariants else {
            panic!("one carried invariant: {invariants:?}");
        };
        assert_eq!(
            invariant.clause().node,
            "ix://fixture/domain/account/GoldCase"
        );
        let keys: Vec<_> = invariant
            .body()
            .children()
            .into_iter()
            .filter_map(|node| match node.kind() {
                NodeKind::Literal(CheckedLiteral(Value::Enum(value))) => {
                    Some(value.variant().clone())
                }
                _ => None,
            })
            .collect();
        assert_eq!(keys.len(), 2);
        assert_eq!(keys[0], keys[1]);
        let graph = checked.value().package().checker_record().semantic_graph();
        assert!(graph.selected_model_enum_members().any(|(_, member)| {
            member.selected_document.as_ref() == "fixture/domain"
                && member.member_original_identity.as_ref()
                    == "ix://fixture/domain/variant/tier-Gold"
                && member.variant == keys[0]
        }));
        if let Some(prior) = prior.replace(keys.clone()) {
            assert_eq!(keys, prior);
        }
        for wrong in ["Shop", "External", "AccountContext", "Billing"] {
            let error = assert_case(wrong, alias).expect_err("foreign qualifier refuses");
            let fsl_foundation::diagnostic::StageFailure::Refused(refusal) = error else {
                panic!("expected a typed refusal, got {error:?}");
            };
            let super::CompileRefusal::Check { refusals } = refusal.as_ref() else {
                panic!("expected an S3 refusal, got {refusal:?}");
            };
            assert_eq!(refusals.len(), 1);
            let refusal = &refusals[0];
            assert_eq!(
                refusal.type_invariant_clause().unwrap().node,
                "ix://fixture/domain/account/GoldCase"
            );
            assert!(
                matches!(
                    refusal.type_invariant_cause(),
                    Some(
                        fsl_semantics::check::CheckCause::UnaliasedDomainCase {
                            qualifier,
                            ..
                        }
                    ) if qualifier == wrong
                ),
                "{refusal:?}"
            );
        }
    }
}

#[test]
#[trace(
    "FR-355-AC-11",
    "FR-103-AC-15",
    "FR-366-AC-14",
    "FSpec-FR-470-AC-9",
    "FSpec-FR-470-AC-10"
)]
fn inventory_checks_record_and_machine_invariants_guards_and_contracts() {
    let mut entries = inventory(account(&clauses(), false), Some(tier()));
    entries.push(domain(
        "Accounts",
        "AccountContext",
        &["account", "credit", "lifecycle"],
    ));
    entries.push(Entry {
        path: "spec/functional/credit.md".to_owned(),
        bytes: br#"---
id: credit
title: Credit
object: value_object
type: value_object
---
# Credit

## Properties

| Field | Type | Multiplicity | Constraints |
|-------|------|--------------|-------------|
| amount | Integer | 1 | |

## Invariants

### PositiveAmount

```filament
self.amount >= 0 and Accounts::tier::Gold = Accounts::tier::Gold
```
"#
        .to_vec(),
    });
    entries.push(Entry {
        path: "spec/functional/lifecycle.md".to_owned(),
        bytes: br#"---
id: lifecycle
title: Lifecycle
object: state_machine
type: state_machine
---
# Lifecycle

## Properties

| Field | Type | Multiplicity | Constraints |
|-------|------|--------------|-------------|
| ready | Boolean | 1 | |

## Invariants

### Ready

```filament
self.ready implies Accounts::tier::Gold = Accounts::tier::Gold
```

### FinishGuard

```filament
self.ready and Accounts::tier::Gold = Accounts::tier::Gold
```

### Finished

```filament
pre(self.ready) implies Accounts::tier::Gold = Accounts::tier::Gold
```

## Operations

### finish

Finish the lifecycle.

Post: Finished

## States

| State | Description |
|-------|-------------|
| Open | Open |
| Closed | Closed |

## Transitions

| From | To | Trigger | Guard | Emits |
|------|----|---------|-------|-------|
| Open | Closed | finish | FinishGuard | |
"#
        .to_vec(),
    });
    let limits = CheckLimits::default();
    let cancel = Cancel::new();
    let first = run_with_alias(&entries, limits, &cancel, "Shop").expect("four authored roles");
    let second = run_with_alias(&entries, limits, &cancel, "External").expect("second alias");
    assert_eq!(first, second);
    assert_eq!(
        first
            .fences
            .iter()
            .map(|fence| fence.clause.as_str())
            .collect::<Vec<_>>(),
        [
            "first_order_requires_verification",
            "suspension_has_timestamp",
            "PositiveAmount",
            "Ready",
            "FinishGuard",
            "Finished",
        ],
    );
    assert!(
        first
            .fences
            .iter()
            .all(|fence| fence.category == Category::Success && fence.diagnostics.is_empty()),
        "{first:#?}"
    );
    for alias in ["Shop", "External"] {
        let checked = check_carried(&entries, alias).expect("native guard checks");
        let invariants = checked.value().package().checked().type_invariants();
        assert!(invariants
            .iter()
            .any(|clause| clause.clause().node.ends_with("/Ready")));
        assert!(
            invariants
                .iter()
                .all(|clause| !clause.clause().node.ends_with("/FinishGuard")),
            "transition guard must not be retained as a runtime invariant"
        );
    }

    let machine = entries.last_mut().expect("authored machine");
    let text = String::from_utf8(machine.bytes.clone()).expect("UTF-8 machine artifact");
    machine.bytes = text
        .replace("self.ready and Accounts::tier", "self.ready and Shop::tier")
        .into_bytes();
    for alias in ["Shop", "External"] {
        let failure =
            check_carried(&entries, alias).expect_err("importer's alias cannot bind a guard name");
        let fsl_foundation::diagnostic::StageFailure::Refused(refusal) = failure else {
            panic!("expected a typed guard refusal, got {failure:?}");
        };
        let super::CompileRefusal::Check { refusals } = refusal.as_ref() else {
            panic!("expected an S3 refusal, got {refusal:?}");
        };
        assert_eq!(refusals.len(), 1);
        assert_eq!(
            refusals[0].type_invariant_clause().unwrap().node,
            "ix://fixture/domain/lifecycle/FinishGuard"
        );
        assert!(matches!(
            refusals[0].type_invariant_cause(),
            Some(
                fsl_semantics::check::CheckCause::UnaliasedDomainCase { qualifier, .. }
            ) if qualifier == "Shop"
        ));
    }
}

#[test]
#[trace("TC-901", "FR-355-AC-4")]
fn multiline_refusal_maps_through_lf_and_crlf_source_maps() {
    for crlf in [false, true] {
        let source = account(&[("broken", "true implies\n  self.account_id")], crlf);
        let original = String::from_utf8(source.bytes.clone()).expect("fixture utf-8");
        let report = run(
            &inventory(source, None),
            CheckLimits::default(),
            &Cancel::new(),
        )
        .expect("source map check");
        let diagnostic = &report.fences[0].diagnostics[0].diagnostic;
        let Some(crate::OutcomeLocus::Located { file, span }) = diagnostic.locus() else {
            panic!(
                "expected original artifact coordinates, got: {:#?}",
                report.fences[0]
            );
        };
        assert_eq!(file, "spec/functional/account.md");
        let target = original.find("self.account_id").unwrap();
        let before = &original[..target];
        assert_eq!(
            span.start.line,
            before.matches('\n').count() + 1,
            "unexpected original line for {crlf:?} line endings"
        );
        assert_eq!(
            span.start.column,
            before.rsplit('\n').next().unwrap().chars().count() + 1,
            "unexpected original column for {crlf:?} line endings"
        );
    }
}

#[test]
#[trace("TC-901", "FR-355-AC-8")]
fn failed_source_map_verification_skips_all_offset_translation() {
    let original = Source::read(
        SourceIdentity::new("test", "ix://test/original"),
        "original.md",
        b"orig",
        4,
    )
    .expect("original source");
    let body = Source::read(
        SourceIdentity::new("test", "ix://test/body"),
        "body.quire",
        b"body",
        4,
    )
    .expect("body source");
    let verification = SourceMap::verify(
        original,
        body,
        Span { start: 0, end: 4 },
        vec![Segment {
            body: Span { start: 0, end: 4 },
            original: Span { start: 0, end: 4 },
        }],
        Layout::default(),
        1,
    )
    .map(|map| vec![map]);
    assert!(
        verification.is_err(),
        "mismatched source-map bytes verified"
    );

    let translations = std::cell::Cell::new(0);
    let result = super::with_verified_fences(verification, |maps| {
        for map in maps {
            translations.set(translations.get() + 1);
            let _ = map.map_regions(map.body(), Span { start: 0, end: 1 });
        }
        Ok(())
    });
    assert!(
        result.is_err(),
        "failed map verification was not propagated"
    );
    assert_eq!(
        translations.get(),
        0,
        "offset translation ran on an unverified map"
    );
}

#[test]
#[trace("TC-901", "FR-355-AC-5")]
fn text_fences_are_ignored_and_unavailable_object_types_are_local_refusals() {
    let mut text = ACCOUNT_PREFIX.to_owned();
    text.push_str("## Notes\n\n```text\nplain prose\n```\n");
    let text_only = Entry {
        path: "spec/functional/account.md".to_owned(),
        bytes: text.into_bytes(),
    };
    assert!(run(
        &inventory(text_only, None),
        CheckLimits::default(),
        &Cancel::new(),
    )
    .expect("text-only artifact")
    .fences
    .is_empty());

    let unknown = Entry {
        path: "spec/functional/gadget.md".to_owned(),
        bytes: ACCOUNT_PREFIX
            .replace("id: account", "id: gadget")
            .replace("object: entity", "object: gadget")
            .replace(
                "## Invariants\n\n",
                "## Invariants\n\n### unknown_type\n\n```filament\ntrue\n```\n\n",
            )
            .into_bytes(),
    };
    let mut entries = inventory(account(&clauses(), false), None);
    entries.push(unknown);
    let report = run(&entries, CheckLimits::default(), &Cancel::new())
        .expect("unknown object type is local to its fence");
    assert_eq!(report.fences.len(), 3);
    assert!(report.fences[..2]
        .iter()
        .all(|fence| fence.category == Category::Success && fence.diagnostics.is_empty()));
    let diagnostic = &report.fences[2].diagnostics[0].diagnostic;
    assert_eq!(diagnostic.code(), "missing_declaration");
    assert_eq!(diagnostic.cause(), Some("missing-name"));
}

#[test]
#[trace("TC-901", "FR-355-AC-7")]
fn inventory_extraction_and_check_limits_are_whole_operation_failures() {
    let mut repeated = account(&[("duplicate", "true"), ("duplicate", "false")], false);
    repeated.path = "spec/functional/gadget.md".to_owned();
    repeated.bytes = String::from_utf8(repeated.bytes)
        .expect("fixture utf-8")
        .replace("id: account", "id: gadget")
        .replace("object: entity", "object: gadget")
        .into_bytes();
    let mut extraction_entries = inventory(account(&clauses(), false), None);
    extraction_entries.push(repeated);
    let extraction = run(&extraction_entries, CheckLimits::default(), &Cancel::new());
    assert!(
        matches!(
            &extraction,
            Err(fsl_foundation::diagnostic::StageFailure::Refused(
                FilamentFenceCheckCause::Extraction(_)
            ))
        ),
        "duplicate Quire extraction did not refuse the inventory: {extraction:#?}"
    );

    let mut duplicate = account(&clauses(), false);
    duplicate.path = "spec/functional/duplicate.md".to_owned();
    assert!(matches!(
        run(
            &inventory(account(&clauses(), false), None)
                .into_iter()
                .chain([duplicate])
                .collect::<Vec<_>>(),
            CheckLimits::default(),
            &Cancel::new(),
        ),
        Err(fsl_foundation::diagnostic::StageFailure::Refused(
            FilamentFenceCheckCause::Intake { .. }
        ))
    ));

    let mut limits = CheckLimits::default();
    limits.spine.source.tokens = 1;
    assert!(matches!(
        run(
            &inventory(account(&clauses(), false), None),
            limits,
            &Cancel::new(),
        ),
        Err(fsl_foundation::diagnostic::StageFailure::Limit(_))
    ));

    let mut intake_limited = CheckLimits::default();
    intake_limited.spine.model.intake = fsl_foundation::IntakeLimits::default().with_input_bytes(1);
    let intake_failure = run(
        &inventory(account(&clauses(), false), None),
        intake_limited,
        &Cancel::new(),
    )
    .expect_err("inventory preflight must stop before FCD parsing");
    let fsl_foundation::diagnostic::StageFailure::Limit(limit) = intake_failure else {
        panic!("intake preflight returned the wrong whole-operation result: {intake_failure:#?}");
    };
    assert_eq!(limit.setting(), Setting::IntakeInputBytes);
}

#[test]
#[trace("TC-901", "FR-355-AC-7")]
fn pre_cancelled_inventory_preflight_and_intake_return_typed_failures() {
    let entries = inventory(account(&clauses(), false), None);
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let preflight = admit(&entries, CheckLimits::default(), &cancel)
        .expect_err("pre-cancelled inventory preflight stops");
    assert!(matches!(
        *preflight,
        fsl_model_intake::InventoryPackageFailure::Cancelled(CancelCause::Requested)
    ));

    let admitted = admit(&entries, CheckLimits::default(), &Cancel::new())
        .expect("live inventory admission completes");
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let intake = check_admitted_inventory(
        &entries,
        &admitted,
        CheckLimits::default(),
        &cancel,
        "Shop",
    );
    assert!(matches!(
        intake,
        Err(fsl_foundation::diagnostic::StageFailure::Cancelled(
            CancelCause::Requested
        ))
    ));
}

#[test]
#[trace("FR-355-AC-6", "FR-355-AC-7", "FR-286-AC-5")]
fn whole_failure_ref_preserves_raw_stop_and_reports_incomplete() {
    use filament_exact::{PhysicalStop, Stop};
    use fsl_foundation::diagnostic::StageFailure;
    use fsl_replay_base::outcome::label::Operation;

    let stop = Stop::Physical(PhysicalStop::Allocation {
        requested_bytes: 23,
    });
    let failure: crate::spine::FrontEndFailure = StageFailure::Stopped(stop.clone());
    let whole = super::whole_failure_ref(&failure)
        .expect("a raw Stop applies to the whole inventory operation");
    assert!(matches!(
        whole,
        StageFailure::Stopped(actual) if actual == stop
    ));

    let report = crate::spine::front_end_report::front_end_failure_report(
        Operation::CheckFences,
        &failure,
    );
    assert_eq!(report.category, Category::Incomplete);
}
