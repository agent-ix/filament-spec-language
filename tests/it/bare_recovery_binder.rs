// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-533 and FR-390 (TC-1333, TC-1071): recipe R's
//! `recovery.predicate`, whose body holds the `sum(receipt in ...)`
//! comprehension, evaluated through the bare route over the handoff files.

use filament_exact::{FieldValue, NodeKey, Value, ValueType};
use fsl_command::checked_handoff::Corpus;
use fsl_eval::value::{CheckedPackageEvaluation, ProtocolSlot, ProtocolSupply, SuppliedValue};
use fsl_package::{BarePackage, BareSupply, ProtocolSlotDescriptor};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use super::checked_handoff::{admitted, request, tree};
use fsl_command::checked_handoff::{evidence, write};

mod checked_state_core;

fn int(value: i64) -> Value {
    Value::Integer(fixture_integer_value(i128::from(value)))
}

/// The recipe R handoff files and the key of its compensation `name`.
struct Recipe {
    _holder: tempfile::TempDir,
    package: Box<filament_contract_model::CheckedPackageV2>,
    identities: fsl_package::ReadIdentityRows,
    equality: fsl_package::ReadEqualityRows,
}

fn recipe() -> Recipe {
    recipe_with(None)
}

/// R's `Full` recover condition as the recipe writes it.
const FULL_RECOVER: &str = "sum<M::Total>(receipt in recoveredFull.receipts: receipt) = targetFull\n            and not activatedFull";

/// R with the `Full` recover condition replaced by `condition`.
fn recipe_with(condition: Option<&str>) -> Recipe {
    recipe_with_declarations(condition, "")
}

fn recipe_with_declarations(condition: Option<&str>, declarations: &str) -> Recipe {
    let holder = tempfile::tempdir().expect("directory");
    let mut request = request("event_position", Corpus::None);
    if condition.is_some() || !declarations.is_empty() {
        let text = std::fs::read_to_string(&request.emit.source).expect("R's unit");
        assert!(
            text.contains(FULL_RECOVER),
            "the recipe text is as expected"
        );
        let unit = holder.path().join("unit.native");
        let text = text.replace(FULL_RECOVER, condition.unwrap_or(FULL_RECOVER));
        let text = text.replace(
            "model M = \"agent-ix/checked-handoff\";",
            &format!("model M = \"agent-ix/checked-handoff\";\n{declarations}"),
        );
        std::fs::write(&unit, text).expect("variant");
        request.emit.source = unit;
    }
    read_recipe(holder, &request)
}

fn read_recipe(
    holder: tempfile::TempDir,
    request: &fsl_command::checked_handoff::CheckedHandoffRequest,
) -> Recipe {
    let out = holder.path().join("handoff");
    write(request, &out).expect("the handoff is written");
    let files = tree(&out);
    let package = admitted(
        &files["checked-package.json"],
        &evidence(request).expect("evidence"),
    );
    let identities = fsl_package::ReadIdentityRows::read(
        &files["identities.json"],
        &package,
        &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("rows");
    let equality =
        fsl_package::ReadEqualityRows::read(&files["equality.json"], &package).expect("rows");
    Recipe {
        _holder: holder,
        package,
        identities,
        equality,
    }
}

impl Recipe {
    fn bare(&self) -> BarePackage<'_> {
        BarePackage::new(&self.package)
            .with_supply(
                BareSupply {
                    identities: &self.identities,
                    equality: Some(&self.equality),
                },
                &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
            )
            .expect("the fixture budget admits the supply")
    }

    fn compensation(&self, name: &str) -> NodeKey {
        let nodes = &self.package.resolved_graph().nodes;
        let node = nodes
            .iter()
            .find(|node| {
                &*node.semantic_form == "compensation"
                    && node.declaration.as_ref().is_some_and(|declaration| {
                        declaration.qualified_name.last().map(|part| &**part) == Some(name)
                    })
            })
            .expect("compensation node");
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        fsl_package::wire_id::WireGraph::new(
            nodes.iter().map(|node| &node.node_id),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("wire ids")
        .key(&node.node_id)
        .expect("key")
    }

    /// `value` of the quantity type `of`: R's amounts are `Money` in `U`.
    fn quantity(of: &ValueType, value: i64) -> Value {
        let ValueType::Quantity(unit) = of else {
            panic!("R's amounts are quantities, not {of:?}");
        };
        Value::Quantity(filament_exact::Quantity::new(
            fixture_rational(value, 1),
            unit.clone(),
        ))
    }

    /// The `Total` quantity of `value` units of `U`.
    fn amount(&self, bare: &BarePackage<'_>, value: i64) -> Value {
        let world = bare.world().expect("world");
        let declaration = world
            .types()
            .composites()
            .find(|record| record.name().ends_with("Recovery"))
            .expect("Recovery is declared");
        let filament_semantic_value::declaration::CompositeShape::Record(fields) =
            declaration.shape()
        else {
            panic!("Recovery is a record");
        };
        let ValueType::Collection(collection) = fields
            .iter()
            .find(|field| field.name() == "receipts")
            .expect("receipts")
            .value_type()
        else {
            panic!("receipts is a collection");
        };
        Self::quantity(collection.element(), value)
    }

    /// `Recovery` carrying `receipts`, built from the package's own declaration.
    fn recovery(&self, bare: &BarePackage<'_>, receipts: &[i64]) -> Value {
        let world = bare.world().expect("world");
        let types = world.types();
        let declaration = types
            .composites()
            .find(|record| record.name().ends_with("Recovery"))
            .expect("Recovery is declared");
        let filament_semantic_value::declaration::CompositeShape::Record(fields) =
            declaration.shape()
        else {
            panic!("Recovery is a record");
        };
        let ValueType::Collection(collection) = fields
            .iter()
            .find(|field| field.name() == "receipts")
            .expect("receipts")
            .value_type()
        else {
            panic!("receipts is a collection");
        };
        let elements = receipts
            .iter()
            .copied()
            .map(|receipt| Self::quantity(collection.element(), receipt))
            .collect();
        types
            .record(
                declaration.key(),
                vec![(
                    "receipts",
                    FieldValue::Present(filament_exact::from_admitted(
                        (**collection).clone(),
                        elements,
                    )),
                )],
            )
            .expect("Recovery")
    }

    /// The `recovery.predicate` of `name` over the three supplied binders.
    fn recover(
        &self,
        name: &str,
        receipts: &[i64],
        target: i64,
        activated: bool,
    ) -> Result<filament_exact::Value, String> {
        let bare = self.bare();
        let node = self.compensation(name);
        let slot = ProtocolSlot {
            node: node.clone(),
            member: "recovery.predicate".to_owned(),
            index: None,
        };
        let selected = bare
            .select_protocol_slot(&ProtocolSlotDescriptor::new(
                node,
                "recovery.predicate",
                None,
            ))
            .map_err(|failure| format!("{failure:?}"))?;
        let values = [
            (format!("recovered{name}"), self.recovery(&bare, receipts)),
            (format!("target{name}"), self.amount(&bare, target)),
            (format!("activated{name}"), Value::Boolean(activated)),
        ];
        let given = ProtocolSupply {
            binders: values
                .into_iter()
                .map(|(binder, value)| {
                    let source = selected
                        .sources()
                        .iter()
                        .find(|source| source.name() == binder)
                        .unwrap_or_else(|| panic!("the slot reads {binder}"));
                    (source.binder().clone(), SuppliedValue::Value(value).into())
                })
                .collect(),
            observation: None,
        };
        let result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            bare.evaluate_protocol_slot(&slot, &given, ctx)
        });
        match result {
            Ok(fsl_eval::value::ProtocolSlotEvaluation::Evaluated(evaluation)) => {
                match evaluation.outcome {
                    filament_eval::FamilyOutcome::Evaluated(
                        filament_exact::Outcome::Completed(value),
                    ) => Ok(value),
                    other => Err(format!("{other:?}")),
                }
            }
            other => Err(format!("{other:?}")),
        }
    }
}

fn holds(result: Result<Value, String>) -> bool {
    match result {
        Ok(Value::Boolean(held)) => held,
        other => panic!("a Boolean outcome: {other:?}"),
    }
}

/// FR-390 "Composed roots from the reader" and FR-517-AC-14: the `sum`
/// comprehension binder a `recover` slot introduces itself projects over the
/// bare route, so R's `Full` recovery predicate
/// (`sum(receipt in recovered.receipts: receipt) = target and not activated`)
/// evaluates from the handoff files alone to the value its text states, for
/// supplies that differ in the receipts, the target and the activation.
#[trace("FR-533-AC-19", "FR-517-AC-14", "TC-1333")]
#[test]
fn full_recovery_predicate_evaluates_through_the_bare_route() {
    let recipe = recipe();
    assert!(holds(recipe.recover("Full", &[2, 3], 5, false)));
    assert!(!holds(recipe.recover("Full", &[2, 3], 6, false)));
    assert!(!holds(recipe.recover("Full", &[2, 3], 5, true)));
    assert!(holds(recipe.recover("Full", &[1, 1, 1, 1], 4, false)));
    assert!(holds(recipe.recover("Full", &[], 0, false)));
}

/// The same for `Partial`, whose predicate holds two comprehensions that share
/// one binder node (`0 < sum(...) and sum(...) < target`), and which reads no
/// `activated` binder.
#[trace("FR-533-AC-19", "FR-517-AC-14", "TC-1333")]
#[test]
fn partial_recovery_predicate_evaluates_through_the_bare_route() {
    let recipe = recipe();
    assert!(holds(recipe.recover("Partial", &[1, 2], 5, false)));
    assert!(!holds(recipe.recover("Partial", &[], 5, false)));
    assert!(!holds(recipe.recover("Partial", &[5], 5, false)));
    assert!(holds(recipe.recover("Partial", &[4], 5, false)));
}

/// A malformed supply is refused, not evaluated: a recovery binder that is not
/// a `Recovery` record, and a supply that omits a binder the predicate reads.
#[trace("FR-533-AC-19", "TC-1333")]
#[test]
fn a_malformed_recovery_supply_is_refused() {
    let recipe = recipe();
    let bare = recipe.bare();
    let node = recipe.compensation("Full");
    let slot = ProtocolSlot {
        node: node.clone(),
        member: "recovery.predicate".to_owned(),
        index: None,
    };
    let selected = bare
        .select_protocol_slot(&ProtocolSlotDescriptor::new(
            node,
            "recovery.predicate",
            None,
        ))
        .expect("selects");
    let supply = |wrong_type: bool, omit: Option<&str>| {
        let values = [
            (
                "recoveredFull",
                if wrong_type {
                    int(5)
                } else {
                    recipe.recovery(&bare, &[2, 3])
                },
            ),
            ("targetFull", recipe.amount(&bare, 5)),
            ("activatedFull", Value::Boolean(false)),
        ];
        ProtocolSupply {
            binders: values
                .into_iter()
                .filter(|(name, _)| Some(*name) != omit)
                .map(|(name, value)| {
                    let source = selected
                        .sources()
                        .iter()
                        .find(|source| source.name() == name)
                        .expect("the slot reads the binder");
                    (source.binder().clone(), SuppliedValue::Value(value).into())
                })
                .collect(),
            observation: None,
        }
    };
    let result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        bare.evaluate_protocol_slot(&slot, &supply(false, None), ctx)
    });
    assert!(result.is_ok(), "the well-formed supply evaluates");
    for (name, given) in [
        ("a wrongly typed binder", supply(true, None)),
        ("a missing binder", supply(false, Some("targetFull"))),
    ] {
        let result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            bare.evaluate_protocol_slot(&slot, &given, ctx)
        });
        assert!(
            matches!(result, Err(filament_eval::CallFailure::Admission(_))),
            "{name} is refused at admission: {result:?}"
        );
    }
}

/// The names of the sources `Full`'s recovery slot lists, in slot order.
fn source_names(recipe: &Recipe) -> Vec<String> {
    let bare = recipe.bare();
    let node = recipe.compensation("Full");
    bare.select_protocol_slot(&ProtocolSlotDescriptor::new(
        node,
        "recovery.predicate",
        None,
    ))
    .expect("selects")
    .sources()
    .iter()
    .map(|source| source.name().to_owned())
    .collect()
}

const FULL_SOURCES: [&str; 3] = ["targetFull", "activatedFull", "recoveredFull"];

/// FR-390 rule 3: the binder a collection query introduces is not a source;
/// the slot lists only the binders the caller supplies.
#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn a_query_binder_is_no_source_of_the_slot() {
    assert_eq!(source_names(&recipe()), FULL_SOURCES);
}

/// A `let` binder over the same predicate: not a source, and the predicate
/// evaluates to the same values.
#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn a_let_binder_is_no_source_and_the_predicate_evaluates() {
    let recipe = recipe_with(Some(
        "let total = sum<M::Total>(receipt in recoveredFull.receipts: receipt) in\n            total = targetFull and not activatedFull",
    ));
    assert_eq!(source_names(&recipe), FULL_SOURCES);
    assert!(holds(recipe.recover("Full", &[2, 3], 5, false)));
    assert!(!holds(recipe.recover("Full", &[2, 3], 4, false)));
    assert!(!holds(recipe.recover("Full", &[2, 3], 5, true)));
}

/// Nested queries with distinct binder names: both are introduced, neither is
/// a source, and the inner body reads the outer binder.
#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn nested_query_binders_are_no_sources_and_the_predicate_evaluates() {
    let recipe = recipe_with(Some(
        "sum<M::Total>(c in filter(a in recoveredFull.receipts: sum<M::Total>(b in recoveredFull.receipts: b) > a): 1 U) = targetFull\n            and not activatedFull",
    ));
    assert_eq!(source_names(&recipe), FULL_SOURCES);
    // Each of the two receipts is below their sum 5, so the count is 2.
    assert!(holds(recipe.recover("Full", &[2, 3], 2, false)));
    assert!(!holds(recipe.recover("Full", &[2, 3], 3, false)));
    // A receipt equal to the sum is not below it.
    assert!(holds(recipe.recover("Full", &[5], 0, false)));
}

/// A binder that has the name of a binder already readable is refused when the
/// unit is checked, so a source and an introduced binder of one slot never
/// share a name and no package holds that pair.
#[trace("FR-390-AC-68", "TC-1071")]
#[test]
fn a_query_binder_named_as_a_source_is_refused_when_the_unit_is_checked() {
    let holder = tempfile::tempdir().expect("directory");
    let mut request = request("event_position", Corpus::None);
    let text = std::fs::read_to_string(&request.emit.source).expect("R's unit");
    let unit = holder.path().join("unit.native");
    std::fs::write(
        &unit,
        text.replace(
            FULL_RECOVER,
            "sum<M::Total>(targetFull in recoveredFull.receipts: targetFull) = targetFull\n            and not activatedFull",
        ),
    )
    .expect("variant");
    request.emit.source = unit;
    let refused = write(&request, &holder.path().join("handoff"));
    let text = format!("{refused:?}");
    assert!(
        text.contains("AmbiguousName") && text.contains("targetFull"),
        "{text}"
    );
}

/// A supply for an introduced binder is a key that is no source of the slot:
/// refused `unknown-member`, naming it.
#[trace("FR-390-AC-68", "TC-1071")]
#[test]
fn a_supply_for_an_introduced_binder_is_refused_as_unknown() {
    let recipe = recipe();
    let bare = recipe.bare();
    let node = recipe.compensation("Full");
    let slot = ProtocolSlot {
        node: node.clone(),
        member: "recovery.predicate".to_owned(),
        index: None,
    };
    let selected = bare
        .select_protocol_slot(&ProtocolSlotDescriptor::new(
            node,
            "recovery.predicate",
            None,
        ))
        .expect("selects");
    let nodes = &recipe.package.resolved_graph().nodes;
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let graph = fsl_package::wire_id::WireGraph::new(
        nodes.iter().map(|node| &node.node_id),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("wire ids");
    let introduced = nodes
        .iter()
        .filter(|node| &*node.semantic_form == "parameter")
        .find(|node| {
            let key = graph.key(&node.node_id).expect("key");
            let text = format!("{:?}", node.body);
            text.contains("\"receipt\"") && !selected.sources().iter().any(|s| *s.binder() == key)
        })
        .expect("the introduced binder");
    let mut binders: Vec<_> = selected
        .sources()
        .iter()
        .map(|source| {
            let value = match source.name() {
                "recoveredFull" => recipe.recovery(&bare, &[2, 3]),
                "targetFull" => recipe.amount(&bare, 5),
                _ => Value::Boolean(false),
            };
            (source.binder().clone(), SuppliedValue::Value(value).into())
        })
        .collect();
    let given = ProtocolSupply {
        binders: binders.clone().into_iter().collect(),
        observation: None,
    };
    let result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        bare.evaluate_protocol_slot(&slot, &given, ctx)
    });
    assert!(result.is_ok());
    binders.push((
        graph.key(&introduced.node_id).expect("key"),
        SuppliedValue::Value(int(1)).into(),
    ));
    let given = ProtocolSupply {
        binders: binders.into_iter().collect(),
        observation: None,
    };
    let result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        bare.evaluate_protocol_slot(&slot, &given, ctx)
    });
    let Err(filament_eval::CallFailure::Admission(refusal)) = result else {
        panic!("the extra supply is refused");
    };
    let filament_eval::CallAdmissionFailure::Refused(refused) = *refusal else {
        panic!("a refusal");
    };
    assert_eq!(refused.record.catalog.code(), "invalid_runtime_input");
    assert_eq!(refused.record.catalog.cause(), "unknown-member");
}

/// One recover condition of `Full` and the supplies it is evaluated over:
/// (receipts, target, activated, expected).
type Supplies = [(&'static [i64], i64, bool, bool)];

fn assert_form(condition: &str, supplies: &Supplies) {
    let recipe = recipe_with(Some(condition));
    assert_eq!(source_names(&recipe), FULL_SOURCES, "{condition}");
    for (receipts, target, activated, expected) in supplies {
        assert_eq!(
            holds(recipe.recover("Full", receipts, *target, *activated)),
            *expected,
            "{condition} over {receipts:?}, {target}, {activated}"
        );
    }
}

/// Each operation FR-390 rule 3 names, over a well-typed condition: the
/// introduced binder is no source and the predicate evaluates to its text.
#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn forall_binder_is_no_source() {
    assert_form(
        "forall(x in recoveredFull.receipts: x <= targetFull) and not activatedFull",
        &[
            (&[2, 3], 3, false, true),
            (&[2, 3], 2, false, false),
            (&[2, 3], 3, true, false),
        ],
    );
}

#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn exists_binder_is_no_source() {
    assert_form(
        "exists(x in recoveredFull.receipts: x <= targetFull and x >= targetFull) and not activatedFull",
        &[
            (&[2, 3], 3, false, true),
            (&[2, 3], 4, false, false),
            (&[2, 3], 3, true, false),
        ],
    );
}

#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn filter_binder_is_no_source() {
    assert_form(
        "sum<M::Total>(y in filter(x in recoveredFull.receipts: x > 2 U): 1 U) = targetFull and not activatedFull",
        &[
            (&[2, 3, 4], 2, false, true),
            (&[2, 3, 4], 1, false, false),
            (&[1, 2], 0, false, true),
        ],
    );
}

#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn map_binder_is_no_source() {
    assert_form(
        "sum<M::Total>(y in map(x in recoveredFull.receipts: x): y) = targetFull and not activatedFull",
        &[
            (&[2, 3], 5, false, true),
            (&[2, 3], 4, false, false),
            (&[2, 3], 5, true, false),
        ],
    );
}

/// A genuine case arm binds its payload inside the recover condition. The
/// handoff admits, the arm binder is no caller source, and the source and
/// bytes routes return the authored Boolean values.
#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[trace("TC-1333", "FR-533-AC-20")]
#[test]
fn a_case_arm_binder_in_a_recover_condition_is_admitted_and_evaluates() {
    assert_case_arm_union("");
    assert_case_arm_union("union Unrelated { Other, Payload(Boolean) }");
}

#[trace("TC-1333", "FR-533-AC-20")]
#[test]
fn an_unrepresented_union_payload_does_not_poison_an_unrelated_slot() {
    assert_case_arm_union("");
    assert_case_arm_union(
        "tuple Pair(Boolean, Boolean);\nunion Unrelated { Other, Payload(Pair) }",
    );
}

#[trace("TC-1333", "FR-533-AC-20")]
#[test]
fn a_selected_union_with_an_unrepresented_payload_refuses_before_charging() {
    let recipe = recipe_with_declarations(
        Some("case Unrelated::Other { Other: true; Payload(p): true; }"),
        "tuple Pair(Boolean, Boolean);\nunion Unrelated { Other, Payload(Pair) }",
    );
    assert_eq!(
        recipe.identities.source_tuples().len(),
        1,
        "Pair is the sole tuple witness"
    );
    let identities_without_pair = fsl_package::ReadIdentityRows::of_rows(
        &recipe.package,
        recipe.identities.declarations().to_vec(),
        recipe.identities.fields().to_vec(),
        recipe.identities.source_records().to_vec(),
        recipe.identities.source_unions().to_vec(),
    );
    let bare = BarePackage::new(&recipe.package)
        .with_supply(
            BareSupply {
                identities: &identities_without_pair,
                equality: Some(&recipe.equality),
            },
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("omitting the tuple projection retains valid admitted wire and its union row");
    let slot = ProtocolSlot {
        node: recipe.compensation("Full"),
        member: "recovery.predicate".to_owned(),
        index: None,
    };
    let failure = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        bare.evaluate_protocol_slot(
            &slot,
            &ProtocolSupply {
                binders: Vec::new(),
                observation: None,
            },
            ctx,
        )
    })
    .expect_err(
        "the selected union requires its payload's representation even for a nullary variant",
    );
    let filament_eval::CallFailure::Admission(failure) = failure else {
        panic!("the missing projection refuses during admission: {failure:?}")
    };
    let filament_eval::CallAdmissionFailure::Refused(record) = *failure else {
        panic!("the missing projection produces a typed refusal")
    };
    assert_eq!(
        record.record.fields.get("reason").map(String::as_str),
        Some("missing-type-representation")
    );
}

fn assert_case_arm_union(unrelated: &str) {
    use fsl_foundation::SourceIdentity;
    use fsl_replay::spine::{self, DependencyInput, ParseRequest, SpineLimits, SuppliedLibrary};

    let holder = tempfile::tempdir().expect("directory");
    let mut request = request("event_position", Corpus::None);
    let text = std::fs::read_to_string(&request.emit.source).expect("R's unit");
    let unit = holder.path().join("unit.native");
    let condition = "let total = (case Shape::Circle(sum<M::Total>(receipt in recoveredFull.receipts: receipt)) { Empty: targetFull; Circle(r): r; }) in total <= targetFull and total >= targetFull and not activatedFull";
    let declarations = format!("model M = \"agent-ix/checked-handoff\";\nunion Shape {{ Empty, Circle(M::Total) }}\n{unrelated}");
    std::fs::write(
        &unit,
        text.replace(FULL_RECOVER, condition)
            .replace("model M = \"agent-ix/checked-handoff\";", &declarations),
    )
    .expect("variant");
    request.emit.source = unit;

    let source = SourceIdentity::new("local", format!("source:{}", request.emit.source.display()));
    let bytes = std::fs::read(&request.emit.source).expect("the authored case-arm unit");
    let models = request
        .emit
        .models
        .iter()
        .map(|path| std::fs::read(path).expect("the recipe's model"))
        .collect::<Vec<_>>();
    let packages = fsl_model_intake::package_input(models.iter().map(Vec::as_slice))
        .expect("the selected model");
    let dependencies = DependencyInput::new(
        request
            .emit
            .libraries
            .iter()
            .map(|(identity, path)| SuppliedLibrary {
                identity: identity.clone(),
                source: SourceIdentity::new("local", format!("library:{}", path.display())),
                path: path.display().to_string(),
                bytes: std::fs::read(path).expect("the recipe's library"),
            })
            .collect::<Vec<_>>(),
    )
    .expect("the selected library");
    let limits = SpineLimits::default();
    let cancel = filament_exact::Cancel::new();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let parsed = spine::parse(
        &ParseRequest {
            source: &source,
            path: &request.emit.source.display().to_string(),
            bytes: &bytes,
        },
        limits.source,
        &cancel,
    )
    .expect("the case-arm unit parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("the model is selected")
        .into_value();
    let checked = spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            request.emit.package_name.clone(),
            &models,
            &dependencies,
            limits,
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .expect("the genuine case-arm unit checks")
    .into_value();
    let source = checked.package();
    let source_protocol = source.checked().protocol("Flow").expect("Flow");
    let full = source_protocol
        .obligations()
        .compensations()
        .iter()
        .position(|template| template.name() == "Full")
        .expect("Full");
    let source_slot = ProtocolSlot {
        node: source
            .checked()
            .protocol_node_keys("Flow")
            .expect("Flow's keys")
            .compensations()[&full]
            .clone(),
        member: "recovery.predicate".to_owned(),
        index: None,
    };
    let view = fsl_package::evaluation_view::evaluation_view(source);
    let source_selected = view
        .select_protocol_slot(&ProtocolSlotDescriptor::new(
            source_slot.node.clone(),
            "recovery.predicate",
            None,
        ))
        .expect("the source recovery predicate selects");
    let recipe = read_recipe(holder, &request);
    assert_eq!(
        source_names(&recipe),
        FULL_SOURCES,
        "the arm binder is no source"
    );
    let bare = recipe.bare();
    for declaration in source.checked().scope().types().composites() {
        let filament_semantic_value::declaration::CompositeShape::Union(members) =
            declaration.shape()
        else {
            continue;
        };
        let row = recipe.identities.source_unions().iter()
            .find(|row| row.type_handle == declaration.key())
            .expect("every authored union, including an unrelated unsupported union, has its genuine carrier row");
        assert_eq!(row.members.len(), members.len());
        for (carried, declared) in row.members.iter().zip(members) {
            assert_eq!(Some(&carried.member), declared.member());
            assert_eq!(carried.payload.as_slice(), declared.positions());
        }
    }
    let world = bare.world().expect("the admitted source unions project");
    for declaration in source.checked().scope().types().composites() {
        if matches!(
            declaration.shape(),
            filament_semantic_value::declaration::CompositeShape::Union(_)
        ) {
            assert_eq!(
                world.types().composite(declaration.key().clone()),
                Some(declaration),
                "the original union handle, sealed member identities and payload order survive the bytes route, including an unselected union with an unrepresented payload"
            );
        }
    }
    let bare_slot = ProtocolSlot {
        node: recipe.compensation("Full"),
        member: "recovery.predicate".to_owned(),
        index: None,
    };
    let missing_union_rows = fsl_package::ReadIdentityRows::of_rows(
        &recipe.package,
        recipe.identities.declarations().to_vec(),
        recipe.identities.fields().to_vec(),
        recipe.identities.source_records().to_vec(),
        Vec::new(),
    );
    let missing_union = BarePackage::new(&recipe.package)
        .with_supply(
            BareSupply {
                identities: &missing_union_rows,
                equality: Some(&recipe.equality),
            },
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("omitting union rows is a missing projection, not a malformed package");
    let selected = bare
        .select_protocol_slot(&ProtocolSlotDescriptor::new(
            bare_slot.node.clone(),
            "recovery.predicate",
            None,
        ))
        .expect("the admitted recovery predicate selects");
    let bare_names: Vec<&str> = selected
        .sources()
        .iter()
        .map(|source| source.name())
        .collect();
    let source_route_names: Vec<&str> = source_selected
        .sources()
        .iter()
        .map(|source| source.name())
        .collect();
    assert_eq!(
        bare_names, source_route_names,
        "both routes list the same sources"
    );
    for (receipts, target, activated, expected) in [
        (&[2, 3][..], 5, false, true),
        (&[2, 3][..], 4, false, false),
        (&[2, 3][..], 6, false, false),
        (&[2, 3][..], 5, true, false),
        (&[][..], 0, false, true),
        (&[1, 5][..], 5, false, false),
    ] {
        let values = [
            ("recoveredFull", recipe.recovery(&bare, receipts)),
            ("targetFull", recipe.amount(&bare, target)),
            ("activatedFull", Value::Boolean(activated)),
        ];
        let fixture = FixtureContext::new();
        let supply = ProtocolSupply {
            binders: values
                .iter()
                .map(|(name, value)| {
                    let binder = source_selected
                        .sources()
                        .iter()
                        .find(|source| source.name() == *name)
                        .expect("a caller source")
                        .binder()
                        .clone();
                    (
                        binder,
                        SuppliedValue::Value(
                            value
                                .checked_copy(fixture.bounds(), fixture.storage())
                                .expect("fixture supplied value copies within bounds"),
                        )
                        .into(),
                    )
                })
                .collect(),
            observation: None,
        };
        let source_result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            source.evaluate_protocol_slot(&source_slot, &supply, ctx)
        })
        .expect("the source evaluates");
        let bare_supply = ProtocolSupply {
            binders: values
                .iter()
                .map(|(name, value)| {
                    let binder = selected
                        .sources()
                        .iter()
                        .find(|source| source.name() == *name)
                        .expect("a caller source on the bare route")
                        .binder()
                        .clone();
                    (
                        binder,
                        SuppliedValue::Value(
                            value
                                .checked_copy(fixture.bounds(), fixture.storage())
                                .expect("fixture supplied value copies within bounds"),
                        )
                        .into(),
                    )
                })
                .collect(),
            observation: None,
        };
        let bare_result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            bare.evaluate_protocol_slot(&bare_slot, &bare_supply, ctx)
        })
        .expect("the bare route constructs and matches the source union");
        let fsl_eval::value::ProtocolSlotEvaluation::Evaluated(bare_evaluation) = bare_result
        else {
            panic!("the bare route returns an evaluation")
        };
        let fsl_eval::value::ProtocolSlotEvaluation::Evaluated(source_evaluation) = source_result
        else {
            panic!("the source returns an evaluation")
        };
        assert_eq!(
            completed_boolean(&source_evaluation.outcome),
            Some(expected),
            "receipts={receipts:?}, target={target}, activated={activated}"
        );
        assert_eq!(completed_boolean(&bare_evaluation.outcome), Some(expected));
        let failure = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            missing_union.evaluate_protocol_slot(&bare_slot, &bare_supply, ctx)
        })
        .expect_err("a union without its original declaration projection refuses");
        let filament_eval::CallFailure::Admission(failure) = failure else {
            panic!("the missing projection refuses during admission")
        };
        let filament_eval::CallAdmissionFailure::Refused(record) = *failure else {
            panic!("the missing projection produces a typed refusal")
        };
        assert_eq!(
            record.record.fields.get("reason").map(String::as_str),
            Some("missing-type-representation")
        );
    }
}

/// A binder the body never reads is no source and the predicate evaluates
/// (it is not a refusal), also nested inside another query.
#[trace("FR-390-AC-68", "TC-1071", "TC-1333")]
#[test]
fn a_binder_the_body_never_reads_is_no_source() {
    assert_form(
        "sum<M::Total>(unused in recoveredFull.receipts: 1 U) = targetFull and not activatedFull",
        &[(&[2, 3], 2, false, true), (&[2, 3], 3, false, false)],
    );
    assert_form(
        "sum<M::Total>(c in filter(a in recoveredFull.receipts: size(map(unused in recoveredFull.receipts: true)) = 2 and a > 0 U): 1 U) = targetFull and not activatedFull",
        &[(&[2, 3], 2, false, true), (&[2, 3], 3, false, false)],
    );
}

fn completed_boolean(outcome: &filament_eval::FamilyOutcome<Value>) -> Option<bool> {
    match outcome {
        filament_eval::FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(
            Value::Boolean(value),
        )) => Some(*value),
        _ => None,
    }
}

/// The queries of FR-046-AC-3 over the three items `2, 2, 3` read from
/// `items`, with `unit` the suffix of a literal (` U` or empty), each with the
/// result its text states: (label, expression, expected). The last two are
/// controls that a deduplicating query would satisfy, so they are false.
pub(super) fn duplicate_query_cases(
    items: &str,
    unit: &str,
    count_type: &str,
) -> Vec<(&'static str, String, bool)> {
    let twos = format!("filter(x in {items}: x = 2{unit})");
    let flags = format!("map(x in {items}: x = 2{unit})");
    vec![
        ("filter keeps both 2s", format!("size({twos}) = 2"), true),
        (
            "filter keeps the 2s in order",
            format!("sum<M::Total>(y in {twos}: y) = 4{unit}"),
            true,
        ),
        (
            "map keeps one result per item",
            format!("size({flags}) = 3"),
            true,
        ),
        (
            "map keeps both true results",
            format!("count<{count_type}>(b in {flags}: b) = 2"),
            true,
        ),
        ("size", format!("size({items}) = 3"), true),
        (
            "count of 2",
            format!("count<{count_type}>(x in {items}: x = 2{unit}) = 2"),
            true,
        ),
        (
            "sum",
            format!("sum<M::Total>(x in {items}: x) = 7{unit}"),
            true,
        ),
        (
            "a deduplicated filter would not hold",
            format!("size({twos}) = 1"),
            false,
        ),
        (
            "a deduplicated sum would not hold",
            format!("sum<M::Total>(x in {items}: x) = 5{unit}"),
            false,
        ),
    ]
}

/// The handoff of the FR-046-AC-3 fixture
/// `unit-duplicate-queries.native`, whose `Full` and `Partial` `recover`
/// slots host the duplicate-preserving queries over `Recovery.receipts`.
fn duplicate_queries_recipe() -> Recipe {
    let holder = tempfile::tempdir().expect("directory");
    let mut request = request("event_position", Corpus::None);
    request.emit.source =
        std::path::PathBuf::from("examples/checked-handoff/unit-duplicate-queries.native");
    read_recipe(holder, &request)
}

impl Recipe {
    /// The `recovery.predicate` of `name` with `recovered{name}` carrying
    /// `receipts`, the one binder the fixture's slots read, as its Boolean.
    fn recover_receipts(&self, name: &str, receipts: &[i64]) -> bool {
        let bare = self.bare();
        let node = self.compensation(name);
        let selected = bare
            .select_protocol_slot(&ProtocolSlotDescriptor::new(
                node.clone(),
                "recovery.predicate",
                None,
            ))
            .unwrap_or_else(|failure| panic!("{name}: the slot is selected: {failure:?}"));
        let binder = format!("recovered{name}");
        let [source] = selected.sources() else {
            panic!("{name}: the slot reads only {binder}");
        };
        assert_eq!(source.name(), binder);
        let given = ProtocolSupply {
            binders: vec![(
                source.binder().clone(),
                SuppliedValue::Value(self.recovery(&bare, receipts)).into(),
            )],
            observation: None,
        };
        let slot = ProtocolSlot {
            node,
            member: "recovery.predicate".to_owned(),
            index: None,
        };
        let result = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            bare.evaluate_protocol_slot(&slot, &given, ctx)
        });
        match result {
            Ok(fsl_eval::value::ProtocolSlotEvaluation::Evaluated(evaluation)) => {
                match evaluation.outcome {
                    filament_eval::FamilyOutcome::Evaluated(
                        filament_exact::Outcome::Completed(Value::Boolean(held)),
                    ) => held,
                    other => panic!("{name}: a completed Boolean, not {other:?}"),
                }
            }
            other => panic!("{name}: an evaluation, not {other:?}"),
        }
    }
}

/// FR-046-AC-3 (TC-127 "Admitted-artifact host"), the admitted-artifact leg: the
/// receipts `2, 2, 3` of `Recovery`, evaluated from the handoff files alone
/// in the `recover` slots of `unit-duplicate-queries.native`. `Full` holds:
/// filter keeps both 2s, map keeps one result per receipt and both true
/// results, size is 3, the count of 2 in `Count` 0..5 is 2 and the sum is 7.
/// `Partial`, the values a deduplicating query would give, does not. Over the
/// deduplicated receipts `2, 3` the two invert. The fixture is read over R with
/// the unit `U`, projected through the equality file's source-owned unit rows.
#[trace("FR-046-AC-3", "TC-127")]
#[test]
fn duplicate_queries_over_the_receipts_evaluate_from_the_handoff_files() {
    let recipe = duplicate_queries_recipe();
    assert!(recipe.recover_receipts("Full", &[2, 2, 3]));
    assert!(!recipe.recover_receipts("Partial", &[2, 2, 3]));
    assert!(!recipe.recover_receipts("Full", &[2, 3]));
    assert!(recipe.recover_receipts("Partial", &[2, 3]));
}

impl Recipe {
    /// This recipe's equality rows with `source_units` in place of the
    /// equality file's own source-unit rows.
    fn equality_with(
        &self,
        source_units: Vec<filament_contract_model::SelectedSourceUnitRow>,
    ) -> fsl_package::ReadEqualityRows {
        fsl_package::ReadEqualityRows::of_rows(
            &self.package,
            self.equality.applications().to_vec(),
            self.equality.facts().to_vec(),
            source_units,
        )
    }

    /// The bare package over this recipe's identity rows and `equality`.
    fn bare_over<'a>(
        &'a self,
        equality: &'a fsl_package::ReadEqualityRows,
    ) -> Result<BarePackage<'a>, fsl_package::NativeJoinFailure> {
        BarePackage::new(&self.package).with_supply(
            BareSupply {
                identities: &self.identities,
                equality: Some(equality),
            },
            &mut fsl_package::V2ReadLimits::fixture().native_join_budget(),
        )
    }
}

/// FR-533 "Types the bytes cannot project": the unit `U` is typed only from
/// the equality file's source-unit rows. A supply whose rows select no source
/// unit holds no `Recovery` and the slot that reads it is refused rather than
/// evaluated over a record of another shape or a unit it cannot resolve.
#[trace("TC-1333", "FR-533-AC-19")]
#[test]
fn a_supply_without_the_source_unit_rows_leaves_recovery_unrepresented() {
    let recipe = recipe();
    let equality = recipe.equality_with(Vec::new());
    let bare = recipe.bare_over(&equality).expect("the supply is admitted");
    let world = bare.world().expect("world");
    assert!(world
        .types()
        .composites()
        .all(|record| !record.name().ends_with("Recovery")));
    let refused = bare
        .select_protocol_slot(&ProtocolSlotDescriptor::new(
            recipe.compensation("Full"),
            "recovery.predicate",
            None,
        ))
        .map(|selected| selected.sources().len())
        .unwrap_err();
    assert!(
        format!("{refused:?}").contains("Equality(Unknown)"),
        "{refused:?}"
    );
}

impl Recipe {
    /// The refusal the bare route gives `rows` as the source-unit rows of its
    /// equality file: the supply's, the world's, or `None` when the world holds.
    fn refusal_over(
        &self,
        rows: Vec<filament_contract_model::SelectedSourceUnitRow>,
    ) -> Option<String> {
        let equality = self.equality_with(rows);
        match self.bare_over(&equality) {
            Err(refusal) => Some(format!("{refusal:?}")),
            Ok(bare) => bare.world().err().map(|refusal| format!("{refusal:?}")),
        }
    }

    /// R's one source-unit row.
    fn unit_row(&self) -> filament_contract_model::SelectedSourceUnitRow {
        let [row] = self.equality.source_units() else {
            panic!("R declares one source unit");
        };
        row.clone()
    }
}

/// FR-533 "Types the bytes cannot project": a source-unit row that names a
/// unit identity the package's unit node does not carry (here the identity of
/// a protocol node) gives no unit table. The identity witness is unknown, so
/// the bare route never evaluates a quantity of a unit it cannot resolve.
#[trace("TC-1333", "FR-533-AC-19")]
#[test]
fn a_source_unit_row_naming_no_defined_unit_refuses_the_bare_route() {
    let recipe = recipe();
    let row = recipe.unit_row();
    let foreign = filament_contract_model::SelectedSourceUnitRow::new(
        row.structural_node.clone(),
        row.source_authority.clone(),
        row.source_identity.clone(),
        row.qualified_declaration.clone(),
        filament_exact::UnitId::Declared(recipe.compensation("Full")),
    );
    let refused = recipe.refusal_over(vec![foreign]).expect("a refusal");
    assert!(refused.contains("Identity(Unknown)"), "{refused}");
}

/// FR-533 "Types the bytes cannot project": a source-unit row whose node is no
/// unit of the package (a protocol node) is not joined by Contract IR, so no
/// unit table is built from it.
#[trace("TC-1333", "FR-533-AC-19")]
#[test]
fn a_source_unit_row_naming_no_unit_node_refuses_the_bare_route() {
    let recipe = recipe();
    let row = recipe.unit_row();
    let protocol = recipe
        .package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &*node.semantic_form == "compensation")
        .expect("a compensation node")
        .node_id
        .clone();
    let wrong = filament_contract_model::SelectedSourceUnitRow::new(
        protocol,
        row.source_authority.clone(),
        row.source_identity.clone(),
        row.qualified_declaration.clone(),
        row.unit_id.clone(),
    );
    let refused = recipe.refusal_over(vec![wrong]).expect("a refusal");
    assert!(refused.contains("Identity(Unknown)"), "{refused}");
}

/// FR-533 "Types the bytes cannot project": a source-unit row selected twice
/// is a competing witness Contract IR refuses.
#[trace("TC-1333", "FR-533-AC-19")]
#[test]
fn a_repeated_source_unit_row_refuses_the_bare_route() {
    let recipe = recipe();
    let row = recipe.unit_row();
    let refused = recipe
        .refusal_over(vec![row.clone(), row])
        .expect("a refusal");
    assert!(refused.contains("Identity(Unknown)"), "{refused}");
}

/// FR-533 / FR-358: the unit definition read is charged to the caller's one
/// native allowance. A work allowance that pays the identity join but not the
/// unit read is a `UnitDefinitions` denial carrying the stage diagnostic and
/// the `i2.work_units` setting, never an unknown witness.
#[trace("TC-1333", "FR-533-AC-19")]
#[test]
fn the_unit_definition_read_is_charged_to_the_native_budget() {
    let recipe = recipe();
    let attempt = |work: u64| {
        let mut budget = fsl_package::NativeJoinLimits::new(work, u64::MAX).budget();
        BarePackage::new(&recipe.package)
            .with_supply(
                BareSupply {
                    identities: &recipe.identities,
                    equality: Some(&recipe.equality),
                },
                &mut budget,
            )
            .map(|_| ())
    };
    // The least allowance the whole supply needs.
    let (mut low, mut high) = (0_u64, u64::MAX / 2);
    while low < high {
        let middle = low + (high - low) / 2;
        if attempt(middle).is_ok() {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    let denial = (0..low)
        .rev()
        .find_map(|work| match attempt(work) {
            Err(failure)
                if matches!(
                    failure.native(),
                    fsl_package::NativeJoinCause::UnitDefinitions { .. }
                ) =>
            {
                Some(failure)
            }
            _ => None,
        })
        .expect("an allowance pays the join but not the unit read");
    assert_eq!(denial.setting(), Some(fsl_foundation::Setting::I2WorkUnits));
    assert!(denial.limit().is_some(), "{denial:?}");
}
