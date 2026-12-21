// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1416 (FR-577, FR-121-AC-37): a postcondition's range obligations are
//! discharged from its operation's unit preconditions and from difference
//! bounds between stable paths, over the `test/bank` fixture.
//!
//! Every compile of the bank unit goes through `fsl_replay_spine::spine::call_site` with the
//! `Bank::Account::withdraw` operation selection; the two function units
//! (steps 3 and 12) go through it with a function selection.

use super::frame::identifier;
use super::frame_replay::unit_for;
use super::state_clause_replay;
use super::*;
use filament_exact::{Integer, ValueType};
use fsl_foundation::QualifiedName;
use fsl_replay_engine::spine::call_site;
use fsl_replay_spine::spine::call_site::{CallSite, CallSiteInputs, CallSiteRefusal, OperationSite};
use fsl_replay_spine::spine::{CallOutcome, CallRefusal, OperationName};

const BANK: &str = "test/bank";

/// How `Premium`, a subtype of `Account`, is declared.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Premium {
    /// No `Premium` type.
    Absent,
    /// `Premium` inherits `withdraw`.
    Inherits,
    /// `Premium` redeclares `withdraw` with `redefines` `Account/withdraw`.
    Redefines,
}

/// The `test/bank` fixture variants.
#[derive(Clone, Copy)]
struct Bank {
    premium: Premium,
    deposit: bool,
    /// A kept `requires` clause `amount <= self.balance` on `withdraw`.
    requires: bool,
    /// `withdraw` returns a Boolean `result`, so a postcondition's parameters
    /// sit one slot after a precondition's.
    result: bool,
}

const PLAIN: Bank = Bank {
    premium: Premium::Absent,
    deposit: false,
    requires: false,
    result: false,
};

fn id(path: &str) -> String {
    format!("ix://{BANK}/{path}")
}

fn generated(identity: &str) -> serde_json::Value {
    json!({"generated": {
        "generatorIdentity": identity,
        "generatorVersion": "1.0.0",
        "inputIdentities": [identity],
    }})
}

fn field(owner: &str, name: &str) -> serde_json::Value {
    let identity = id(&format!("{owner}/{name}"));
    json!({
        "identity": identity,
        "name": name,
        "typeRef": id("Amount"),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": generated(&identity),
    })
}

/// The clause id of `Account`'s kept `requires`, which `withdraw` names.
const KEPT_REQUIRES: &str = "keptCanAfford";

/// `name(amount: Int[0, 100])` on `owner`, modifying `Account/balance`; with
/// `requires`, its `pre` names [`KEPT_REQUIRES`].
fn operation_of(
    owner: &str,
    name: &str,
    redefines: Option<&str>,
    requires: bool,
    returns: bool,
) -> serde_json::Value {
    let identity = id(&format!("{owner}/{name}"));
    let parameter = format!("{identity}/amount");
    let origin = json!({"source": {
        "sourceIdentity": id("spec"),
        "path": "spec.qspec",
        "startLine": 1,
        "startColumn": 1,
    }});
    let mut operation = json!({
        "identity": identity,
        "name": name,
        "params": [{
            "identity": parameter,
            "name": "amount",
            "typeRef": id("Amount"),
            "presence": "required",
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": generated(&parameter),
        }],
        "pre": [],
        "post": [],
        "origin": origin.clone(),
        "frame": {"modifies": [id("Account/balance")], "creates": [], "deletes": []},
    });
    if returns {
        operation["returns"] = json!({
            "typeRef": "ix://filament/native/Boolean",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        });
    }
    if requires {
        operation["pre"] = json!([KEPT_REQUIRES]);
    }
    if let Some(parent) = redefines {
        operation["redefines"] = json!(id(&format!("{parent}/{name}")));
    }
    operation
}

fn object_type(
    name: &str,
    supertypes: &[&str],
    fields: Vec<serde_json::Value>,
    operations: Vec<serde_json::Value>,
) -> serde_json::Value {
    let identity = id(name);
    json!({
        "identity": identity,
        "displayName": identity,
        "kind": {"module": BANK, "name": "object_type"},
        "roles": [],
        "origin": generated(&identity),
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": supertypes.iter().map(|name| id(name)).collect::<Vec<_>>(),
        "fields": fields,
        "operations": operations,
    })
}

impl Bank {
    /// The `test/bank` domain package: `Account` with `balance` and `limit`
    /// (`Int[0, 100]`), the `accounts` population and `withdraw`.
    fn document(self) -> Vec<u8> {
        let amount = id("Amount");
        let bound = |keyword: &str, value: &str| {
            json!({
                "identity": format!("{amount}/constraints/{keyword}"),
                "keyword": keyword,
                "operands": {"value": value},
                "appliesTo": "ix://filament/native/Integer",
                "diagnosticCode": format!("bound.{keyword}"),
                "origin": generated(&amount),
            })
        };
        let mut account_operations = vec![operation_of(
            "Account",
            "withdraw",
            None,
            self.requires,
            self.result,
        )];
        if self.deposit {
            account_operations.push(operation_of("Account", "deposit", None, false, false));
        }
        let mut types = vec![
            json!({
                "identity": amount,
                "displayName": amount,
                "kind": {"module": BANK, "name": "value_type"},
                "roles": [],
                "origin": generated(&amount),
                "extensions": [],
                "unknownPolicy": "reject",
                "scalar": "integer",
                "constraints": [bound("min", "0"), bound("max", "100")],
            }),
            object_type(
                "Account",
                &[],
                vec![field("Account", "balance"), field("Account", "limit")],
                account_operations,
            ),
        ];
        if self.requires {
            let identity = id(&format!("Account/{KEPT_REQUIRES}"));
            types[1]["clauses"] = json!([{
                "identity": identity,
                "clauseId": KEPT_REQUIRES,
                "language": "filament",
                "text": "amount <= self.balance",
                "origin": generated(&identity),
            }]);
        }
        match self.premium {
            Premium::Absent => {}
            Premium::Inherits => types.push(object_type("Premium", &["Account"], vec![], vec![])),
            Premium::Redefines => types.push(object_type(
                "Premium",
                &["Account"],
                vec![],
                vec![operation_of(
                    "Premium",
                    "withdraw",
                    Some("Account"),
                    false,
                    false,
                )],
            )),
        }
        let population = id("accounts");
        let kind = |name: &str| {
            json!({
                "kind": {"module": BANK, "name": name},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": "record",
                    "members": {},
                    "meaning": format!("filament.meaning.model.{}/v1", name.replace('_', "-")),
                },
            })
        };
        json!({
            "contractVersion": "2.0.0",
            "canonicalization": {"algorithm": "rfc8785-v1"},
            "source": {"identity": id("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
            "package": {
                "identity": BANK,
                "version": "1.0.0",
                "mappingVersions": [],
                "profileVersions": [],
            },
            "occurrences": [],
            "extensions": [],
            "constructs": [kind("object_type"), kind("population"), kind("value_type")],
            "types": types,
            "populations": [{
                "identity": population,
                "displayName": population,
                "kind": {"module": BANK, "name": "population"},
                "members": [id("Account")],
                "extent": "closed",
                "origin": generated(&population),
            }],
        })
        .to_string()
        .into_bytes()
    }
}

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.model.complete/v1\";\n";

const CAN_AFFORD: &str =
    "pre CanAfford using v on Bank::Account::withdraw { amount <= self.balance }\n";
const DEBITED: &str = "post Debited using v on Bank::Account::withdraw \
                       { self.balance = pre(self.balance) - amount }\n";
const NON_NEGATIVE: &str =
    "invariant NonNegative using v on Bank::Account at current { self.balance >= 0 }\n";

/// The clause `kind name using v on Bank::<context>::withdraw { body }`.
fn clause(kind: &str, name: &str, context: &str, body: &str) -> String {
    format!("{kind} {name} using v on Bank::{context}::withdraw {{ {body} }}\n")
}

/// The bank unit's text over the given clauses.
fn unit(clauses: &[&str]) -> String {
    format!("{HEADER}model Bank = {BANK:?};\n{}", clauses.concat())
}

fn withdraw() -> OperationName {
    OperationName {
        model: identifier("Bank"),
        object: identifier("Account"),
        operation: identifier("withdraw"),
    }
}

/// `call_site` over the bank unit with `Bank::Account::withdraw`.
fn bank_site(bank: Bank, unit: &str) -> Result<CallSite<OperationSite>, Box<CallSiteRefusal>> {
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [bank.document().as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("fixture model packages admit");
    let dependencies = DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let exec = fixture.exec();
    call_site(
        &fsl_cst::ParserContext::new(),
        source(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new(
            "fixture".to_owned(),
            "bank.native",
            unit.as_bytes(),
        ),
        CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &withdraw(),
        &exec,
    )
}

/// The first refusal of `result`, a `Compile` refusal with its message.
fn refusal(result: Result<impl std::fmt::Debug, Box<CallSiteRefusal>>) -> String {
    let refused = result.expect_err("the unit is refused");
    let CallSiteRefusal::Compile { code, message, .. } = *refused else {
        panic!("expected a Compile refusal, got {refused:?}");
    };
    assert_eq!(code, fsl_foundation::Code::UndefinedExpression, "{message}");
    assert!(message.contains("unproved-range"), "{message}");
    message
}

/// Assert that `unit` over `bank` refuses at the arithmetic node `at`.
fn refuses_at(bank: Bank, unit: &str, at: &str) -> String {
    let message = refusal(bank_site(bank, unit));
    assert!(message.contains(at), "{message}");
    message
}

/// Assert that `unit` over `bank` checks.
fn checks(bank: Bank, unit: &str) {
    if let Err(refused) = bank_site(bank, unit) {
        panic!("refused: {refused:?}\n{unit}");
    }
}

/// The bank unit with `CanAfford`'s body replaced.
fn with_can_afford(body: &str) -> String {
    unit(&[
        &clause("pre", "CanAfford", "Account", body),
        DEBITED,
        NON_NEGATIVE,
    ])
}

/// The bank unit with `CanAfford`'s body and `Debited1` as the postcondition.
fn with_debited1(body: &str) -> String {
    unit(&[
        &clause("pre", "CanAfford", "Account", body),
        &clause(
            "post",
            "Debited1",
            "Account",
            "self.balance = (pre(self.balance) - amount) - 1",
        ),
        NON_NEGATIVE,
    ])
}

fn bank_unit() -> String {
    unit(&[CAN_AFFORD, DEBITED, NON_NEGATIVE])
}

fn without_can_afford() -> String {
    unit(&[DEBITED, NON_NEGATIVE])
}

const DIFFERENCE: &str = "pre(self.balance) - amount";

#[trace("TC-1416", "FR-577-AC-1")]
#[test]
fn the_precondition_discharges_the_postcondition_range() {
    checks(PLAIN, &bank_unit());
    // The difference is typed `Int[0, 100]` by the expected-type rule.
    let compiled = unit_for(bank_unit(), PLAIN.document()).compiled;
    let debited = compiled
        .package
        .checked()
        .state_clause("Debited")
        .expect("Debited is declared");
    // The checked coercion to `Int[0, 100]` is the node that carries the
    // range obligation, over the difference.
    let mut pending = vec![debited.body().root()];
    let mut differences = Vec::new();
    while let Some(node) = pending.pop() {
        if let filament_checked::node::NodeKind::Coerce(operand, _) = node.kind() {
            if matches!(
                node.at(*operand).kind(),
                filament_checked::node::NodeKind::Arithmetic(
                    filament_checked::node::Arithmetic::Subtract,
                    ..
                )
            ) {
                differences.push(node);
            }
        }
        pending.extend(node.children());
    }
    let [difference] = differences[..] else {
        panic!("one difference in Debited");
    };
    assert!(
        matches!(
            difference.value_type(),
            ValueType::Int(domain)
                if domain.lower() == &Integer::from(0_i64)
                    && domain.upper() == &Integer::from(100_i64)
        ),
        "{:?}",
        difference.value_type()
    );
}

#[trace("TC-1416", "FR-577-AC-2")]
#[test]
fn a_precondition_declared_after_the_postcondition_discharges_it_with_the_same_identities() {
    let identities = |unit: String| {
        let mut site = bank_site(PLAIN, &unit)
            .unwrap_or_else(|refused| panic!("refused: {refused:?}\n{unit}"))
            .site;
        site.clauses
            .sort_by(|left, right| left.name.cmp(&right.name));
        let compiled = unit_for(unit, PLAIN.document()).compiled;
        let requirements: BTreeSet<_> = compiled
            .package
            .checker_record()
            .requirements()
            .keys()
            .cloned()
            .collect();
        (site, requirements)
    };
    let first = identities(bank_unit());
    let moved = identities(unit(&[DEBITED, CAN_AFFORD, NON_NEGATIVE]));
    assert_eq!(first.0.clauses.len(), 2);
    assert_eq!(first, moved);
}

#[trace("TC-1416", "FR-121-AC-37")]
#[test]
fn the_refusal_region_spans_exactly_the_bytes_of_the_unproved_node() {
    let unit = without_can_afford();
    let refused = bank_site(PLAIN, &unit).expect_err("refused");
    let CallSiteRefusal::Compile { code, region, .. } = *refused else {
        panic!("expected a Compile refusal");
    };
    assert_eq!(code, fsl_foundation::Code::UndefinedExpression);
    let region = region.expect("an unproved range is located");
    // The region names the unit's own source.
    assert_eq!(region.source().authority(), "agent-ix");
    assert_eq!(region.source().identity(), "clause-run-fixture");
    let start = unit.find(DIFFERENCE).expect("in the unit");
    assert_eq!(
        (region.start() as usize, region.end() as usize),
        (start, start + DIFFERENCE.len())
    );
}

#[trace("TC-1416", "FR-577-AC-3", "FR-577-AC-4")]
#[test]
fn without_the_precondition_the_difference_is_refused_with_operand_and_intervals() {
    let unit = without_can_afford();
    let message = refuses_at(PLAIN, &unit, DIFFERENCE);
    let operand = message.find(DIFFERENCE).expect("names the operand");
    let required = message
        .find("[0, 100]")
        .expect("names the required interval");
    let proved = message
        .find("[-100, 100]")
        .expect("names the proved interval");
    assert!(operand < required && required < proved, "{message}");
}

fn function_site(
    unit: &str,
    name: &str,
) -> Result<CallSite<fsl_replay_spine::spine::call_site::FunctionSite>, Box<CallSiteRefusal>> {
    let fixture = FixtureContext::new();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = DependencyInput::default();
    let clocks = fsl_replay_base::shared_wire::request_clocks::RequestClocks::default();
    let exec = fixture.exec();
    call_site(
        &fsl_cst::ParserContext::new(),
        source(),
        fsl_replay_spine::spine::call_site::CallSiteUnit::new(
            "fixture".to_owned(),
            "function.native",
            unit.as_bytes(),
        ),
        CallSiteInputs {
            packages: &packages,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &QualifiedName::new(vec![identifier(name)]).expect("one segment"),
        &exec,
    )
}

#[trace("TC-1416", "FR-577-AC-5")]
#[test]
fn an_unbounded_operand_is_refused_with_infinite_ends() {
    let unit = format!(
        "{HEADER}function g using v(n: Integer, r: Int[0, 100]): Boolean pure {{ r = n - 1 }}\n"
    );
    let message = refusal(function_site(&unit, "g"));
    assert!(message.contains("n - 1"), "{message}");
    assert!(message.contains("[-inf, +inf]"), "{message}");
}

#[trace("FSpec-FR-149-AC-29")]
#[test]
fn equality_sum_compile_refusal_keeps_its_range_context() {
    let unit = format!(
        "{HEADER}function f using v(a: Int[0, 10], b: Int[0, 10], c: Int[0, 10]): Boolean pure {{ c = a + b }}\n"
    );
    let message = refusal(function_site(&unit, "f"));
    for detail in ["a + b", "[0, 20]", "Int[0, 10]", "peer operand c"] {
        assert!(message.contains(detail), "missing `{detail}` in {message}");
    }
}

#[trace("TC-1416", "FR-577-AC-6")]
#[test]
fn a_strict_precondition_discharges_a_tighter_postcondition() {
    checks(PLAIN, &with_debited1("amount < self.balance"));
}

#[trace("TC-1416", "FR-577-AC-7")]
#[test]
fn a_flipped_precondition_discharges_the_postcondition() {
    checks(PLAIN, &with_can_afford("self.balance >= amount"));
}

#[trace("TC-1416", "FR-577-AC-8")]
#[test]
fn a_negated_precondition_discharges_the_postcondition() {
    checks(PLAIN, &with_can_afford("not (amount > self.balance)"));
}

#[trace("TC-1416", "FR-577-AC-9")]
#[test]
fn the_smaller_bound_of_a_repeated_pair_in_one_clause_is_kept() {
    checks(
        PLAIN,
        &with_debited1("amount <= self.balance and amount < self.balance"),
    );
}

#[trace("TC-1416", "FR-577-AC-10")]
#[test]
fn the_smaller_bound_of_a_repeated_pair_across_clauses_is_kept() {
    let unit = unit(&[
        CAN_AFFORD,
        &clause("pre", "Strict", "Account", "amount < self.balance"),
        &clause(
            "post",
            "Debited1",
            "Account",
            "self.balance = (pre(self.balance) - amount) - 1",
        ),
        NON_NEGATIVE,
    ]);
    checks(PLAIN, &unit);
}

#[trace("TC-1416", "FR-577-AC-9")]
#[test]
fn the_smaller_bound_is_kept_when_the_stricter_comes_first() {
    checks(
        PLAIN,
        &with_debited1("amount < self.balance and amount <= self.balance"),
    );
}

#[trace("TC-1416", "FR-577-AC-10")]
#[test]
fn the_smaller_bound_is_kept_across_clauses_when_the_stricter_clause_comes_first() {
    let unit = unit(&[
        &clause("pre", "Strict", "Account", "amount < self.balance"),
        CAN_AFFORD,
        &clause(
            "post",
            "Debited1",
            "Account",
            "self.balance = (pre(self.balance) - amount) - 1",
        ),
        NON_NEGATIVE,
    ]);
    checks(PLAIN, &unit);
}

#[trace("TC-1416", "FR-577-AC-11")]
#[test]
fn a_join_keeps_the_larger_bound() {
    refuses_at(
        PLAIN,
        &with_debited1("amount < self.balance or amount <= self.balance"),
        "(pre(self.balance) - amount) - 1",
    );
}

#[trace("TC-1416", "FR-577-AC-12")]
#[test]
fn a_bound_on_one_alternative_only_is_dropped_at_a_join() {
    refuses_at(
        PLAIN,
        &with_can_afford("amount <= self.balance or amount <= 5"),
        DIFFERENCE,
    );
}

#[trace("TC-1416", "FR-577-AC-13")]
#[test]
fn a_guard_reading_pre_discharges_inside_the_postcondition() {
    let unit = unit(&[&clause(
        "post",
        "Debited",
        "Account",
        "amount <= pre(self.balance) implies self.balance = pre(self.balance) - amount",
    )]);
    checks(PLAIN, &unit);
}

#[trace("TC-1416", "FR-577-AC-14")]
#[test]
fn a_guard_reading_post_does_not_discharge_a_pre_read() {
    let unit = unit(&[&clause(
        "post",
        "Debited",
        "Account",
        "amount <= self.balance implies self.balance = pre(self.balance) - amount",
    )]);
    refuses_at(PLAIN, &unit, DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-15")]
#[test]
fn a_precondition_of_another_operation_transfers_nothing() {
    let unit = unit(&[
        &clause("pre", "CanAfford", "Account", "amount <= self.balance")
            .replace("::withdraw", "::deposit"),
        DEBITED,
        NON_NEGATIVE,
    ]);
    let bank = Bank {
        deposit: true,
        ..PLAIN
    };
    refuses_at(bank, &unit, DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-16")]
#[test]
fn an_equality_between_two_paths_yields_no_bound() {
    refuses_at(PLAIN, &with_can_afford("amount = self.balance"), DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-17")]
#[test]
fn an_arithmetic_operand_yields_no_bound() {
    refuses_at(
        PLAIN,
        &with_can_afford("amount + 0 <= self.balance"),
        DIFFERENCE,
    );
}

fn with_sum_bound(bound: &str) -> String {
    let can_afford = format!("self.balance + amount <= {bound}");
    unit(&[
        &clause("pre", "CanAfford", "Account", &can_afford),
        &clause(
            "post",
            "Credited",
            "Account",
            "self.balance = pre(self.balance) + amount",
        ),
        NON_NEGATIVE,
    ])
}

#[trace("TC-1416", "FR-577-AC-18")]
#[test]
fn a_transferred_sum_bound_refines_the_same_sum() {
    checks(PLAIN, &with_sum_bound("100"));
}

#[trace("TC-1416", "FR-577-AC-18")]
#[test]
fn a_too_weak_sum_bound_leaves_the_sum_refused() {
    refuses_at(PLAIN, &with_sum_bound("101"), "pre(self.balance) + amount");
}

#[trace("TC-1416", "FR-577-AC-19")]
#[test]
fn bounds_do_not_chain() {
    refuses_at(
        PLAIN,
        &with_can_afford("amount <= self.limit and self.limit <= self.balance"),
        DIFFERENCE,
    );
}

#[trace("TC-1416", "FR-577-AC-20")]
#[test]
fn a_let_that_is_not_an_alias_transfers_nothing() {
    let unit = unit(&[
        &clause(
            "pre",
            "CanAfford",
            "Account",
            "let x = amount + 1 in x <= self.balance",
        ),
        &clause(
            "post",
            "Debited",
            "Account",
            "let x = amount + 1 in self.balance = pre(self.balance) - x",
        ),
        NON_NEGATIVE,
    ]);
    refuses_at(PLAIN, &unit, "pre(self.balance) - x");
}

#[trace("TC-1416", "FR-577-AC-21")]
#[test]
fn a_let_aliasing_a_path_keys_its_facts_on_the_path() {
    checks(
        PLAIN,
        &with_can_afford("let b = self.balance in amount <= b"),
    );
}

#[trace("TC-1416", "FR-577-AC-22")]
#[test]
fn an_unreachable_precondition_transfers_nothing() {
    refuses_at(
        PLAIN,
        &with_can_afford("amount < 0 and amount <= self.balance"),
        DIFFERENCE,
    );
}

#[trace("TC-1416", "FR-577-AC-23")]
#[test]
fn an_empty_intersection_across_preconditions_transfers_nothing() {
    let unit = unit(&[
        &clause(
            "pre",
            "CanAfford",
            "Account",
            "amount <= 3 and amount <= self.balance",
        ),
        &clause("pre", "Big", "Account", "amount >= 5"),
        DEBITED,
        NON_NEGATIVE,
    ]);
    refuses_at(PLAIN, &unit, DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-24")]
#[test]
fn a_precondition_on_a_subtype_context_transfers_nothing() {
    let bank = Bank {
        premium: Premium::Inherits,
        ..PLAIN
    };
    let unit = unit(&[
        &clause("pre", "CanAfford", "Premium", "amount <= self.balance"),
        DEBITED,
        NON_NEGATIVE,
    ]);
    refuses_at(bank, &unit, DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-25")]
#[test]
fn a_postcondition_on_a_subtype_context_receives_nothing() {
    let bank = Bank {
        premium: Premium::Inherits,
        ..PLAIN
    };
    let unit = unit(&[
        CAN_AFFORD,
        &clause(
            "post",
            "Debited",
            "Premium",
            "self.balance = pre(self.balance) - amount",
        ),
        NON_NEGATIVE,
    ]);
    refuses_at(bank, &unit, DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-26")]
#[test]
fn a_redefined_operation_transfers_nothing() {
    let bank = Bank {
        premium: Premium::Redefines,
        ..PLAIN
    };
    refuses_at(bank, &bank_unit(), DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-27")]
#[test]
fn a_redefining_operation_transfers_nothing() {
    let bank = Bank {
        premium: Premium::Redefines,
        ..PLAIN
    };
    let unit = unit(&[
        &clause("pre", "CanAfford", "Premium", "amount <= self.balance"),
        &clause(
            "post",
            "Debited",
            "Premium",
            "self.balance = pre(self.balance) - amount",
        ),
        NON_NEGATIVE,
    ]);
    refuses_at(bank, &unit, DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-28")]
#[test]
fn a_precondition_receives_no_precondition_fact() {
    let unit = unit(&[
        CAN_AFFORD,
        &clause(
            "pre",
            "Fits",
            "Account",
            "self.limit = self.balance - amount",
        ),
        DEBITED,
        NON_NEGATIVE,
    ]);
    refuses_at(PLAIN, &unit, "self.balance - amount");
}

#[trace("TC-1416", "FR-577-AC-29")]
#[test]
fn a_precondition_fact_does_not_discharge_an_invariant_range() {
    let unit = unit(&[
        &clause(
            "pre",
            "CanAfford",
            "Account",
            "amount <= self.balance and self.limit <= self.balance",
        ),
        "invariant Room using v on Bank::Account at current \
            { self.limit = self.balance - self.limit }\n",
    ]);
    refuses_at(PLAIN, &unit, "self.balance - self.limit");
}

#[trace("TC-1416", "FR-577-AC-30")]
#[test]
fn a_kept_requires_clause_transfers_nothing() {
    let bank = Bank {
        requires: true,
        ..PLAIN
    };
    refuses_at(bank, &without_can_afford(), DIFFERENCE);
}

#[trace("TC-1416", "FR-577-AC-31")]
#[test]
fn a_function_body_guard_discharges_its_difference() {
    let unit = format!(
        "{HEADER}function f using v(a: Int[0, 100], b: Int[0, 100], r: Int[0, 100]): Boolean pure \
         {{ a <= b implies r = b - a }}\n"
    );
    if let Err(refused) = function_site(&unit, "f") {
        panic!("refused: {refused:?}");
    }
}

/// A `withdraw` snapshot of the one account `a` holding `balance` and a zero
/// `limit`, at `observation`.
fn bank_snapshot(label: &DocumentRef, observation: &str, balance: i64) -> Vec<u8> {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": document_identity_json(label),
        "observation": observation,
        "model": {"identity": BANK},
        "populations": [{
            "population": id("accounts"),
            "complete": true,
            "objects": [{
                "key": "a",
                "type": id("Account"),
                "fields": {
                    "balance": {"integer": balance.to_string()},
                    "limit": {"integer": "0"},
                },
            }],
        }],
    })
    .to_string()
    .into_bytes()
}

/// A `withdraw` invocation of `amount = 5` on `balance = 3`, whose post
/// snapshot holds `balance = 0`: the documents a clause replay reads, and the
/// same documents split into the snapshot and invocation provisions.
fn bank_invocation() -> (
    state_clause_replay::Documents,
    fsl_semantics::model::observation::DocumentProvision,
    fsl_semantics::model::observation::DocumentProvision,
    DocumentRef,
) {
    let (pre, pre_bytes) =
        document_ref_and_bytes("bank-pre", |label| bank_snapshot(label, "pre", 3));
    let (post, post_bytes) =
        document_ref_and_bytes("bank-post", |label| bank_snapshot(label, "post", 0));
    let (invocation, invocation_bytes) = document_ref_and_bytes("bank-invocation", |label| {
        json!({
            "format": "filament.state.invocation/v1",
            "identity": document_identity_json(label),
            "model": {"identity": BANK},
            "context": id("Account"),
            "operation": "withdraw",
            "self": {"population": id("accounts"), "key": "a"},
            "pre": {"identity": document_identity_json(&pre)},
            "post": {"identity": document_identity_json(&post)},
            "parameters": {"amount": {"integer": "5"}},
            "result": serde_json::Value::Null,
            "created": [],
            "deleted": [],
        })
        .to_string()
        .into_bytes()
    });
    let snapshots = BTreeMap::from([
        (pre.clone(), pre_bytes.clone()),
        (post.clone(), post_bytes.clone()),
    ]);
    let invocations = BTreeMap::from([(invocation.clone(), invocation_bytes.clone())]);
    let documents = state_clause_replay::Documents {
        observation: ClauseSelectionInput::Invocation {
            invocation: invocation.clone(),
        },
        read: vec![invocation.clone(), pre.clone(), post.clone()],
        bytes: vec![
            (invocation.clone(), invocation_bytes),
            (pre, pre_bytes),
            (post, post_bytes),
        ],
    };
    (documents, snapshots, invocations, invocation)
}

#[trace("TC-1416", "FR-577-AC-32")]
#[test]
fn a_replay_outside_the_precondition_refuses_integer_out_of_domain_and_is_inconclusive() {
    // The evaluation refuses `IntegerOutOfDomain` at the difference.
    let unit_text = bank_unit();
    let (_, snapshots, invocations, invocation) = bank_invocation();
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [PLAIN.document().as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let mut request = config_version_request_for(
        unit_text.clone(),
        packages,
        "bank.native",
        ClauseRunSelection::Clause(config_version_invocation_selection("Debited", invocation)),
    );
    request.snapshots.extend(snapshots);
    request.invocations.extend(invocations);
    let report = run_clause(request).expect("the run reports");
    let ClauseDisposition::Evaluate(CallOutcome::Refused(CallRefusal::Record {
        code, locus, ..
    })) = &report.disposition
    else {
        panic!(
            "expected a refused evaluation, got {:?}",
            report.disposition
        );
    };
    assert_eq!(code.code(), "integer_out_of_domain");
    let locus = locus.as_ref().expect("the refusal is located");
    let start = unit_text.find(DIFFERENCE).expect("in the unit");
    assert_eq!(
        (locus.span.start.byte, locus.span.end.byte),
        (start, start + DIFFERENCE.len())
    );

    // The replay settles that refusal inconclusive, not a reproduced violation.
    let unit = unit_for(unit_text, PLAIN.document());
    let (documents, ..) = bank_invocation();
    let result = state_clause_replay::replay(state_clause_replay::case(unit, "Debited", documents))
        .expect("the replay settles");
    let arm = state_clause_replay::witness_arm(&result);
    assert_eq!(
        arm.settlement(),
        fsl_replay_base::result::WitnessSettlement::Inconclusive
    );
    assert_eq!(
        arm.category(),
        filament_semantic_value::catalog::Category::Refusal
    );
    assert!(
        matches!(
            arm.disagreement(),
            Some(fsl_replay_base::result::DisagreementCause::NoValue { .. })
        ),
        "{:?}",
        arm.disagreement()
    );
    assert_eq!(arm.value(), None);
}

/// The bank unit with the protocol `P`, whose one attempt of `withdraw` lists
/// `contracts [Debited]` only.
fn bank_protocol_unit() -> String {
    let unit = unit(&[CAN_AFFORD, DEBITED, NON_NEGATIVE]);
    let unit = unit.replacen(
        "profile v = ",
        "profile pp = \"filament.protocol.finite-global/v1\";\nprofile v = ",
        1,
    );
    format!(
        "{unit}protocol P using pp over (k: Bank::Account) on origin {{\n\
         role w on Bank::Account;\n\
         run sequence Main {{ attempt X by w on Bank::Account::withdraw \
         contracts [Debited] as (x: Boolean) {{ true }}; }}\n\
         finish Done as (d: Boolean) {{ d }};\n\
         }}\n"
    )
}

/// The canonical spelling of the argument `amount = 5`.
const FIVE: &str = r#"{"type":"integer","value":"5"}"#;

#[trace("TC-1416", "FR-577-AC-33")]
#[test]
fn an_attempt_outside_the_precondition_records_one_finding_per_candidate_post_state() {
    use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelFinding, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    };
    use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc};
    use fsl_eval::simulation::TransitionSystem;

    let compiled = unit_for(bank_protocol_unit(), PLAIN.document()).compiled;
    let package = compiled.package;
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [PLAIN.document().as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let accounts = filament_checked::key::DeclarationKey {
        package: BANK.to_owned(),
        node: id("accounts"),
    };
    let bytes = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "start"},
        "observation": "current",
        "model": {"identity": BANK},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{
            "population": id("accounts"),
            "complete": true,
            "objects": [{
                "key": "a",
                "type": id("Account"),
                "fields": {"balance": {"integer": "3"}, "limit": {"integer": "0"}},
            }],
        }],
    })
    .to_string()
    .into_bytes();
    let snapshots = BTreeMap::from([(
        fsl_semantics::model::observation::document_reference(&bytes).expect("names itself"),
        bytes,
    )]);
    let simulation = ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![DocumentRef {
            authority: "test".to_owned(),
            identity: "start".to_owned(),
        }],
        universes: vec![PopulationUniverse {
            population: accounts.clone(),
            keys: vec!["a".to_owned()],
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: fsl_package_base::EmitLimits::fixture(),
        },
    };
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: simulation.clone(),
            proof_bounds: Vec::new(),
        },
        protocol: "P".to_owned(),
        over: ModelInstance {
            population: accounts,
            key: "a".to_owned(),
        },
        roles: vec![RoleBinding {
            role: "w".to_owned(),
            model: BANK.to_owned(),
        }],
        capacities: Vec::new(),
        memory: package
            .checked()
            .protocol("P")
            .map(|checked| ResolvedMemory::resolve(checked, &[]).expect("no selection resolves"))
            .unwrap_or_default(),
    };
    let fixture = FixtureContext::new();
    let mut ctx = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits {
            pending_bytes: 64 * 1024 * 1024,
            builder_bytes: 64 * 1024 * 1024,
        },
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    let model = ModelSystem::new(simulation, &mut ctx).expect("the subject admits");
    let system = ProtocolSystem::new(model, &subject, Sc, &mut ctx)
        .expect("the protocol system builds");
    let expanded = system
        .successors(
            &system.try_initial(&mut ctx).expect("initial states settle")[0],
            &mut ctx,
        )
        .expect("the state expands");
    // The argument vector `amount = 5`: the postcondition is refused at every
    // candidate post-state, and the application gives no successor.
    let undetermined: Vec<_> = expanded
        .findings
        .iter()
        .filter_map(|finding| match finding {
            ModelFinding::ContractUndetermined {
                transition,
                candidate,
                clause,
                ..
            } if clause == "Debited" && transition.arguments() == [FIVE] => {
                Some((transition.clone(), candidate.clone()))
            }
            _ => None,
        })
        .collect();
    assert_eq!(undetermined.len(), 101, "{:?}", expanded.findings.first());
    let mut candidates: Vec<_> = undetermined
        .iter()
        .map(|(_, candidate)| candidate.clone())
        .collect();
    candidates.sort();
    candidates.dedup();
    assert_eq!(candidates.len(), 101);
    assert!(expanded.successors.iter().all(|(transition, _)| {
        transition
            .application()
            .is_some_and(|application| application.arguments() != [FIVE])
    }));
}

#[trace("TC-1416")]
#[test]
fn parameter_facts_follow_the_result_slot_of_a_postcondition() {
    let bank = Bank {
        result: true,
        ..PLAIN
    };
    let unit = unit(&[
        CAN_AFFORD,
        &clause(
            "post",
            "Debited",
            "Account",
            "result implies self.balance = pre(self.balance) - amount",
        ),
        NON_NEGATIVE,
    ]);
    checks(bank, &unit);
    // Without the precondition the same postcondition is refused.
    let unit = self::unit(&[
        &clause(
            "post",
            "Debited",
            "Account",
            "result implies self.balance = pre(self.balance) - amount",
        ),
        NON_NEGATIVE,
    ]);
    refuses_at(bank, &unit, DIFFERENCE);
}

fn guarded_function(guard: &str, value: &str) -> String {
    format!(
        "{HEADER}function f using v(a: Int[0, 100], b: Int[0, 100], r: Int[0, 100]): Boolean pure \
         {{ {guard} implies r = {value} }}\n"
    )
}

#[trace("TC-1416")]
#[test]
fn a_bound_refines_neither_a_sum_nor_a_difference_written_backwards() {
    for (guard, value) in [
        ("a <= b", "a + b"),
        ("a <= b", "b + a"),
        ("b <= a", "-b + a"),
    ] {
        let unit = guarded_function(guard, value);
        let message = refusal(function_site(&unit, "f"));
        assert!(
            message.contains(value),
            "{guard} implies r = {value}: {message}"
        );
    }
}

/// FR-577 "Node limit order": the `s3.nodes` limit is one running count and
/// the `pre` clauses are charged before the `post` clauses, so `Big`, declared
/// after `Credit`, is charged first; its nodes alone pass the limit, so the
/// refusal is inside `Big` at count 161 and `Credit` is never charged.
#[trace("TC-1416", "FR-577-AC-36")]
#[test]
fn the_node_limit_stops_at_a_later_declared_precondition_before_any_postcondition() {
    let credit = "post Credit using v on Bank::Account::deposit \
                  { self.balance = pre(self.balance) - amount }\n";
    let big = clause(
        "pre",
        "Big",
        "Account",
        &(0..200)
            .map(|bound| format!("amount <= {}", 100 + bound))
            .collect::<Vec<_>>()
            .join(" and "),
    );
    let text = unit(&[credit, &big]);
    let mut limits = SpineLimits::default();
    limits.checking = limits.checking.with_nodes(160);
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input(
        [Bank {
            deposit: true,
            ..PLAIN
        }
        .document()
        .as_slice()],
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let failure = compose(
        source(),
        "bank.native",
        text.as_bytes(),
        &packages,
        &DependencyInput::default(),
        limits,
    )
    .expect_err("the unit is refused");
    let refused = match failure {
        ComposeFailure::Compile(refusal) => refusal,
        ComposeFailure::Stopped(stop) => std::panic::panic_any(stop),
        other => panic!("expected a compile refusal: {other:?}"),
    };
    let fsl_replay_spine::spine::CompileRefusal::Limit(limit) = &*refused else {
        panic!("expected the stage limit, got {refused:?}");
    };
    assert!(format!("{limit:?}").contains("S3Nodes"), "{limit:?}");
    let Some(fsl_foundation::diagnostic::Locus::Region(region)) = limit.locus() else {
        panic!("the limit is located: {refused:?}");
    };
    assert!(
        format!("{limit:?}").contains("configured_bound: 160, actual: 161"),
        "{limit:?}"
    );
    // The refusal is inside `Big`, which follows `Credit` in the unit.
    let big_start = text.find("pre Big").unwrap();
    assert!((region.start() as usize) >= big_start, "{refused:?}");
    assert!(
        (region.end() as usize) <= big_start + big.len(),
        "{refused:?}"
    );
}
