// SPDX-License-Identifier: AGPL-3.0-or-later
//! A driver outside the crate builds typed outcomes through `fsl_replay`'s root.

use filament_semantic_value::catalog::Category;
use fsl_foundation::BackendId;
use fsl_replay::{
    read_plugin_basis, ItemLabel, Operation, OutcomeDocument, OutcomeItem, OutcomeStage,
    RequestIndex, TerminalRecord,
};
use ix_trace_rs::trace;

fn typed_projection(document: &OutcomeDocument) -> serde_json::Value {
    serde_json::json!({
        "operation": document.operation(),
        "category": document.category().as_str(),
        "last_stage": document.last_stage(),
        "items": document.items(),
        "diagnostics": document.diagnostics(),
        "result": document.result_data(),
    })
}

/// FR-286-AC-3: a typed `prove` document built through the facade carries its
/// items in request order.
#[trace("TC-770", "FR-286-AC-3", "FR-270-AC-5")]
#[test]
fn a_driver_builds_a_prove_document_through_the_facade() {
    let backend = BackendId::new("outcome-backend");
    let mut proved = TerminalRecord::proved(RequestIndex::new(0), backend.clone(), 2);
    let mut failed = TerminalRecord::failed(RequestIndex::new(1), backend);
    let items = vec![
        OutcomeItem::from_terminal(&mut proved),
        OutcomeItem::from_terminal(&mut failed),
    ];
    let document = OutcomeDocument::settled(Operation::Prove, Some(OutcomeStage::S8), items);
    let written = typed_projection(&document);
    assert_eq!(written["operation"], "prove");
    assert_eq!(written["last_stage"], "S8");
    assert_eq!(written["category"], "internal-failure");
    assert_eq!(written["items"][0]["result"], "proved");
    assert_eq!(written["items"][0]["certification"], "certified");
    assert_eq!(
        written["items"][0]["basis"],
        serde_json::json!({"type": "bounded-proof", "checks": 2})
    );
    assert_eq!(written["items"][1]["result"], "failed");
    assert_eq!(document.category(), Category::InternalFailure);
    assert_eq!(document.items()[1].category(), Category::InternalFailure);
    assert_ne!(ItemLabel::Proved, ItemLabel::Failed);
}

/// TC-774 partial: the typed plugin record keeps its trusted label.
/// The separate FR-298 rendering clauses are owned by fsl-inspect.
#[trace("TC-774", "FR-290-AC-4")]
#[test]
fn plugin_proof_keeps_the_trusted_certification() {
    let backend = BackendId::new("acme-prover");
    let basis = read_plugin_basis(&serde_json::json!({"type": "exhaustive"}))
        .expect("plugin basis decoding completes")
        .expect("exhaustive is an admitted plugin basis");
    let mut record = TerminalRecord::from_plugin_proof(RequestIndex::new(0), backend, basis)
        .expect("plugin proof settles as trusted");
    let document = OutcomeDocument::settled(
        Operation::Prove,
        Some(OutcomeStage::S8),
        vec![OutcomeItem::from_terminal(&mut record)],
    );
    let written = typed_projection(&document);

    assert_eq!(written["items"][0]["result"], "proved");
    assert_eq!(written["items"][0]["certification"], "trusted");
}

#[trace("TC-3300", "FR-286-AC-42")]
#[test]
fn strict_package_read_stop_uses_the_closed_common_record_schema() {
    use serde_json::{json, Value};

    let schema: Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1)
        .expect("published outcome schema JSON");
    let validator = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("published outcome schema compiles");

    let wire = json!({
        "format": "filament-outcome/1", "operation": "export",
        "last_stage": null, "category": "incomplete", "items": [],
        "diagnostics": [{
            "cause": "storage-limit", "code": "stage_limit_exceeded",
            "details": {"stop": {
                "cause": "storage-limit", "setting": "i2.read_storage_bytes",
                "bound": "31", "needed": {"kind": "exact", "amount": "32", "unit": "bytes"},
                "location": "/semantic_graph/nodes/0", "call_stack": null, "position": null
            }},
            "locus": null, "message": "strict package read storage exhausted"
        }],
        "artifacts": [], "result": null
    });
    assert!(validator.is_valid(&wire), "{wire}");
    let mut lower_bound = wire.clone();
    lower_bound["diagnostics"][0]["details"]["stop"]["needed"]["kind"] = json!("at-least");
    assert!(validator.is_valid(&lower_bound));
    let mut unrepresentable = wire.clone();
    unrepresentable["diagnostics"][0]["details"]["stop"]["needed"] =
        json!({"kind": "unrepresentable", "amount": null, "unit": "bytes"});
    assert!(validator.is_valid(&unrepresentable));

    for (pointer, value) in [
        ("/diagnostics/0/details/bound", json!("31")),
        ("/diagnostics/0/details/stop/foreign", json!(true)),
        ("/diagnostics/0/details/stop/needed/amount", Value::Null),
        ("/diagnostics/0/details/stop/needed/unit", json!("work")),
        (
            "/diagnostics/0/details/stop/location",
            json!("invalid-pointer"),
        ),
    ] {
        let mut malformed = wire.clone();
        let (parent, member) = pointer.rsplit_once('/').expect("member pointer");
        malformed
            .pointer_mut(parent)
            .expect("parent exists")
            .as_object_mut()
            .expect("parent is an object")
            .insert(member.to_owned(), value);
        assert!(!validator.is_valid(&malformed), "{pointer}: {malformed}");
    }
}

// ---- QSL-2063: determinism of the outcome document and order-free folds -----

/// QSL-2063. A call request is a function with no parameters whose body folds a
/// collection literal; the literal's element order is the presentation order.
///
/// The 256 generated call requests cover completed outcomes (sum, count, exists, forall, and
/// `fold` with a catalog step) and two kinds of refusal at check (an unproved `sum` range,
/// FR-680-AC-6; a non-catalog fold step over a Set or Bag, FR-701-AC-2). The first generated
/// request also selects a real clause-run violation fixture using generated data, so P1 covers a
/// refuted claim and its witness. `min` and `max` do not exist in the language, and `reduce` is
/// refused over a collection of unproved size (`undefined_expression`/`unproved-range`), so no
/// literal of this generator reaches it.
mod determinism {

    use filament_exact::Cancel;
    use fsl_bench::prop;
    use fsl_foundation::SourceIdentity;
    use fsl_replay::spine::{
        self, Call, CallOutcome, CallValue, DependencyInput, ProgramBatchItemResult,
        ProgramBatchSelection, ProgramCompilationRequest, SpineLimits,
    };
    use fsl_replay::OutcomeDocument;
    use fsl_replay_base::limits::default_value_limits;
    use ix_trace_rs::trace;
    use proptest::prelude::*;

    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Kind {
        Sequence,
        Set,
        Bag,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Fold {
        /// `sum<Int[0, 100]>(x in C: x)`.
        Sum,
        /// `sum<Int[0, 5]>`: the range is not proved, so the checker refuses.
        SumNarrow,
        /// `fold<I>(acc, x in C: acc + x, identity: 0)`, a catalog step.
        Add,
        /// `fold<I>(acc, x in C: x * acc, identity: 1)`, a catalog step.
        Mul,
        /// `fold<I>(acc, x in C: acc - x, identity: 0)`: not a catalog step, so a Set or Bag
        /// source is refused (FR-701-AC-2) and a Sequence source completes.
        Subtract,
        /// `fold<I>(acc, x in C: acc * 10 + x, identity: 0)`: reads the order of its source,
        /// so only a Sequence admits it. Never drawn by `requests`.
        Digits,
        /// `count<Int[0, 4]>(x in C: x < k)`.
        Count(u8),
        Exists(u8),
        Forall(u8),
    }

    #[derive(Clone, Debug)]
    pub struct Request {
        pub kind: Kind,
        pub fold: Fold,
        pub elements: Vec<u8>,
        pub permuted: Vec<u8>,
    }

    fn literal(kind: Kind, elements: &[u8]) -> String {
        let name = match kind {
            Kind::Sequence => "sequence",
            Kind::Set => "set",
            Kind::Bag => "bag",
        };
        let list: Vec<String> = elements.iter().map(u8::to_string).collect();
        format!("{name}[{}]", list.join(", "))
    }

    pub fn source(kind: Kind, fold: Fold, elements: &[u8]) -> String {
        let c = literal(kind, elements);
        let collection = match kind {
            Kind::Sequence => "Sequence",
            Kind::Set => "Set",
            Kind::Bag => "Bag",
        };
        let element = "Int[0, 9]";
        let bind = |body: &str| format!("let s: {collection}<{element}>[0, 4] = ({c}) in ({body})");
        let (result, body) = match fold {
            Fold::Sum => ("Total", bind("sum<Total>(x in s: x)")),
            Fold::SumNarrow => ("Narrow", bind("sum<Narrow>(x in s: x)")),
            Fold::Count(k) => ("Small", bind(&format!("count<Small>(x in s: x < {k})"))),
            Fold::Exists(k) => ("Boolean", bind(&format!("exists(x in s: x = {k})"))),
            Fold::Forall(k) => ("Boolean", bind(&format!("forall(x in s: x < {k})"))),
            Fold::Add => (
                "I",
                bind("fold<I>(acc, x in s: acc + convert<I>(x), identity: 0)"),
            ),
            Fold::Mul => (
                "I",
                bind("fold<I>(acc, x in s: convert<I>(x) * acc, identity: 1)"),
            ),
            Fold::Subtract => (
                "I",
                bind("fold<I>(acc, x in s: acc - convert<I>(x), identity: 0)"),
            ),
            Fold::Digits => (
                "I",
                bind("fold<I>(acc, x in s: acc * 10 + convert<I>(x), identity: 0)"),
            ),
        };
        format!(
            "{HEADER}type Total = Int[0, 100];\ntype Small = Int[0, 4];\ntype Narrow = Int[0, 5];\ntype I = Integer;\nfunction f using v(): {result} pure {{ {body} }}\n"
        )
    }

    /// A typed projection of running `f` in `text`.
    pub fn document(text: &str) -> serde_json::Value {
        let call = Call::new(
            "f".to_owned(),
            Vec::new(),
            default_value_limits(),
            Default::default(),
        );
        let mut result = spine::run(fsl_replay::RunRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("agent-ix", "test:determinism"),
                package_name: "fixture".to_owned(),
                path: "program.native",
                bytes: text.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &Default::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome);
        let document = OutcomeDocument::from_run(&mut result, None)
            .expect("non-semantic run outcome produces an outcome");
        super::typed_projection(&document)
    }

    /// Compile one generated program once, then run each listed function call
    /// independently through the same checked package.
    fn batch_documents(source: &str, functions: &[&str]) -> Vec<serde_json::Value> {
        let compilation = ProgramCompilationRequest {
            source: SourceIdentity::new("agent-ix", "test:determinism-batch"),
            path: "program.native".to_owned(),
            value_limits: default_value_limits(),
            bytes: source.as_bytes().to_vec(),
            package_name: "fixture".to_owned(),
            packages: fsl_model_intake::package_input(
                std::iter::empty(),
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("value-only functions need no model packages"),
            dependencies: DependencyInput::default(),
            limits: SpineLimits::default(),
            clocks: Default::default(),
        };
        let selections = functions
            .iter()
            .map(|function| ProgramBatchSelection::Call {
                call: Box::new(Call::new(
                    (*function).to_owned(),
                    Vec::new(),
                    default_value_limits(),
                    Default::default(),
                )),
                include_requirements: false,
            })
            .collect();
        let batch = spine::run_program_batch_with_cancel(compilation, selections, &Cancel::new())
            .expect("all functions share the same checked program");
        batch
            .items
            .into_iter()
            .map(|item| match item {
                ProgramBatchItemResult::Call(Ok(mut call)) => {
                    let document = OutcomeDocument::from_call(&mut call.outcome.outcome, None)
                        .expect("non-semantic call outcome produces an outcome");
                    super::typed_projection(&document)
                }
                ProgramBatchItemResult::Call(Err(refusal)) => {
                    panic!("unexpected generated call refusal: {refusal:?}")
                }
                _ => panic!("the batch item is a call"),
            })
            .collect()
    }

    fn paired_source(first: &str, second: &str) -> String {
        let function_start = first
            .find("function f")
            .expect("the first source has function f");
        let second_function_start = second
            .find("function f")
            .expect("the second source has function f");
        let second_function =
            second[second_function_start..].replacen("function f", "function g", 1);
        format!(
            "{}{}\n{}",
            &first[..function_start],
            &first[function_start..],
            second_function
        )
    }

    fn paired_documents(
        kind: Kind,
        fold: Fold,
        elements: &[u8],
        permuted: &[u8],
    ) -> (serde_json::Value, serde_json::Value) {
        let first = source(kind, fold, elements);
        let second = source(kind, fold, permuted);
        let combined = paired_source(&first, &second);
        let mut documents = batch_documents(&combined, &["f", "g"]).into_iter();
        (
            documents.next().expect("first batch result"),
            documents.next().expect("second batch result"),
        )
    }

    fn run_value(text: &str) -> Option<CallValue> {
        let call = Call::new(
            "f".to_owned(),
            Vec::new(),
            default_value_limits(),
            Default::default(),
        );
        match spine::run(fsl_replay::RunRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("agent-ix", "test:determinism"),
                package_name: "fixture".to_owned(),
                path: "program.native",
                bytes: text.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &Default::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
        {
            Ok(CallOutcome::Completed(value)) => Some(value),
            _ => None,
        }
    }

    pub fn requests(kinds: Vec<Kind>) -> BoxedStrategy<Request> {
        (
            proptest::sample::select(kinds),
            prop_oneof![
                3 => Just(Fold::Sum),
                1 => Just(Fold::SumNarrow),
                1 => Just(Fold::Add),
                1 => Just(Fold::Mul),
                1 => Just(Fold::Subtract),
                2 => (0u8..=10).prop_map(Fold::Count),
                2 => (0u8..=9).prop_map(Fold::Exists),
                2 => (0u8..=10).prop_map(Fold::Forall),
            ],
            proptest::collection::btree_set(0u8..=9, 1..=4),
            proptest::collection::vec(0u8..=9, 1..=4),
        )
            .prop_flat_map(|(kind, fold, set, bag)| {
                // A set has distinct elements; a bag and a sequence may repeat.
                let elements: Vec<u8> = if kind == Kind::Set {
                    set.into_iter().collect()
                } else {
                    bag
                };
                let shuffled = Just(elements.clone()).prop_shuffle();
                (Just((kind, fold, elements)), shuffled)
            })
            .prop_map(|((kind, fold, elements), permuted)| Request {
                kind,
                fold,
                elements,
                permuted,
            })
            .boxed()
    }

    /// Whether the checker admits `fold` over a `kind` literal: an unproved `sum` range is
    /// refused (FR-680-AC-6), and so is a non-catalog step over a Set or Bag (FR-701-AC-2).
    fn admitted(kind: Kind, fold: Fold) -> bool {
        match fold {
            Fold::SumNarrow => false,
            Fold::Subtract | Fold::Digits => kind == Kind::Sequence,
            _ => true,
        }
    }

    /// Provenance: QSL-2063 P1. The 256 generated cases cover repeated typed call outcomes and
    /// include a real clause-run violation with its refuted-claim witness.
    #[trace("TC-468", "FR-109-AC-1")]
    #[test]
    fn same_request_twice_gives_identical_typed_outcomes() {
        let counts = std::cell::Cell::new((0u32, 0u32));
        let violation_checked = std::cell::Cell::new(false);
        prop::run(
            "same_request_twice_gives_identical_typed_outcomes",
            prop::config(256),
            &requests(vec![Kind::Sequence, Kind::Set, Kind::Bag]),
            |request| {
                let text = source(request.kind, request.fold, &request.elements);
                let expected = admitted(request.kind, request.fold);
                let (first, second) = if expected {
                    let mut documents = batch_documents(&text, &["f", "f"]).into_iter();
                    (
                        documents.next().expect("first batch result"),
                        documents.next().expect("second batch result"),
                    )
                } else {
                    (document(&text), document(&text))
                };
                prop_assert_eq!(&first, &second, "{}", text);
                if !violation_checked.replace(true) {
                    let child_version =
                        i64::from(request.elements.iter().copied().map(u32::from).sum::<u32>() % 2);
                    let first = super::typed_projection(
                        &super::super::clause_evaluation_facade::parent_order_violation_document(
                            child_version,
                        ),
                    );
                    let second = super::typed_projection(
                        &super::super::clause_evaluation_facade::parent_order_violation_document(
                            child_version,
                        ),
                    );
                    prop_assert_eq!(&first, &second, "child version {}", child_version);
                    prop_assert_eq!(&first["category"], "violation");
                    prop_assert_eq!(&first["items"][0]["result"], "refuted");
                    prop_assert!(
                        !first["items"][0]["witness"].is_null(),
                        "the violation document carries its counterexample witness"
                    );
                }
                let success = first["category"] == "success";
                prop_assert_eq!(success, expected, "{}", text);
                let (c, r) = counts.get();
                counts.set(if expected { (c + 1, r) } else { (c, r + 1) });
                Ok(())
            },
        )
        .unwrap();
        let (completed, refused) = counts.get();
        eprintln!("determinism: {completed} completed requests, {refused} refused requests");
        assert!(completed > 0 && refused > 0);
    }

    /// Provenance: QSL-2063. Every fold form the generator draws completes over a Sequence,
    /// so the order properties are not vacuous: a form that was always refused would pass them.
    #[test]
    fn every_generated_fold_form_completes_over_a_sequence() {
        for fold in [
            Fold::Sum,
            Fold::Count(3),
            Fold::Exists(2),
            Fold::Forall(9),
            Fold::Add,
            Fold::Mul,
            Fold::Subtract,
            Fold::Digits,
        ] {
            let text = source(Kind::Sequence, fold, &[1, 2, 3]);
            assert!(
                run_value(&text).is_some(),
                "{fold:?} did not complete:\n{text}\n{}",
                document(&text)
            );
        }
    }

    /// Provenance: QSL-2063 negative. A request refused at check gives the same refusal
    /// document twice, and the document is a refusal.
    #[test]
    fn a_refused_request_gives_the_same_refusal_document_twice() {
        let text = source(Kind::Bag, Fold::SumNarrow, &[3, 4, 5]);
        let (first, second) = (document(&text), document(&text));
        assert_eq!(first, second);
        assert_ne!(first["category"], "success", "{first}");
    }

    /// Provenance: QSL-2063 P2. Permuting the elements of a Set or Bag literal leaves the
    /// outcome document unchanged, for `sum`, `count`, `exists`, `forall` and the catalog `fold`
    /// steps. The language has no `min` or `max`, so neither is drawn.
    #[test]
    fn set_and_bag_folds_ignore_presentation_order() {
        prop::run(
            "set_and_bag_folds_ignore_presentation_order",
            prop::config(256),
            &requests(vec![Kind::Set, Kind::Bag]),
            |request| {
                let (a, b) = if admitted(request.kind, request.fold) {
                    paired_documents(
                        request.kind,
                        request.fold,
                        &request.elements,
                        &request.permuted,
                    )
                } else {
                    let first = source(request.kind, request.fold, &request.elements);
                    let second = source(request.kind, request.fold, &request.permuted);
                    (document(&first), document(&second))
                };
                prop_assert_eq!(a, b, "{:?} {:?}", request.kind, request.fold);
                Ok(())
            },
        )
        .unwrap();
    }

    // P3 (ticket: "Sequence order matters only where defined") is covered in part. The ticket
    // asks for the list of order-sensitive operations to come from the checker's own table, so
    // that a new positional operation fails the test. No such table exists: the checker marks no
    // operation positional (`ExprNode` in `fsl-forms/src/syntax.rs` is a closed enum with
    // `Index`, `DropFirst`, `Flatten`, `Accumulate` and others, and `fsl-semantics` classifies
    // only collection kinds as ordered, through `is_ordered`). A list written into this test
    // would be a literal asserted against itself, so none is. What the tests below hold:
    //
    // - permuting a Sequence leaves `sum`, `count`, `exists`, `forall` and the catalog and
    //   subtraction folds unchanged (`sequence_order_changes_only_order_sensitive_results`);
    // - an order-reading fold over a Sequence does change with the order
    //   (`a_sequence_read_in_order_is_observable`), so the permutation is a real one;
    // - the one positional read the checker types today, `xs[i]`, is refused for want of a
    //   presence proof (`an_index_with_no_presence_fact_is_refused`).

    /// Provenance: QSL-2063 P3. A Sequence permutation changes `sum`, `count`, `exists`,
    /// `forall` and the order-free folds not at all.
    #[test]
    fn sequence_order_changes_only_order_sensitive_results() {
        prop::run(
            "sequence_order_changes_only_order_sensitive_results",
            prop::config(256),
            &requests(vec![Kind::Sequence]),
            |request| {
                let (a, b) = if admitted(Kind::Sequence, request.fold) {
                    paired_documents(
                        Kind::Sequence,
                        request.fold,
                        &request.elements,
                        &request.permuted,
                    )
                } else {
                    let first = source(Kind::Sequence, request.fold, &request.elements);
                    let second = source(Kind::Sequence, request.fold, &request.permuted);
                    (document(&first), document(&second))
                };
                prop_assert_eq!(a, b, "{:?}", request.fold);
                Ok(())
            },
        )
        .unwrap();
    }

    /// Provenance: QSL-2063 P3. A fold whose step reads the order of a Sequence
    /// (`acc * 10 + x`) gives a different result for a different order: the two presentations
    /// differ in their outcome documents exactly when they differ as sequences.
    #[test]
    fn a_sequence_read_in_order_is_observable() {
        prop::run(
            "a_sequence_read_in_order_is_observable",
            prop::config(256),
            &requests(vec![Kind::Sequence]),
            |request| {
                let (a, b) = paired_documents(
                    Kind::Sequence,
                    Fold::Digits,
                    &request.elements,
                    &request.permuted,
                );
                prop_assert_eq!(
                    a == b,
                    request.elements == request.permuted,
                    "{:?}",
                    request.elements
                );
                Ok(())
            },
        )
        .unwrap();
    }

    /// Provenance: QSL-2063, FR-680-AC-1. This is not an order property. An indexed read `s[i]`
    /// of a Sequence with no presence fact is refused `undefined_expression`/`unproved-presence`
    /// whatever the element order and whatever `i` is (`size<T>` is missing, QSL-1966), so a
    /// Sequence literal cannot yet be read by position at all.
    #[test]
    fn an_index_with_no_presence_fact_is_refused() {
        prop::run(
            "an_index_with_no_presence_fact_is_refused",
            prop::config(256),
            &(requests(vec![Kind::Sequence]), 0usize..4),
            |(request, at)| {
                let at = at % request.elements.len();
                for elements in [&request.elements, &request.permuted] {
                    let text = format!(
                        "{HEADER}function f using v(): Int[0, 9] pure {{ let s: Sequence<Int[0, 9]>[0, 4] = ({}) in (s[{at}]) }}\n",
                        literal(Kind::Sequence, elements)
                    );
                    let written = document(&text);
                    prop_assert_eq!(
                        &written["diagnostics"][0]["cause"],
                        "unproved-presence",
                        "{}",
                        text
                    );
                }
                Ok(())
            },
        )
        .unwrap();
    }

    /// Provenance: QSL-2063 negative. The property of P2 (reversing the presentation leaves the
    /// outcome document unchanged) fails for an evaluator that reads presentation order, and
    /// shrinks to the two elements that make the difference. The order-reading evaluator is the
    /// digit fold over a Sequence, run through the real spine.
    #[test]
    fn order_dependence_is_caught() {
        let mut config = prop::config(256);
        config.failure_persistence = None;
        let outcome = prop::run(
            "order_dependence_is_caught",
            config,
            &proptest::collection::vec(0u8..=9, 1..=4),
            |elements| {
                let reversed: Vec<u8> = elements.iter().rev().copied().collect();
                let (a, b) = (
                    source(Kind::Sequence, Fold::Digits, &elements),
                    source(Kind::Sequence, Fold::Digits, &reversed),
                );
                prop_assert_eq!(document(&a), document(&b));
                Ok(())
            },
        );
        match outcome {
            Err(proptest::test_runner::TestError::Fail(_, minimal)) => {
                assert_eq!(minimal.len(), 2, "did not shrink: {minimal:?}");
            }
            other => panic!("order dependence went unnoticed: {other:?}"),
        }
    }
}
