// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pins of the whole checking pass: how many charges it makes, the smallest
//! work budget that admits a unit, and the ordered refusals of units with
//! defects in different stages under each of the three public refusal
//! policies.

use super::*;

use filament_exact::Cancel;

/// The unit `text`, assembled over the concrete and abstract models.
fn assembled(text: &str) -> PackageDeclarations {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        build_unit(&parsed).expect("S2 builds the unit"),
        vec![concrete_model(), abstract_model()],
        Vec::new(),
    )
    .unwrap_or_else(|refusal| panic!("{text}: the assembler refuses: {refusal:?}"))
    .with_unwritten_refinements()
    .with_unwritten_protocols()
}

#[derive(Clone, Copy)]
enum Entry {
    Strict,
    ProtocolResults,
    Continuation,
}

/// The unit `package` checked through `entry` under the default limits.
fn checked_through(
    package: PackageDeclarations,
    entry: Entry,
    cancel: &Cancel,
) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let (mode, limits) = (CheckMode::Linked, CheckingLimits::default());
    let evaluator = &crate::check::test_support::ZeroRewardEvaluator;
    match entry {
        Entry::Strict => package.check_with_cancel(mode, limits, evaluator, cancel),
        Entry::ProtocolResults => {
            package.check_with_protocol_results_and_cancel(mode, limits, evaluator, cancel)
        }
        Entry::Continuation => {
            package.check_with_protocol_continuation_and_cancel(mode, limits, evaluator, cancel)
        }
    }
}

/// Every refusal the entry reports for `text`, in order: those of a returned
/// error list (`error`), or those a returned graph holds on the unit (`unit`)
/// and then on each protocol (its name). A returned graph starts with
/// `graph`.
fn reported(text: &str, entry: Entry) -> Vec<String> {
    let package = assembled(text);
    let regions = package.regions();
    let line = |owner: &str, refusal: &SemanticCheckRefusal| {
        let region = regions
            .refusal_region(refusal)
            .unwrap_or_else(|| panic!("{refusal:?} names a region"));
        let start = usize::try_from(region.start()).expect("a start");
        let end = usize::try_from(region.end()).expect("an end");
        format!(
            "{owner} {:?}/{} {}",
            refusal.cause.code(),
            refusal.cause.cause().unwrap_or("-"),
            &text[start..end],
        )
    };
    match checked_through(package, entry, &Cancel::new()) {
        Err(refusals) => refusals
            .iter()
            .map(|refusal| line("error", refusal))
            .collect(),
        Ok(graph) => std::iter::once("graph".to_owned())
            .chain(
                graph
                    .unit_refusals()
                    .iter()
                    .map(|refusal| line("unit", refusal)),
            )
            .chain(graph.protocol_refusals().iter().flat_map(|protocol| {
                protocol
                    .refusals
                    .iter()
                    .map(|refusal| line(&protocol.declaration, refusal))
            }))
            .collect(),
    }
}

const FUNCTION: &str = "function steady using v(): Boolean pure { true }\n";
const BAD_FUNCTION: &str = "function skewed using v(): Boolean pure { 1 }\n";
const INVARIANT: &str = "invariant Held using v on M::Node at current { true }\n";
const BAD_INVARIANT: &str = "invariant Invalid using v on M::Node at current { self.total }\n";
const PRECONDITION: &str = "pre Ready using v on M::Node::step { true }\n";
const TEMPORAL: &str = "temporal Due using t over (view: M::Node) clock \"model-steps\" \
    on origin { holds(true) }\n";
const BAD_TEMPORAL: &str = "temporal Late using t over (view: M::Node) clock \"model-steps\" \
    on origin { holds(1) }\n";
const SOLO: &str = "protocol Solo using pp over (k: M::Node) on origin {\n\
    role w on M::Node;\n\
    run sequence Main {\n\
    attempt A by w on M::Node::step contracts [] as (a: M::Flag) { true };\n\
    }\n\
    finish Done as (d: M::Receipt) { true };\n}\n";

/// `Fill` refused by its own checks: a nested `memory` default that differs
/// from its outermost `parallel`'s.
fn broken_fill() -> String {
    fill("memory tso").replace(
        "branch left attempt A by w on M::Node::step contracts [] as (a: M::Flag) { true };",
        "branch left parallel Inner memory sc { \
         branch x attempt X by w on M::Node::step contracts [] as (xx: M::Flag) { true }; \
         branch y attempt Y by w on M::Node::step contracts [] as (yy: M::Flag) { true }; \
         } join all [x, y];",
    )
}

/// [`ROWS`] with a `step` row that passes `add` one argument too many.
fn bad_rows() -> String {
    ROWS.replace(
        "step M::Node::step -> A::Acc::add(self);",
        "step M::Node::step -> A::Acc::add(self, 1);",
    )
}

/// A unit with work for every stage of the pass.
fn whole_unit() -> String {
    [
        &header(true),
        FUNCTION,
        INVARIANT,
        PRECONDITION,
        TEMPORAL,
        &fill(""),
        &refinement(ROWS),
    ]
    .concat()
}

/// The pass over one unit makes a fixed number of charges, and the smallest
/// `s3.work_units` budget that admits the unit is fixed: one unit less stops
/// it at the work budget and gives no graph.
#[test]
fn the_whole_pass_makes_a_fixed_number_of_charges() {
    const CHARGES: u32 = 208;
    const WORK_UNITS: u64 = 206;

    let text = whole_unit();
    let check = |budget: u64, cancel: &Cancel| {
        assembled(&text).check_with_cancel(
            CheckMode::Linked,
            CheckingLimits::default().with_work_budget(budget),
            &crate::check::test_support::ZeroRewardEvaluator,
            cancel,
        )
    };
    let cancel = Cancel::new();
    let counting = cancel.count_charges();
    check(CheckingLimits::default().work_budget(), &cancel)
        .unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"));
    let charges = cancel.charges();
    drop(counting);

    let (mut refused, mut admitted) = (0, CheckingLimits::default().work_budget());
    while admitted - refused > 1 {
        let middle = refused + (admitted - refused) / 2;
        if check(middle, &Cancel::new()).is_ok() {
            admitted = middle;
        } else {
            refused = middle;
        }
    }
    assert_eq!((charges, admitted), (CHARGES, WORK_UNITS));

    let refusals = check(WORK_UNITS - 1, &Cancel::new()).expect_err("one unit short");
    assert!(
        matches!(
            refusals.last().map(|refusal| refusal.cause.unwrapped()),
            Some(CheckCause::ResourceExhausted(_))
        ),
        "{refusals:?}"
    );
}

/// Each policy makes a fixed number of charges, on a clean unit and on units
/// where the policies take different paths past a refused protocol or state
/// clause.
#[test]
fn each_policy_makes_a_fixed_number_of_charges() {
    let protocols = broken_fill() + SOLO;
    // The unit, then its charges under the strict, protocol-results and
    // continuation policies.
    let cases: [(String, [u32; 3]); 3] = [
        (whole_unit(), [208, 208, 208]),
        (
            header(true) + BAD_INVARIANT + &protocols + TEMPORAL,
            [2, 2, 70],
        ),
        (header(true) + &protocols + TEMPORAL, [6, 68, 68]),
    ];
    let counted = cases.clone().map(|(text, _)| {
        let counts = [Entry::Strict, Entry::ProtocolResults, Entry::Continuation].map(|entry| {
            let cancel = Cancel::new();
            let _counting = cancel.count_charges();
            // A refused unit is counted up to its refusal.
            let _ = checked_through(assembled(&text), entry, &cancel);
            cancel.charges()
        });
        (text, counts)
    });
    assert_eq!(counted, cases);
}

/// Units with defects in different stages: each of the three policies
/// reports exactly this list, in this order. The strict list leads with the
/// refused protocol's own refusal and ends at the refinements.
#[trace("TC-541", "FR-136-AC-8", "FR-503-AC-8")]
#[test]
fn defects_in_different_stages_report_in_a_fixed_order_under_each_policy() {
    const CLAUSE: &str = "error InvalidModelBinding/conflicting-binding sc";
    const ROW: &str =
        "error IllTyped/operator-ineligible step M::Node::step -> A::Acc::add(self, 1);";
    const INVALID: &str = "error IllTyped/non-boolean-root self.total";
    const LATE: &str = "error IllTyped/non-boolean-root 1";
    const SKEWED: &str = "error IllTyped/type-mismatch 1";
    const FILL: &str = "Fill InvalidModelBinding/conflicting-binding sc";
    const UNIT: &str = "unit IllTyped/non-boolean-root self.total";

    let protocols = broken_fill() + SOLO;
    let rows = refinement(&bad_rows());
    // The unit's declarations after the header, then the list under the
    // strict, protocol-results and continuation policies.
    let cases: [(String, [&[&str]; 3]); 7] = [
        (
            protocols.clone() + &rows + BAD_TEMPORAL,
            [&[CLAUSE, ROW], &[ROW, LATE], &[ROW, LATE]],
        ),
        (
            BAD_INVARIANT.to_owned() + &protocols + BAD_TEMPORAL,
            [&[INVALID], &[INVALID], &[INVALID, LATE]],
        ),
        (
            BAD_INVARIANT.to_owned() + &protocols,
            [&[INVALID], &[INVALID], &["graph", UNIT, FILL]],
        ),
        (
            BAD_INVARIANT.to_owned() + &protocols + &rows,
            [&[INVALID, ROW], &[INVALID, ROW], &[INVALID, ROW]],
        ),
        (
            BAD_FUNCTION.to_owned() + BAD_INVARIANT + &broken_fill() + BAD_TEMPORAL,
            [&[SKEWED], &[SKEWED], &[SKEWED]],
        ),
        (
            protocols.clone() + BAD_TEMPORAL,
            [&[CLAUSE], &[LATE], &[LATE]],
        ),
        (protocols, [&[CLAUSE], &["graph", FILL], &["graph", FILL]]),
    ];
    for (declarations, expected) in cases {
        let text = header(true) + &declarations;
        let entries = [Entry::Strict, Entry::ProtocolResults, Entry::Continuation];
        for (entry, expected) in entries.into_iter().zip(expected) {
            assert_eq!(reported(&text, entry), expected, "{text}");
        }
    }
}

/// A later meter stop must remain in the error list beside the kept clause.
#[trace("FR-503-AC-8")]
#[test]
fn a_reached_work_budget_keeps_the_refused_state_clause() {
    let text = header(true) + BAD_INVARIANT + FUNCTION + TEMPORAL + &fill("") + &refinement(ROWS);
    for budget in [16, 32, 64] {
        let refusals = assembled(&text)
            .check_with_protocol_continuation_and_cancel(
                CheckMode::Linked,
                CheckingLimits::default().with_work_budget(budget),
                &crate::check::test_support::ZeroRewardEvaluator,
                &Cancel::new(),
            )
            .expect_err("the later stages reach the work budget");
        assert_eq!(
            refusals[0].cause.cause(),
            Some("non-boolean-root"),
            "{refusals:?}"
        );
        assert_eq!(
            refusals
                .iter()
                .filter(|refusal| refusal.cause.cause() == Some("non-boolean-root"))
                .count(),
            1,
            "{refusals:?}"
        );
        assert!(
            matches!(
                refusals.last().map(|refusal| refusal.cause.unwrapped()),
                Some(CheckCause::ResourceExhausted(cause))
                    if cause.kind == crate::check::CheckingLimitKind::WorkBudget
                        && cause.limit == budget
            ),
            "{refusals:?}"
        );
    }
}

/// An assembled graph's own checks cannot replace the kept clause refusal.
#[trace("FR-503-AC-8")]
#[test]
fn graph_checks_keep_the_refused_state_clause() {
    let text = header(true)
        + BAD_INVARIANT
        + SOLO
        + "abstraction Bindings using v { type M::Absent to \"missing::Type\"; }\n";
    let text = text.replace("filament.value.complete/v1", "filament.model.complete/v1");
    let after = checked_through(assembled(&text), Entry::Continuation, &Cancel::new())
        .expect_err("the assembled graph cannot resolve the abstraction binding");
    assert_eq!(after.len(), 2, "{after:?}");
    assert_eq!(after[0].cause.cause(), Some("non-boolean-root"));
    assert!(
        matches!(after[1].cause.unwrapped(), CheckCause::Abstraction(_)),
        "{after:?}"
    );
}

/// The continuation policy keeps checking past a refused state clause: the
/// graph holds the refusal on the unit and the independent protocol, and no
/// state clause, the clean one included, so the records stage reads none.
#[trace("TC-1298", "FR-503-AC-6")]
#[test]
fn the_continuation_past_a_refused_state_clause_carries_no_state_clause() {
    let rest = INVARIANT.to_owned() + PRECONDITION + SOLO + TEMPORAL;
    let held = |declarations: &str| {
        let text = header(true) + declarations;
        let graph = checked_through(assembled(&text), Entry::Continuation, &Cancel::new())
            .unwrap_or_else(|refusals| panic!("{text}: {refusals:?}"));
        (
            graph.unit_refusals().len(),
            graph.protocol_refusals().len(),
            graph
                .checked()
                .protocols()
                .iter()
                .map(|protocol| protocol.name().to_owned())
                .collect::<Vec<_>>(),
            graph
                .checked()
                .state_clauses()
                .iter()
                .map(|clause| clause.name().to_owned())
                .collect::<Vec<_>>(),
            graph.checked().temporal_clauses().len(),
            graph.requirements().len(),
        )
    };
    let solo = vec!["Solo".to_owned()];
    assert_eq!(
        held(&rest),
        (
            0,
            0,
            solo.clone(),
            vec!["Held".to_owned(), "Ready".to_owned()],
            1,
            4
        )
    );
    assert_eq!(
        held(&(BAD_INVARIANT.to_owned() + &rest)),
        (1, 0, solo, Vec::new(), 1, 2)
    );
}
