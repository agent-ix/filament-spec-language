// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1039 (FR-107-AC-13 to AC-16, AC-18): a clause set reports its results
//! together over FR-108's `Config` unit, with the four added clauses on
//! `ConfigVersion::attemptUpdate`.
//!
//! `UpdateRaises` is written `self.versionNumber - pre(self.versionNumber) =
//! 1`: TC-1039's `= pre(..) + 1` is a `TypeMismatch` between `Int[0, 1000]`
//! and `Int[1, 1001]` on this unit. Step 6 (`UpdateDivides`, FR-107-AC-18) is
//! not built: the unit refuses it `AmbiguousLiteral` in every form tried, and
//! a `value(..)` of an optional not proved present is refused
//! `Unproved(Presence)`, so no clause reached an `Undefined` evaluation.

use super::frame_replay::{unit_for, Unit};
use super::*;
use fsl_eval::value::{ClauseSetEvaluation, ClauseSetOutcome};

const CLAUSES: &str = "\
pre UpdateAllowed using v on Config::ConfigVersion::attemptUpdate { self.versionNumber < 3 }\n\
pre UpdateNotMax using v on Config::ConfigVersion::attemptUpdate { self.versionNumber < 1000 }\n\
\
post UpdateRaises using v on Config::ConfigVersion::attemptUpdate { self.versionNumber - pre(self.versionNumber) = 1 }\n";

fn unit() -> Unit {
    let (base, _) = config_version_unit_and_packages();
    unit_for(format!("{base}{CLAUSES}"), config_version_domain_document())
}

/// The documents of the TC-1039 invocations and the current snapshot.
pub(super) struct Documents {
    pub(super) snapshots: fsl_semantics::model::observation::DocumentProvision,
    pub(super) invocations: fsl_semantics::model::observation::DocumentProvision,
}

impl Documents {
    /// An `attemptUpdate` invocation on `child` whose version goes `from` to
    /// `to`, with `root` at 0 in both snapshots.
    pub(super) fn invocation(&mut self, name: &str, from: i64, to: i64) -> DocumentRef {
        let (pre, pre_bytes) = document_ref_and_bytes(&format!("{name}-pre"), |label| {
            config_version_invocation_snapshot(label, "pre", 0, from)
        });
        let (post, post_bytes) = document_ref_and_bytes(&format!("{name}-post"), |label| {
            config_version_invocation_snapshot(label, "post", 0, to)
        });
        let (invocation, bytes) = document_ref_and_bytes(name, |label| {
            config_version_invocation_bytes(label, &pre, &post, "child")
        });
        self.snapshots.insert(pre.clone(), pre_bytes);
        self.snapshots.insert(post.clone(), post_bytes);
        self.invocations.insert(invocation.clone(), bytes);
        invocation
    }

    /// The current snapshot `cur`: `root` 0 and `child` 1.
    fn current(&mut self) -> DocumentRef {
        self.current_snapshot("cur", 0, Some(1))
    }

    /// A current snapshot named `name`: `root` at `root_version`, and `child`
    /// at `child_version` naming `root` when there is one.
    pub(super) fn current_snapshot(
        &mut self,
        name: &str,
        root_version: i64,
        child_version: Option<i64>,
    ) -> DocumentRef {
        let (current, bytes) = document_ref_and_bytes(name, |label| {
            config_version_snapshot(label, root_version, child_version)
        });
        self.snapshots.insert(current.clone(), bytes);
        current
    }
}

pub(super) fn documents() -> Documents {
    Documents {
        snapshots: BTreeMap::new(),
        invocations: BTreeMap::new(),
    }
}

fn fixture_name(value: &str) -> QualifiedName {
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    QualifiedName::unqualified(value, fixture.bounds(), fixture.storage()).expect("fixture name")
}

/// `clause` admitted by FR-106 over `selection`.
pub(super) fn admit(
    unit: &Unit,
    documents: &Documents,
    clause: &str,
    selection: ClauseSelection,
) -> AdmittedObservations {
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let mut context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    let packages = fsl_model_intake::package_input(
        [unit.domain_document.as_slice()],
        context.bounds(),
        context.builder(),
    )
    .unwrap();
    let graph = unit.compiled.package.checker_record();
    let declaration = graph
        .checked()
        .state_clause(clause)
        .expect("the clause is declared");
    admit_clause_observations(
        graph,
        declaration,
        crate::spine::clause::ObservationSources {
            packages: &packages,
            model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            provisions: &Provisions {
                snapshots: &documents.snapshots,
                invocations: &documents.invocations,
            },
            observation_limits: ObservationLimits::default(),
        },
        &selection,
        &context,
    )
    .expect("the observations admit")
}

/// Each named clause admitted over `invocation`, in the order named.
fn over(
    unit: &Unit,
    documents: &Documents,
    invocation: &DocumentRef,
    names: &[&str],
) -> Vec<(QualifiedName, AdmittedObservations)> {
    names
        .iter()
        .map(|name| {
            let selection = config_version_invocation_selection(name, invocation.clone());
            (
                { fixture_name(name) },
                admit(unit, documents, name, selection),
            )
        })
        .collect()
}

fn evaluate(
    unit: &Unit,
    set: &[(QualifiedName, AdmittedObservations)],
) -> Result<ClauseSetEvaluation, CallFailure> {
    let borrowed: Vec<_> = set.iter().map(|(name, o)| (name.clone(), o)).collect();
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let mut context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    evaluate_with_context(unit, &borrowed, &mut context)
}

fn evaluate_with_context(
    unit: &Unit,
    borrowed: &[(QualifiedName, &AdmittedObservations)],
    context: &mut fsl_eval::context::EvalContext<'_>,
) -> Result<ClauseSetEvaluation, CallFailure> {
    unit.compiled.package.evaluate_clause_set(borrowed, context)
}

/// The entries as (name, completed Boolean or none).
fn entries(evaluation: &ClauseSetEvaluation) -> Vec<(String, Option<bool>)> {
    evaluation
        .results
        .iter()
        .map(|entry| {
            let completed = match &entry.evaluation.evaluation.outcome {
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(value))) => Some(*value),
                _ => None,
            };
            (entry.name.render_double_colon(), completed)
        })
        .collect()
}

fn expected(entries: &[(&str, Option<bool>)]) -> Vec<(String, Option<bool>)> {
    entries
        .iter()
        .map(|(name, value)| ((*name).to_owned(), *value))
        .collect()
}

/// TC-1039 step 1.
#[trace("TC-1039", "FR-107-AC-13")]
#[test]
fn a_set_reports_both_results_when_the_precondition_holds_and_one_when_it_does_not() {
    let unit = unit();
    let mut docs = documents();
    let (up12, up34) = (docs.invocation("up12", 1, 2), docs.invocation("up34", 3, 4));
    let names = ["UpdateAllowed", "UpdateRaises"];

    let held = evaluate(&unit, &over(&unit, &docs, &up12, &names)).unwrap();
    assert_eq!(
        entries(&held),
        expected(&[("UpdateAllowed", Some(true)), ("UpdateRaises", Some(true))])
    );
    assert_eq!(held.outcome, ClauseSetOutcome::True);

    let refused = evaluate(&unit, &over(&unit, &docs, &up34, &names)).unwrap();
    assert_eq!(
        entries(&refused),
        expected(&[("UpdateAllowed", Some(false))])
    );
    assert_eq!(refused.outcome, ClauseSetOutcome::False);

    // The slice order does not change a result.
    let reversed = over(&unit, &docs, &up12, &["UpdateRaises", "UpdateAllowed"]);
    assert_eq!(
        entries(&evaluate(&unit, &reversed).unwrap()),
        entries(&held)
    );
}

/// TC-1039 steps 2 and 3.
#[trace("TC-1039", "FR-107-AC-14")]
#[test]
fn a_set_orders_its_entries_by_kind_then_name_and_stops_at_the_first_false_precondition() {
    let unit = unit();
    let mut docs = documents();
    let (up12, up34) = (docs.invocation("up12", 1, 2), docs.invocation("up34", 3, 4));
    let names = ["UpdateRaises", "UpdateNotMax", "UpdateAllowed"];

    let held = evaluate(&unit, &over(&unit, &docs, &up12, &names)).unwrap();
    assert_eq!(
        entries(&held),
        expected(&[
            ("UpdateAllowed", Some(true)),
            ("UpdateNotMax", Some(true)),
            ("UpdateRaises", Some(true)),
        ])
    );
    assert_eq!(held.outcome, ClauseSetOutcome::True);

    let refused = evaluate(&unit, &over(&unit, &docs, &up34, &names)).unwrap();
    assert_eq!(
        entries(&refused),
        expected(&[("UpdateAllowed", Some(false))])
    );
    assert_eq!(refused.outcome, ClauseSetOutcome::False);

    // Step 3: the invariant `NoCycle` over its own observation comes first.
    let current = docs.current();
    let mut set = over(&unit, &docs, &up34, &["UpdateRaises", "UpdateAllowed"]);
    set.push((
        fixture_name("NoCycle"),
        admit(
            &unit,
            &docs,
            "NoCycle",
            config_version_current_selection("NoCycle", current, "child"),
        ),
    ));
    let with_invariant = evaluate(&unit, &set).unwrap();
    assert_eq!(
        entries(&with_invariant),
        expected(&[("NoCycle", Some(true)), ("UpdateAllowed", Some(false))])
    );
    assert_eq!(with_invariant.outcome, ClauseSetOutcome::False);
}

/// TC-1039 step 4.
#[trace("TC-1039", "FR-107-AC-15")]
#[test]
fn a_deadline_stops_a_clause_set_and_an_empty_set_is_true() {
    let unit = unit();
    let mut docs = documents();
    let up12 = docs.invocation("up12", 1, 2);
    let names = ["UpdateAllowed", "UpdateRaises"];
    let set = over(&unit, &docs, &up12, &names);

    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new().with_deadline();
    let mut context = fsl_replay_spine::route::route_ctx(fixture.bounds(), Default::default());
    let borrowed: Vec<_> = set
        .iter()
        .map(|(name, observations)| (name.clone(), observations))
        .collect();
    let exhausted = evaluate_with_context(&unit, &borrowed, &mut context).unwrap();
    assert_eq!(exhausted.results.len(), 1);
    assert_eq!(
        exhausted.results[0].name.render_double_colon(),
        "UpdateAllowed"
    );
    let FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
        cause: filament_exact::CancelCause::Deadline,
    })) = &exhausted.results[0].evaluation.evaluation.outcome
    else {
        panic!("a cancelled route stops the clause set with its deadline cause");
    };
    assert_eq!(exhausted.outcome, ClauseSetOutcome::Incomplete);

    let empty = evaluate(&unit, &[]).unwrap();
    assert!(empty.results.is_empty());
    assert_eq!(empty.outcome, ClauseSetOutcome::True);

    let first = evaluate(&unit, &set).unwrap();
    let second = evaluate(&unit, &set).unwrap();
    assert_eq!(entries(&first), entries(&second));
    assert_eq!(first.outcome, second.outcome);
    for (left, right) in first.results.iter().zip(&second.results) {
        assert_eq!(
            format!("{:?}", left.evaluation.evaluation),
            format!("{:?}", right.evaluation.evaluation)
        );
    }
}

/// TC-1039 step 5, the unknown-name and mismatch refusals (the duplicate
/// refusal needs `InputRefusal::DuplicateClause`, which is not in this test).
#[trace("TC-1039")]
#[test]
fn a_set_naming_an_unknown_clause_or_mismatched_observations_is_refused_whole() {
    let unit = unit();
    let mut docs = documents();
    let up12 = docs.invocation("up12", 1, 2);
    let allowed = over(&unit, &docs, &up12, &["UpdateAllowed"]);
    let raises = over(&unit, &docs, &up12, &["UpdateRaises"]);

    let unknown = vec![
        (
            allowed[0].0.clone(),
            admit(
                &unit,
                &docs,
                "UpdateAllowed",
                config_version_invocation_selection("UpdateAllowed", up12.clone()),
            ),
        ),
        (
            fixture_name("sameIdentity"),
            admit(
                &unit,
                &docs,
                "UpdateAllowed",
                config_version_invocation_selection("UpdateAllowed", up12.clone()),
            ),
        ),
    ];
    assert!(matches!(
        evaluate(&unit, &unknown),
        Err(CallFailure::Input(InputRefusal::UnknownClause(name))) if name == "sameIdentity"
    ));

    let mismatched = vec![(
        allowed[0].0.clone(),
        admit(
            &unit,
            &docs,
            "UpdateRaises",
            config_version_invocation_selection("UpdateRaises", up12.clone()),
        ),
    )];
    assert!(matches!(
        evaluate(&unit, &mismatched),
        Err(CallFailure::Input(InputRefusal::ObservationsMismatch))
    ));
}

/// TC-1039 step 5, the duplicate refusal. Needs `InputRefusal::DuplicateClause`
/// from filament-semantic-value.
#[trace("TC-1039", "FR-107-AC-16")]
#[test]
fn a_set_naming_a_clause_twice_is_refused_naming_it() {
    let unit = unit();
    let mut docs = documents();
    let up12 = docs.invocation("up12", 1, 2);
    let allowed = over(&unit, &docs, &up12, &["UpdateAllowed"]);
    let twice = vec![
        (
            allowed[0].0.clone(),
            admit(
                &unit,
                &docs,
                "UpdateAllowed",
                config_version_invocation_selection("UpdateAllowed", up12.clone()),
            ),
        ),
        (
            allowed[0].0.clone(),
            admit(
                &unit,
                &docs,
                "UpdateAllowed",
                config_version_invocation_selection("UpdateAllowed", up12.clone()),
            ),
        ),
    ];
    assert!(matches!(
        evaluate(&unit, &twice),
        Err(CallFailure::Input(InputRefusal::DuplicateClause(name))) if name == "UpdateAllowed"
    ));
}

/// FR-109-AC-9: an invariant dividing integers with no `Rational` expected
/// type is refused at `compile` as `ill_typed` (exit 20), so no package
/// exists to admit or evaluate.
#[trace("FR-109-AC-9", "TC-468")]
#[test]
fn an_integer_division_clause_is_refused_at_compile_as_ill_typed() {
    let (base, packages) = config_version_unit_and_packages();
    let clause = "invariant Ratio using v on Config::ConfigVersion at current \
        { 6 / (self.versionNumber - self.versionNumber) >= 0 }\n";
    let refusal = compile_result(compose(
        source(),
        super::frame_replay::IDENTITY,
        format!("{base}{clause}").as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    ))
    .expect_err("integer division has no Rational expected type");
    assert_eq!(refusal.code().as_str(), "ill_typed");
    assert_eq!(refusal.code().category().exit_code(), 20);
}
