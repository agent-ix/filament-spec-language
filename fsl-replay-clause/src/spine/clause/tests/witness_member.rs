// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-740 (FR-265): the separating witness of a claim whose domain is a
//! collection-typed object member, over `Config` with a `history` member
//! (`Sequence<VersionNumber>[0, 3]`). The record's value path names the
//! stored member, in the observation the claim reads it from.

use super::frame_replay::unit_for;
use super::*;
pub(super) use crate::history_fixture::{run_current, run_pre_call, run_post_invocation};
use crate::history_fixture::{CLAUSES, history_domain_document, packages, unit_text, snapshot, mid, request, run_invocation};
use filament_semantic_value::value_path::{ObservationIdentity, RuntimeValuePath, ValuePathStep, ValuePathSubject};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::SelectedObject;


#[trace("FR-003-AC-9")]
#[test]
fn private_history_and_maybe_history_source_keeps_format_identity() {
    compose(
        source(),
        "history.native",
        unit_text().as_bytes(),
        &packages(),
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("the original history member fixture emits");
}


/// Count authored comparisons retained on an invariant's own level.
pub(super) fn comparison_report_count_current(clause: &str, history: &[i64]) -> usize {
    let (label, bytes) = document_ref_and_bytes("member-current", |label| {
        snapshot(label, "current", history)
    });
    let selection = config_version_current_selection(clause, label.clone(), "mid");
    let snapshots = [(label, bytes)].into_iter().collect::<BTreeMap<_, _>>();
    let invocations = BTreeMap::new();
    let unit = unit_for(unit_text(), history_domain_document());
    let graph = unit.compiled.package.checker_record();
    let declaration = graph
        .checked()
        .state_clause(clause)
        .expect("the clause is declared");
    let packages = fsl_model_intake::package_input([unit.domain_document.as_slice()])
        .expect("the model package admits");
    let observations = admit_clause_observations(
        graph,
        declaration,
        &packages,
        ModelNormalizationLimits::default(),
        &Provisions {
            snapshots: &snapshots,
            invocations: &invocations,
        },
        &selection,
        ObservationLimits::default(),
    )
    .expect("the selected observation admits");
    let evaluation = unit
        .compiled
        .package
        .evaluate_clause(
            &QualifiedName::unqualified(clause).expect("the clause name is unqualified"),
            &observations,
            &mut Meter::new(default_accounting(1_000_000)),
        )
        .expect("the clause evaluates");
    graph
        .occurrences()
        .filter_map(|(_, _, location)| {
            matches!(
                &location.origin,
                filament_semantic_value::location::ExpressionOwner::StateClause {
                    clause: name,
                    ..
                } if name == clause
            )
            .then(|| evaluation.comparison(location))
            .flatten()
        })
        .count()
}


/// The value path of `mid.history` in the snapshot labelled `identity`.
fn history_path(report: &super::super::ClauseRunReport, identity: &str) -> RuntimeValuePath {
    let witness = report.witness.as_ref().expect("the claim is decided");
    let ValuePathSubject::Object(object) = &witness.value_path.subject else {
        panic!("a stored member's path names its object: {witness:?}");
    };
    assert_eq!(object.object().as_str(), "mid");
    RuntimeValuePath {
        observation: ObservationIdentity {
            authority: "test".to_owned(),
            identity: identity.to_owned(),
        },
        subject: witness.value_path.subject.clone(),
        steps: vec![ValuePathStep::Member("history".to_owned())],
    }
}

/// TC-740 step 7 (FR-265-AC-7): a `forall` over `self.history` stops at
/// 600, index 1, and its record names the stored member `mid.history` in
/// the current observation, with no index step.
#[trace("TC-740", "FR-265-AC-7")]
#[test]
fn tc_740_a_member_domain_records_the_stored_member() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let report = run_current("MemberAll", &[0, 600, 700]);
    let witness = report.witness.as_ref().expect("the forall is refuted");
    assert_eq!(witness.index, Some(1));
    assert_eq!(
        filament_exact::compare_keys(
            witness.deciding_element.value().expect("a kernel value"),
            &Value::Integer(filament_exact::Integer::from(600_i64))
        ),
        Some(std::cmp::Ordering::Equal)
    );
    assert!(
        fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
            &(witness.value_path),
            &(history_path(&report, "member-current")),
            &mut comparison_owner
        )
        .expect("the fixture path compares within the supplied owner")
    );
}

/// TC-740 step 7 (FR-265-AC-7): a set conversion of the stored member keeps
/// each element's stored position. `[700, 0, 600]` converts to the set
/// `{0, 600, 700}`; the `forall` stops at 600, stored at index 2 of
/// `mid.history`.
#[trace("TC-740", "FR-265-AC-7")]
#[test]
fn tc_740_a_converted_member_keeps_the_stored_position() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let report = run_current("ConvertedAll", &[700, 0, 600]);
    let witness = report.witness.as_ref().expect("the forall is refuted");
    assert_eq!(witness.index, Some(2));
    assert!(
        fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
            &(witness.value_path),
            &(history_path(&report, "member-current")),
            &mut comparison_owner
        )
        .expect("the fixture path compares within the supplied owner")
    );
}

/// TC-740 step 7 (FR-265-AC-7): a precondition reads the pre snapshot, so a
/// pre-call run and a run over an invocation give the same record, naming
/// `mid.history` in the pre observation, not the invocation's post one.
#[trace("TC-740", "FR-265-AC-7")]
#[test]
fn tc_740_a_precondition_names_the_pre_observation_in_both_forms() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let pre_call = run_pre_call(&[0, 600, 700]);
    let invocation = run_invocation(&[0, 600, 700]);
    let witness = pre_call.witness.as_ref().expect("the forall is refuted");
    assert_eq!(witness.index, Some(1));
    assert!(
        fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
            &(witness.value_path),
            &(history_path(&pre_call, "member-pre")),
            &mut comparison_owner
        )
        .expect("the fixture path compares within the supplied owner")
    );
    assert!(super::witness::records_equal(
        (invocation.witness).as_ref(),
        (pre_call.witness).as_ref(),
        &mut comparison_owner
    ));
}

/// TC-740 step 7 (FR-265-AC-7): a `forall` over `value(self.maybeHistory)`,
/// a stored collection reached through a present optional member, names
/// the member and then the option's payload (FSpec FR-207's option-value
/// step), not a collection built in the claim.
#[trace("TC-740", "FR-265-AC-7")]
#[test]
fn tc_740_an_optional_member_domain_records_the_option_value_step() {
    let mut comparison_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    let report = run_current("MaybeAll", &[0, 600, 700]);
    let witness = report.witness.as_ref().expect("the forall is refuted");
    assert_eq!(witness.index, Some(1));
    let mut expected = history_path(&report, "member-current");
    expected.steps = vec![
        ValuePathStep::Member("maybeHistory".to_owned()),
        ValuePathStep::OptionValue,
    ];
    assert!(
        fsl_foundation::runtime_value_path::runtime_value_path_equal_with_funding(
            &(witness.value_path),
            &(expected),
            &mut comparison_owner
        )
        .expect("the fixture path compares within the supplied owner")
    );
}
