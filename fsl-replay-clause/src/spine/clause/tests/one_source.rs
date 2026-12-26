// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-362-AC-7 (TC-1026 step 4): one source holding a model `relation` and a
//! `hyper` clause yields a checked unit with both clauses in its graph and a
//! type report, the hyper clause emits as one `claim`/`hyperproperty` node,
//! and a refusal is the clause's own typed cause, `NotEmitted` only in the
//! FR-488 cases. Every case compiles real source through the spine over the
//! `test/config-version` domain package.

use super::*;
use filament_exact::{Cancel, CancelCause, Stop};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::SettingLimits;
use fsl_replay_engine::spine::check;
use fsl_replay_spine::spine::lifecycle as front_end;
use fsl_replay_spine::spine::{parse, select, ParseRequest};
use fsl_semantics::check::{CheckCause, TemporalCause};

const INFINITE: &str = "filament.temporal.infinite-trace/v1";
const EVENT: &str = "filament.temporal.event-position.false-extension/v1";

const PREDICATE: &str = "predicate Positive using v(n: Integer): Boolean { n > 0 }";
const RELATION: &str = "relation Det using t over (x: Config::ConfigVersion::attemptUpdate, \
    y: Config::ConfigVersion::attemptUpdate) \
    { x.result = y.result and pre(x.self.versionNumber) = pre(y.self.versionNumber) \
    implies x.self.versionNumber = y.self.versionNumber }";
const READ_A_B: &str = "always holds(c.versionNumber @ a = c.versionNumber @ b)";

fn hyper(fairness: &str, body: &str) -> String {
    format!(
        "hyper NonInterference using t over behaviours (c: Config::ConfigVersion) \
         forall trace a of Config {fairness} forall trace b of Config \
         match {{ a.step.op = b.step.op }} {{ {body} }}"
    )
}

#[track_caller]
fn expect_front_end<T>(result: Result<T, front_end::FrontEndFailure>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(StageFailure::Cancelled(cause)) => std::panic::panic_any(cause),
        Err(StageFailure::Stopped(stop)) => std::panic::panic_any(stop),
        Err(other) => panic!("{context}: {other:?}"),
    }
}

/// `declarations` checked and linked through the spine under the temporal
/// profile `profile`.
fn produce(
    profile: &str,
    declarations: &str,
) -> (
    String,
    Result<
        fsl_foundation::diagnostic::Staged<fsl_replay_spine::spine::CheckedUnit>,
        fsl_replay_spine::spine::FrontEndFailure,
    >,
) {
    produce_under(profile, declarations, SpineLimits::default())
}

/// [`produce`] under `limits`.
fn produce_under(
    profile: &str,
    declarations: &str,
    limits: SpineLimits,
) -> (
    String,
    Result<
        fsl_foundation::diagnostic::Staged<fsl_replay_spine::spine::CheckedUnit>,
        fsl_replay_spine::spine::FrontEndFailure,
    >,
) {
    let document = config_version_domain_document_with_operations(Vec::new());
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let packages = match fsl_model_intake::package_input(
        [document.as_slice()],
        fixture.bounds(),
        fixture.storage(),
    ) {
        Ok(packages) => packages,
        Err(fsl_model_intake::ReadFailure::Refused(refusal)) => {
            panic!("the one-source domain package is admitted: {refusal:?}")
        }
        Err(fsl_model_intake::ReadFailure::Stopped(stop)) => std::panic::panic_any(stop),
    };
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"{profile}\";\n\
         model Config = {CONFIG_VERSION_PACKAGE_IDENTITY:?};\n\
         {declarations}\n"
    );
    let cancel = Cancel::new();
    let identity = fsl_foundation::SourceIdentity::new("test", "tc-1026");
    let parsed = expect_front_end(
        parse(
            &ParseRequest {
                source: &identity,
                path: "unit.native",
                bytes: text.as_bytes(),
            },
            limits.source,
            &cancel,
        ),
        "S1 and S2 read the unit",
    )
    .into_value();
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
    let models = expect_front_end(
        select(
            &parsed,
            &packages,
            limits.model,
            fixture.bounds(),
            fixture.storage(),
        ),
        "I1 admits the model",
    )
    .into_value();
    let checked = check(
        &parsed,
        fsl_replay_spine::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture.bounds(),
            fixture.storage(),
        ),
    );
    (text, checked)
}

/// FR-277-AC-4: front-end stage stops keep their exact cause when clause
/// compilation routes them to the run refusal boundary.
#[trace("FR-277-AC-4")]
#[test]
fn front_end_stop_conversion_preserves_kernel_stop_and_cancellation() {
    let stop = Stop::Physical(filament_exact::PhysicalStop::Allocation {
        requested_bytes: 41,
    });
    let Err(front_end::FrontEndStop::Kernel(actual)) =
        front_end::refusal_or_fault(StageFailure::Stopped(stop))
    else {
        panic!("a raw kernel Stop stays a FrontEndStop::Kernel");
    };
    assert_eq!(
        actual,
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: 41,
        })
    );

    let Err(front_end::FrontEndStop::Cancelled(actual)) =
        front_end::refusal_or_fault(StageFailure::Cancelled(CancelCause::Deadline))
    else {
        panic!("cancellation stays a FrontEndStop::Cancelled");
    };
    assert_eq!(actual, CancelCause::Deadline);
}

/// FR-255-AC-31: a hyper clause checked with `s3.nodes` 1 is a limit stop
/// naming bound 1, the setting `s3.nodes` and the node count it reached; the
/// default bound admits the same clause.
#[trace("FR-255-AC-31")]
#[test]
fn a_hyper_clause_stops_at_an_s3_node_bound_of_one() {
    let declarations = hyper("", READ_A_B);
    let mut one = SpineLimits::default();
    assert!(one.set_bound(fsl_foundation::Setting::S3Nodes, 1));
    let (_, checked) = produce_under(INFINITE, &declarations, one);
    let Err(StageFailure::Limit(denied)) = checked else {
        panic!("a one-node bound stops the clause: {checked:?}");
    };
    assert_eq!(denied.setting(), fsl_foundation::Setting::S3Nodes);
    assert_eq!(denied.configured_bound(), 1);
    assert_eq!(denied.actual(), 2, "the count the stop reports");
    let (_, unbounded) = produce(INFINITE, &declarations);
    unbounded.expect("the default bound admits the same clause");
}

/// The checked clause refusals of a unit the producer refused.
fn causes(
    refused: fsl_replay_spine::spine::FrontEndFailure,
) -> Vec<fsl_semantics::check::RetainedCheckRefusal> {
    let StageFailure::Refused(refusal) = refused else {
        panic!("a refusal, not {refused:?}");
    };
    match *refusal {
        CompileRefusal::Check { refusals } => refusals.into_refusals(),
        other => panic!("a check refusal, not {other:?}"),
    }
}

/// FR-362-AC-7, first sentence: a unit holding a `predicate`, a `relation`
/// clause over model operations and a `hyper` clause over `behaviours`
/// yields one checked unit whose graph holds the relation and the hyper
/// clause and whose emitted package holds the relation's
/// `claim`/`step_relation` node and the hyper clause's
/// `claim`/`hyperproperty` node, and which has a type report.
#[trace("FR-362-AC-7", "TC-1026")]
#[test]
fn a_relation_and_a_hyper_clause_yield_one_checked_unit_with_both_nodes() {
    let declarations = format!("{PREDICATE}\n{RELATION}\n{}", hyper("", READ_A_B));
    let (_, checked) = produce(INFINITE, &declarations);
    let staged = checked.expect("the unit checks and links");
    let unit = staged.value();

    let graph = unit.package().checker_record();
    let [relation] = graph.checked().step_relations() else {
        panic!("one relation in the graph");
    };
    assert_eq!(relation.name(), "Det");
    let [clause] = graph.checked().hyper_clauses() else {
        panic!("one hyper clause in the graph");
    };
    assert_eq!(clause.name(), "NonInterference");
    let (_, alone) = produce(INFINITE, PREDICATE);
    let predicate_only = alone.expect("the predicate alone checks");
    let obligations = unit.type_report().obligations().len();
    assert_ne!(obligations, 0, "the predicate leaves value obligations");
    assert!(
        obligations > predicate_only.value().type_report().obligations().len(),
        "the report reads the whole source, not the predicate alone"
    );

    let emission = fsl_package::emit(
        unit.package(),
        &fsl_package::EmitRequest::new(fsl_package_base::EmitLimits::fixture())
            .through_original_operation(),
    )
    .expect("the unit emits");
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("the wire is JSON");
    let nodes = wire["semantic_graph"]["nodes"].as_array().expect("nodes");
    let forms_of = |form: &str| -> Vec<&str> {
        nodes
            .iter()
            .filter(|node| node["semantic_form"] == form)
            .map(|node| node["node_tag"].as_str().expect("a node tag"))
            .collect()
    };
    assert_eq!(forms_of("step_relation"), ["claim"]);
    assert_eq!(forms_of("hyperproperty"), ["claim"]);
}

/// FR-362-AC-7, second sentence: the same unit with the `hyper` clause
/// carrying a fairness constraint under a bounded temporal profile is
/// refused only as `NotEmitted` for that clause, at the constraint's span,
/// and produces no checked unit (no graph and no type report).
#[trace("FR-362-AC-7", "TC-1026")]
#[test]
fn a_fairness_constraint_under_a_bounded_profile_is_refused_only_as_not_emitted() {
    let fairness = "fair weak Config::ConfigVersion::attemptUpdate;";
    let body = "always [0, 3] holds(c.versionNumber @ a = c.versionNumber @ b)";
    let declarations = format!("{PREDICATE}\n{RELATION}\n{}", hyper(fairness, body));
    let (text, checked) = produce(EVENT, &declarations);
    // The outcome is an error: it holds no CheckedUnit, so no graph and no
    // type report.
    assert!(
        matches!(checked, Err(StageFailure::Refused(_))),
        "a refusal carries no unit"
    );
    let found = causes(checked.expect_err("the unit is refused"));
    let [refusal] = found.as_slice() else {
        panic!("only a temporal refusal: {found:?}");
    };
    let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
        panic!("only a temporal refusal: {found:?}");
    };
    let TemporalCause::NotEmitted { name, span } = &**cause else {
        panic!("not emitted, got {cause:?}");
    };
    assert_eq!(name, "NonInterference", "the cause names the clause");
    assert_eq!(
        &text[span.start..span.end],
        "fair weak Config::ConfigVersion::attemptUpdate;"
    );
}

/// FR-362-AC-7, last sentence: a clause with a fault is refused with its
/// typed hyper cause, never with `NotEmitted`.
#[trace("FR-362-AC-7", "TC-1026")]
#[test]
fn a_faulty_hyper_clause_is_refused_with_its_own_cause_and_not_as_not_emitted() {
    let declarations = hyper("", "always holds(c.nope @ a = c.nope @ b)");
    let (_, checked) = produce(INFINITE, &declarations);
    let found = causes(checked.expect_err("the unit is refused"));
    let [refusal] = found.as_slice() else {
        panic!("only a hyper refusal: {found:?}");
    };
    let CheckCause::Hyper(cause) = refusal.cause.as_ref() else {
        panic!("only a hyper refusal: {found:?}");
    };
    assert!(
        matches!(
            **cause,
            fsl_semantics::check::HyperCause::BodyMissing { .. }
        ),
        "{cause:?}"
    );
}
