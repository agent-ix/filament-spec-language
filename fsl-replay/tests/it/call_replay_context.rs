// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1173 (FR-404): `run_with_replay_context` returns, with the outcome and
//! members of `run_with_requirements`, a replay context from the same
//! compile, which builds requests only for the call's own items under the
//! run's package. The calls under test reach the `fsl_replay` root; the
//! oracle (a `PluginReplayContext` built from a separate compile) reads
//! `fsl_replay::spine`.
//!
//! Every member of a run is a `value-validity` application record, which
//! `PluginReplayContext::request` builds a request for and `replay` decides
//! as the application claim at the member's occurrence (FR-098-AC-22).

use filament_exact::Cancel;
use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_replay::spine::{self, ParseRequest};
use fsl_replay::{
    call_site, compile_package, run_with_replay_context, run_with_requirements, BackendId, Call,
    CallArgument, CallOutcome, CallSiteUnit, CallerLimits, CanonicalAssignment, DependencyInput,
    DomainKey, DomainKind, FiniteBound, InconclusiveCause, Integer, InvocationDocumentRef, NodeKey,
    ObjectEnvironment, PluginReplayContext, PluginReplayRefusal, ProofBound, QualifiedName,
    ReplayLimits, ReplayRefusal, ReplayRequestWire, RequestIndex, RunRefusal, RunWithReplayContext,
    SourceIdentity, SpineLimits, TerminalRecord, TerminalValue, Value, WitnessValue,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_node, fixture_origin, fixture_storage, scalar_limits,
};
use fsl_replay_spine::route::{route_bounds, route_exec};
use ix_trace_rs::trace;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n";
const R: &str = "function p using v(x: Int[0, 9]): Boolean pure { x > 3 }\n\
    function q using v(x: Int[0, 9]): Integer pure { x + 1 }\n\
    function r using v(x: Int[0, 9]): Integer pure { 10 mod (x + 1) }\n";

fn unit(extra: &str) -> String {
    format!("{HEADER}{R}{extra}")
}

fn identity() -> SourceIdentity {
    SourceIdentity::new("a", "u")
}

fn plugin() -> BackendId {
    BackendId::new("acme")
}

fn call(function: &str, x: Value) -> Call {
    call_with_live_occurrences(function, x, fsl_replay::spine::DEFAULT_LIVE_OCCURRENCES)
}

fn call_with_live_occurrences(function: &str, x: Value, live_occurrences: u64) -> Call {
    Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: function.to_owned(),
        arguments: vec![CallArgument {
            parameter: "x".to_owned(),
            value: x,
        }],
        accounting: scalar_limits(),
        storage: filament_eval::StorageLimits::default(),
        supplied: SuppliedLimits::default(),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences,
    }
}

fn integer(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

fn run(
    source: &str,
    call: &Call,
    limits: CallerLimits,
    cancel: &Cancel,
) -> Result<RunWithReplayContext, Box<RunRefusal>> {
    let source_invocation = invocation_ref("source");
    let invocation = invocation_ref("source");
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "selected-observation".to_owned(),
    };
    let source_documents =
        fsl_replay_base::test_support::function_source_documents(&source_invocation, &observation);
    let bounds = route_bounds(scalar_limits(), cancel);
    let exec = route_exec(&bounds);
    run_with_replay_context(fsl_replay::ReplayContextRun {
        unit: fsl_replay::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: source.as_bytes(),
        },
        packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
        dependencies: &DependencyInput::default(),
        limits,
        source_invocation,
        invocation,
        observation,
        source_documents,
        call,
        objects: &ObjectEnvironment::default(),
        exec: &exec,
    })
}

fn invocation_ref(identity: &str) -> InvocationDocumentRef {
    InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "1".to_owned(),
    }
}

fn run_q(source: &str) -> RunWithReplayContext {
    run(
        source,
        &call("q", integer(3)),
        CallerLimits::default(),
        &Cancel::new(),
    )
    .expect("the call runs")
}

/// The oracle: a `PluginReplayContext` from a separate compile.
fn oracle(source: &str, limits: CallerLimits) -> PluginReplayContext {
    let identity = identity();
    let cancel = fixture_bounds().cancel();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "unit.native",
            bytes: source.as_bytes(),
        },
        limits.spine.source,
        cancel,
    )
    .expect("parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.spine.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("selects")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits.spine,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .expect("checks")
    .into_value();
    let emitted = spine::package(&checked, spine::PackageEmissionLimits::default(), cancel)
        .expect("packages")
        .into_value();
    let source_invocation = invocation_ref("source");
    let invocation = invocation_ref("source");
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "selected-observation".to_owned(),
    };
    let source_documents =
        fsl_replay_base::test_support::function_source_documents(&source_invocation, &observation);
    let route = test_route();
    let exec = route_exec(&route);
    PluginReplayContext::new(
        &checked,
        &emitted,
        &models,
        limits,
        fsl_replay::PluginReplayInvocation::new(
            source_invocation,
            invocation,
            observation,
            source_documents,
        ),
        &exec,
    )
    .expect("the oracle context builds")
}

/// The bounds of a request-building route that is never cancelled.
fn test_route() -> filament_exact::Bounds {
    route_bounds(scalar_limits(), &Cancel::new())
}

fn integer_range(lower: i64, upper: i64) -> FiniteBound {
    FiniteBound::integer_range(
        Integer::from(lower),
        Integer::from(upper),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap()
}

fn bound_copy(bound: &ProofBound) -> ProofBound {
    bound
        .checked_copy(fixture_bounds(), fixture_storage())
        .expect("a fixture bound copies")
}

fn bound() -> ProofBound {
    ProofBound::new(
        DomainKey::Node {
            node: fixture_node(7),
            path: vec![],
        },
        Some(DomainKind::Integer),
        integer_range(0, 9),
    )
    .unwrap()
}

fn outcome_text(outcome: &CallOutcome) -> String {
    format!("{outcome:?}")
}

fn with_requirements(
    source: &str,
    call: &Call,
    limits: SpineLimits,
    cancel: &Cancel,
) -> Result<fsl_replay::RunWithRequirements, Box<fsl_replay::RunRefusal>> {
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = DependencyInput::default();
    let objects = ObjectEnvironment::default();
    let request = fsl_replay::RunRequest::new(
        fsl_replay::CompileUnit {
            source: identity(),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: source.as_bytes(),
        },
        &packages,
        &dependencies,
        limits,
        call,
        &objects,
        cancel,
    );
    let bounds = route_bounds(scalar_limits(), cancel);
    let exec = route_exec(&bounds);
    run_with_requirements(request, &exec, |_, _| ()).map(|(run, ())| run)
}

/// FR-404-AC-1: package id, outcome and members equal `run_with_requirements`'
/// and the package id equals `compile_package`'s.
#[trace("TC-1173", "FR-404-AC-1")]
#[test]
fn the_entry_returns_what_run_with_requirements_returns() {
    let source = unit("");
    let call = call("q", integer(3));
    let limits = CallerLimits::default();
    let result = run(&source, &call, limits, &Cancel::new()).expect("runs");
    let plain = with_requirements(&source, &call, limits.spine, &Cancel::new()).expect("runs");
    assert!(matches!(
        result.outcome(),
        CallOutcome::Completed(fsl_replay::CallValue::Integer(value)) if *value == Integer::from(4_i64)
    ));
    assert_eq!(result.requirements().members().len(), 1);
    assert_eq!(result.context().package_id(), result.package_id());
    assert_eq!(result.package_name(), plain.package_name());
    assert_eq!(
        outcome_text(result.outcome()),
        outcome_text(plain.outcome())
    );
    let keys = |members: &[fsl_replay::CallRequirement]| {
        members
            .iter()
            .map(|m| (m.occurrence().clone(), m.request_index()))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        keys(result.requirements().members()),
        keys(plain.requirements().members())
    );
    let route = test_route();
    let exec = route_exec(&route);
    let compiled = compile_package(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: identity(),
                package_name: "fixture".to_owned(),
                path: "unit.native",
                bytes: source.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &DependencyInput::default(),
            Default::default(),
            ReplayLimits::default(),
        ),
        &exec,
    )
    .expect("compiles");
    assert_eq!(result.package_id().identity(), compiled.package().name());
}

/// The node of `function`'s first parameter in `source`, read through a
/// separate compile.
fn parameter(source: &str, function: &str) -> NodeKey {
    let identity = identity();
    let limits = CallerLimits::default().spine;
    let cancel = Cancel::new();
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity,
            path: "unit.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("parses")
    .into_value();
    let models = spine::select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        limits.model,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("selects")
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &DependencyInput::default(),
            limits,
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .expect("checks")
    .into_value();
    let graph = checked.package().checker_record();
    let identity = graph
        .checked()
        .functions()
        .callable(function)
        .expect("declared")
        .identity();
    graph
        .semantic_graph()
        .node(identity.clone())
        .and_then(|node| node.function_parameters())
        .expect("a function node")[0]
        .clone()
}

fn assign(parameter: NodeKey, x: i128) -> Vec<CanonicalAssignment> {
    vec![CanonicalAssignment {
        parameter,
        value: WitnessValue::Integer(x),
    }]
}

/// The context's request for the run's one member and the oracle's for the
/// member's occurrence key, equal member by member.
fn member_request(
    source: &str,
    result: &RunWithReplayContext,
    function: &str,
    x: i128,
) -> ReplayRequestWire {
    let oracle = oracle(source, CallerLimits::default());
    let member = &result.requirements().members()[0];
    let parameter = parameter(source, function);
    let bounds = [bound_at(parameter.clone())];
    let route = test_route();
    let exec = route_exec(&route);
    let ours = result
        .context()
        .request(
            result.context().run_token(),
            member.request_index(),
            &bounds,
            &plugin(),
            assign(parameter.clone(), x),
            &exec,
        )
        .expect("a member is an application item");
    let theirs = oracle
        .request(
            member.occurrence(),
            &bounds,
            &plugin(),
            assign(parameter.clone(), x),
            &exec,
        )
        .expect("the oracle builds it too");
    assert_eq!(ours.package, theirs.package);
    assert_eq!(ours.obligation_identity, theirs.obligation_identity);
    assert_eq!(ours.replay_target, theirs.replay_target);
    assert_eq!(ours.dependencies, theirs.dependencies);
    assert_eq!(ours.backend, theirs.backend);
    assert_eq!(ours.stage_limits, theirs.stage_limits);
    assert_eq!(ours.value_limits, theirs.value_limits);
    assert_eq!(ours.byte_provision, theirs.byte_provision);
    assert_eq!(ours.declared_domains.len(), theirs.declared_domains.len());
    for (a, b) in ours.declared_domains.iter().zip(&theirs.declared_domains) {
        assert_eq!(format!("{a:?}"), format!("{b:?}"));
    }
    let (
        fsl_replay::ReplaySource::Input(ours_assignments),
        fsl_replay::ReplaySource::Input(theirs_assignments),
    ) = (&*ours.source, &*theirs.source)
    else {
        panic!("the replay requests retain their explicit input assignments");
    };
    assert_eq!(ours_assignments, theirs_assignments);
    assert_eq!(ours.profile_selections, theirs.profile_selections);
    assert_eq!(ours.state_environment, theirs.state_environment);
    assert_eq!(ours.supplied_limits, theirs.supplied_limits);
    assert_eq!(ours.object_environment, theirs.object_environment);
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(ours.package.bytes()).unwrap()["name"],
        result.package_name().as_str()
    );
    assert_eq!(
        ours.replay_target
            .members
            .function
            .as_ref()
            .map(QualifiedName::render_double_colon),
        Some(function.to_owned())
    );
    assert_eq!(
        ours.replay_target.occurrence_key.as_ref(),
        Some(member.occurrence())
    );
    ours
}

fn settle(wire: ReplayRequestWire) -> Result<TerminalRecord, ReplayRefusal> {
    crate::settle_plugin_request(
        wire,
        RequestIndex::new(0),
        plugin(),
        ReplayLimits::default(),
    )
}

/// FR-290-AC-2: a provider counterexample that reproduces the function
/// contract is refuted; an application claim that evaluates true and a
/// function contract that evaluates true settle replay-parity; an assignment
/// naming another function's parameter settles with replay-refused.
#[trace("TC-774", "FR-290-AC-2")]
#[test]
fn provider_counterexamples_settle_contract_application_parity_and_refusal(
) -> Result<(), ReplayRefusal> {
    let source = format!(
        "{}function other using v(y: Int[0, 9]): Integer pure {{ y + 1 }}\n",
        unit("")
    );
    let context = oracle(&source, CallerLimits::default());
    let route = test_route();
    let exec = route_exec(&route);
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        identity(),
        CallSiteUnit::new("fixture".to_owned(), "unit.native", source.as_bytes()),
        fsl_replay::CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &Default::default(),
        },
        &QualifiedName::unqualified("p", fixture_bounds(), fixture_storage())
            .expect("qualified name"),
        &exec,
    )
    .expect("the function site compiles");
    let p_x = parameter(&source, "p");
    let bounds = [bound_at(p_x.clone())];

    let refuted = settle(
        context
            .request(
                &site.site.declaration,
                &bounds,
                &plugin(),
                assign(p_x.clone(), 0),
                &exec,
            )
            .expect("the function contract has a replay request"),
    )?;
    assert!(matches!(
        refuted.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(refuted.backend(), Some(&plugin()));

    let application_run = run(
        &source,
        &call("p", integer(0)),
        CallerLimits::default(),
        &Cancel::new(),
    )
    .expect("the public call runs");
    assert_eq!(application_run.requirements().members().len(), 1);
    let application = &application_run.requirements().members()[0];
    let parity = settle(
        context
            .request(
                application.occurrence(),
                &bounds,
                &plugin(),
                assign(p_x.clone(), 0),
                &exec,
            )
            .expect("the application claim has a replay request"),
    )?;
    assert!(matches!(
        parity.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert_eq!(parity.backend(), Some(&plugin()));

    let contract_parity = settle(
        context
            .request(
                &site.site.declaration,
                &bounds,
                &plugin(),
                assign(p_x.clone(), 5),
                &exec,
            )
            .expect("the function contract has a replay request"),
    )?;
    assert!(matches!(
        contract_parity.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert_eq!(contract_parity.backend(), Some(&plugin()));

    let other_y = parameter(&source, "other");
    assert_ne!(
        other_y, p_x,
        "the other function has a distinct parameter id"
    );
    let wrong_parameter = settle(
        context
            .request(
                &site.site.declaration,
                &bounds,
                &plugin(),
                assign(other_y, 0),
                &exec,
            )
            .expect("the provider request is formed before replay refusal"),
    )?;
    // FR-290-AC-2 requires the `replay_refused` cause; this fixture's
    // particular invalid parameter is reported as `invalid_runtime_input`.
    assert!(matches!(
        wrong_parameter.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(
            fsl_foundation::Code::InvalidRuntimeInput
        ))
    ));
    assert!(wrong_parameter.replay_result().is_none());
    assert_eq!(wrong_parameter.backend(), Some(&plugin()));
    Ok(())
}

/// FR-404-AC-2: `q`'s member builds the oracle's request, and its replay
/// decides the application claim at the member: `x + 1` completes at
/// `x = 9`, so the item settles `inconclusive` with `replay-parity`, naming
/// `acme`. (The completed `10` is the call's value, not the claim's: the
/// replay result carries the claim's Boolean, FR-098.)
#[trace("TC-1173", "FR-404-AC-2")]
#[test]
fn a_completed_members_request_settles_replay_parity() -> Result<(), ReplayRefusal> {
    let source = unit("");
    let result = run_q(&source);
    let record = settle(member_request(&source, &result, "q", 9))?;
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert_eq!(record.backend(), Some(&plugin()));
    Ok(())
}

/// A retained pairing key cannot match a later run after its original
/// context has been dropped, even when the later run has the same input and
/// occurrence key.
#[trace("TC-1173", "FR-404-AC-10")]
#[test]
fn a_pairing_key_from_a_dropped_context_is_refused_by_a_later_run() {
    let source = unit("");
    let first = run_q(&source);
    let old_token = first.context().run_token();
    let old_member = first.requirements().members()[0].clone();
    let old_occurrence = old_member.occurrence().clone();
    drop(first);

    let later = run_q(&source);
    let later_member = &later.requirements().members()[0];
    assert_eq!(later_member.occurrence(), &old_occurrence);
    let route = test_route();
    let exec = route_exec(&route);
    let refusal = later
        .context()
        .request(
            old_token,
            old_member.request_index(),
            &[],
            &plugin(),
            Vec::new(),
            &exec,
        )
        .err()
        .expect("a dropped run's pairing key remains foreign");
    assert_eq!(
        refusal,
        PluginReplayRefusal::ForeignRun {
            received: old_token,
            run: later.context().run_token(),
        }
    );
}

/// Package identity is the checked package's `name` and checked-package
/// document type. A content-only edit changes the checked value without
/// changing that pair, while the run token still separates its requests.
#[trace("TC-1173", "FR-404-AC-5", "FR-404-AC-7")]
#[test]
fn content_edits_keep_package_identity_but_receive_distinct_run_tokens() {
    let source = unit("");
    let edited = unit("function s using v(x: Int[0, 9]): Integer pure { x + 2 }\n");
    let first = run_q(&source);
    let second = run_q(&edited);

    assert_eq!(first.package_id(), second.package_id());
    assert_eq!(first.package_id().identity(), "fixture");
    assert_eq!(
        first.package_id().version(),
        "filament.checked-package/v2",
        "the only version in the authoritative artifact is its document type"
    );
    assert_ne!(first.context().run_token(), second.context().run_token());

    let first_member = &first.requirements().members()[0];
    let second_member = &second.requirements().members()[0];
    assert_eq!(first_member.occurrence(), second_member.occurrence());
    let first_parameter = parameter(&source, "q");
    let second_parameter = parameter(&edited, "q");
    let first_bounds = [bound_at(first_parameter.clone())];
    let second_bounds = [bound_at(second_parameter.clone())];
    let route = test_route();
    let exec = route_exec(&route);
    let first_request = first
        .context()
        .request(
            first.context().run_token(),
            first_member.request_index(),
            &first_bounds,
            &plugin(),
            assign(first_parameter, 9),
            &exec,
        )
        .expect("the first run builds its own request");
    let second_request = second
        .context()
        .request(
            second.context().run_token(),
            second_member.request_index(),
            &second_bounds,
            &plugin(),
            assign(second_parameter, 9),
            &exec,
        )
        .expect("the edited run builds its own request");
    assert_ne!(
        first_request.package.bytes(),
        second_request.package.bytes()
    );
    assert_eq!(first_request.package_id().unwrap(), first.package_id());
    assert_eq!(second_request.package_id().unwrap(), second.package_id());
    assert_eq!(first_request.byte_provision[0].2, source.as_bytes());
    assert_eq!(second_request.byte_provision[0].2, edited.as_bytes());

    let refusal = first
        .context()
        .request(
            second.context().run_token(),
            second_member.request_index(),
            &second_bounds,
            &plugin(),
            Vec::new(),
            &exec,
        )
        .err()
        .expect("a content-equivalent identity pair does not bind runs");
    assert_eq!(
        refusal,
        PluginReplayRefusal::ForeignRun {
            received: second.context().run_token(),
            run: first.context().run_token(),
        }
    );
    let foreign_precedes_missing_index_and_duplicate_bounds = first
        .context()
        .request(
            second.context().run_token(),
            RequestIndex::new(99),
            &[bound(), bound()],
            &plugin(),
            Vec::new(),
            &exec,
        )
        .err()
        .expect("the foreign-run refusal precedes item and bound checks");
    assert!(matches!(
        foreign_precedes_missing_index_and_duplicate_bounds,
        PluginReplayRefusal::ForeignRun { .. }
    ));
}

/// The public Linked entry retains the same request when the call's
/// live-occurrence limit stops it before completing q.
#[trace("TC-1173", "FR-404-AC-3")]
#[test]
fn an_incomplete_public_calls_request_equals_the_completed_calls_request() {
    let source = unit("");
    let incomplete = run(
        &source,
        &call_with_live_occurrences("q", integer(3), 0),
        CallerLimits::default(),
        &Cancel::new(),
    )
    .expect("the public call returns its incomplete outcome and context");
    let CallOutcome::Incomplete(stopped) = incomplete.outcome() else {
        panic!(
            "the zero-live-occurrence call is incomplete: {:?}",
            incomplete.outcome()
        );
    };
    assert_eq!(stopped.setting_name(), Some("evaluation.live_occurrences"));
    let completed = run_q(&source);
    assert!(matches!(
        completed.outcome(),
        CallOutcome::Completed(fsl_replay::CallValue::Integer(value)) if *value == Integer::from(4_i64)
    ));
    let expected = member_request(&source, &completed, "q", 9);
    let built = member_request(&source, &incomplete, "q", 9);
    assert_eq!(built.package, expected.package);
    assert_eq!(built.obligation_identity, expected.obligation_identity);
    assert_eq!(built.replay_target, expected.replay_target);
    assert_eq!(built.byte_provision, expected.byte_provision);
}

/// The public Linked entry rejects RK before it can return a replay context.
/// Its Kernel runtime controls live at the existing internal coordinator seam.
#[trace("TC-1173", "FR-404-AC-3")]
#[test]
fn an_unproved_divisor_refuses_the_public_call_context_before_evaluation() {
    let source = unit("").replace("10 mod (x + 1)", "10 mod x");
    let refused = run(
        &source,
        &call("r", integer(0)),
        CallerLimits::default(),
        &Cancel::new(),
    )
    .expect_err("Linked compilation refuses an unproved divisor");
    let RunRefusal::Compile(compile) = refused.as_ref() else {
        panic!("the source fails during compilation: {refused:?}");
    };
    let spine::CompileRefusal::Check { refusals } = compile.as_ref() else {
        panic!("the source fails at S3: {refused:?}");
    };
    assert!(refusals.iter().any(|refusal| {
        refusal.cause.code().as_str() == "undefined_expression"
            && refusal.cause.cause() == Some("unproved-nonzero")
    }));
}

fn bound_at(node: NodeKey) -> ProofBound {
    ProofBound::new(
        DomainKey::Node { node, path: vec![] },
        Some(DomainKind::Integer),
        integer_range(0, 9),
    )
    .unwrap()
}

/// FR-404-AC-4: an index that is no member's refuses `NotACallItem` and
/// settles the item `failed`, naming the plugin.
#[trace("TC-1173", "FR-404-AC-4")]
#[test]
fn an_index_that_is_no_members_is_not_a_call_item() {
    let source = unit("");
    let result = run_q(&source);
    let route = test_route();
    let exec = route_exec(&route);
    let other = run(
        &source,
        &call("r", integer(1)),
        CallerLimits::default(),
        &Cancel::new(),
    )
    .expect("runs");
    let r_index = other.requirements().members()[0].request_index();
    for index in [r_index, RequestIndex::new(99)] {
        let refusal = result
            .context()
            .request(
                result.context().run_token(),
                index,
                &[],
                &plugin(),
                Vec::new(),
                &exec,
            )
            .err()
            .expect("not a call item");
        assert_eq!(
            refusal,
            PluginReplayRefusal::NotACallItem {
                request_index: index
            }
        );
        let diagnostic = refusal.diagnostic(0);
        assert_eq!(diagnostic.code(), "missing_declaration");
        assert_eq!(diagnostic.cause(), Some("missing-name"));
        let record = refusal
            .record(index, plugin())
            .expect("an unknown call item settles a failed record");
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Failed
        ));
        assert_eq!(record.backend(), Some(&plugin()));
    }
}

/// FR-404-AC-6: `CallerLimits.spine` bounds the run: `s1.tokens` of 1
/// refuses at the S1 token limit while `run_with_requirements` over the same
/// inputs under `SpineLimits::default()` completes, and the roomy limits
/// reach the member's request.
#[trace("TC-1173", "FR-404-AC-6")]
#[test]
fn only_the_spine_limits_bound_the_run() {
    let source = unit("");
    let call = call("q", integer(3));
    let tight = CallerLimits::from_operands(["s1.tokens=1"]).unwrap();
    let refusal = run(&source, &call, tight, &Cancel::new()).expect_err("refuses");
    let RunRefusal::Compile(compile) = &*refusal else {
        panic!("a compile refusal, not {refusal:?}");
    };
    assert!(
        format!("{compile:?}").contains("setting: S1Tokens, configured_bound: 1"),
        "{compile:?}"
    );
    with_requirements(&source, &call, SpineLimits::default(), &Cancel::new())
        .expect("the same inputs under the default SpineLimits complete");
    let roomy = CallerLimits::from_operands([
        "s1.tokens=200000",
        "library.definitions=9000",
        "value.integer_bits=5000",
    ])
    .unwrap();
    let result = run(&source, &call, roomy, &Cancel::new()).expect("completes");
    let member = &result.requirements().members()[0];
    let parameter = parameter(&source, "q");
    let route = test_route();
    let exec = route_exec(&route);
    let wire = result
        .context()
        .request(
            result.context().run_token(),
            member.request_index(),
            &[bound_at(parameter.clone())],
            &plugin(),
            assign(parameter.clone(), 9),
            &exec,
        )
        .expect("a member request");
    assert_eq!(wire.stage_limits["s1.tokens"], 200_000);
    assert_eq!(wire.stage_limits["library.definitions"], 9000);
    assert_eq!(wire.value_limits.integer_bits, 5000);
}

/// FR-404-AC-7: the refusal order is `NotACallItem`, then
/// FR-290's (`DuplicateBoundKey`), with two proof bounds at one key.
#[trace("TC-1173", "FR-404-AC-7")]
#[test]
fn not_a_call_item_comes_before_duplicate_bound_key() {
    let first = run_q(&unit(""));
    let r = run(
        &unit(""),
        &call("r", integer(1)),
        CallerLimits::default(),
        &Cancel::new(),
    )
    .expect("runs");
    let twice = [bound(), bound()];
    let q_index = first.requirements().members()[0].request_index();
    let r_index = r.requirements().members()[0].request_index();
    let route = test_route();
    let exec = route_exec(&route);
    let refusal = |index| {
        first
            .context()
            .request(
                first.context().run_token(),
                index,
                &twice,
                &plugin(),
                Vec::new(),
                &exec,
            )
            .err()
            .expect("refuses")
    };
    assert!(matches!(
        refusal(r_index),
        PluginReplayRefusal::NotACallItem { .. }
    ));
    assert!(matches!(
        first
            .context()
            .request(
                first.context().run_token(),
                q_index,
                &twice,
                &plugin(),
                Vec::new(),
                &exec,
            )
            .err(),
        Some(PluginReplayRefusal::DuplicateBoundKey { .. })
    ));
}

/// FR-404-AC-8: the entry refuses as `run_with_requirements` does and
/// returns no context.
#[trace("TC-1173", "FR-404-AC-8")]
#[test]
fn refusals_are_run_with_requirements_refusals() {
    let limits = CallerLimits::default();
    let cancelled = Cancel::new();
    cancelled.cancel(filament_exact::CancelCause::Requested);
    let cases: [(&str, Call, &Cancel); 4] = [
        (
            &unit(""),
            call("nope", integer(3)),
            &Cancel::new(),
        ),
        (
            &unit(""),
            call("q", Value::Boolean(true)),
            &Cancel::new(),
        ),
        (
            "not a program",
            call("q", integer(3)),
            &Cancel::new(),
        ),
        (&unit(""), call("q", integer(3)), &cancelled),
    ];
    for (source, call, cancel) in &cases {
        let ours = run(source, call, limits, cancel).expect_err("refuses");
        let theirs = with_requirements(source, call, limits.spine, cancel).expect_err("refuses");
        assert_eq!(format!("{ours:?}"), format!("{theirs:?}"));
    }
}

/// FR-290-AC-12, FR-290-AC-13: a `process-provider` identity is the tuple of
/// its declared domains (the proof bounds, ascending by key), node,
/// occurrence role and ordinal. Two identities are equal exactly when the
/// tuples are equal, a change of the domain tuple alone changes the identity,
/// no bound gives an empty entry list, and the request carries the identity
/// of its item's tuple.
#[trace("TC-774", "FR-290-AC-12", "FR-290-AC-13")]
#[test]
fn a_process_provider_identity_carries_its_declared_domain_tuple() {
    let source = unit("");
    let result = run_q(&source);
    let member = &result.requirements().members()[0];
    let parameter = parameter(&source, "q");
    let route = test_route();
    let exec = route_exec(&route);
    let request = |bounds: &[ProofBound]| {
        result
            .context()
            .request(
                result.context().run_token(),
                member.request_index(),
                bounds,
                &plugin(),
                assign(parameter.clone(), 0),
                &exec,
            )
            .expect("a member is an application item")
            .obligation_identity
    };
    let node = member.occurrence().node();
    let origin = member.occurrence().origin();
    let range = |upper: i64| {
        ProofBound::new(
            DomainKey::Node {
                node: parameter.clone(),
                path: vec![],
            },
            Some(DomainKind::Integer),
            integer_range(0, upper),
        )
        .unwrap()
    };
    let tuple = |bounds: &[ProofBound]| {
        fsl_package::ObligationIdentity::process_provider(
            node.clone(),
            origin,
            bounds.iter().map(bound_copy).collect(),
        )
        .unwrap()
    };

    // The request carries the identity of its item's tuple, domains included.
    let with_bound = request(&[range(9)]);
    assert_eq!(with_bound, tuple(&[range(9)]));
    assert_eq!(with_bound.declared_domains(), Some(&[range(9)][..]));
    assert_eq!(with_bound.node(), node);
    assert_eq!(
        with_bound.ordinal(),
        u32::try_from(origin.ordinal()).unwrap()
    );

    // Equal tuples give equal identities; only the domain tuple differs here.
    assert_eq!(request(&[range(9)]), with_bound);
    assert_ne!(request(&[range(8)]), with_bound);
    assert_ne!(request(&[]), with_bound);

    // No bound: the entry list is empty and nothing else differs.
    let unbounded = request(&[]);
    assert_eq!(unbounded.declared_domains(), Some(&[][..]));
    assert_eq!(unbounded, tuple(&[]));
    assert_eq!(unbounded.node(), with_bound.node());
    assert_eq!(unbounded.ordinal(), with_bound.ordinal());
    assert_eq!(unbounded.model(), with_bound.model());

    // The tag `process-provider` keeps it distinct from a CG identity of the
    // same node and ordinal.
    assert_ne!(
        unbounded,
        fsl_package::ObligationIdentity::new(node.clone(), None, with_bound.ordinal())
    );
}

/// FR-290-AC-13: the literal tuple. Node `11`, role `declaration`, ordinal 0
/// and one `integer_range` 0 to 9 bound at node `22` with an empty path; the
/// identity exposes each member, equals the same tuple and differs when only
/// the role, the node, the ordinal or the domain tuple differs; with no bound
/// its entry list is empty; a repeated domain key is refused.
#[trace("TC-774", "FR-290-AC-13")]
#[test]
fn the_process_provider_identity_is_the_ac_13_tuple() {
    use filament_exact::Role;
    use fsl_package::{ObligationIdentity, ObligationIdentityError};

    let domain = |node: u8, upper: i64| {
        ProofBound::new(
            DomainKey::Node {
                node: fixture_node(node),
                path: vec![],
            },
            Some(DomainKind::Integer),
            integer_range(0, upper),
        )
        .unwrap()
    };
    let origin = fixture_origin;
    let identity = |node: u8, role: &str, ordinal: u64, bounds: &[ProofBound]| {
        ObligationIdentity::process_provider(
            fixture_node(node),
            &origin(role, ordinal),
            bounds.iter().map(bound_copy).collect(),
        )
        .unwrap()
    };

    let tuple = identity(0x11, "declaration", 0, &[domain(0x22, 9)]);
    assert_eq!(tuple.declared_domains(), Some(&[domain(0x22, 9)][..]));
    assert_eq!(tuple.node(), &fixture_node(0x11));
    assert_eq!(
        tuple.occurrence_role().map(Role::as_str),
        Some("declaration")
    );
    assert_eq!(tuple.ordinal(), 0);
    assert_eq!(tuple.model(), None);

    // Equal tuples are equal; each member alone changes the identity.
    assert_eq!(tuple, identity(0x11, "declaration", 0, &[domain(0x22, 9)]));
    assert_ne!(tuple, identity(0x11, "declaration", 0, &[domain(0x22, 8)]));
    assert_ne!(tuple, identity(0x11, "declaration", 0, &[domain(0x23, 9)]));
    assert_ne!(tuple, identity(0x11, "declaration", 0, &[]));
    assert_ne!(tuple, identity(0x11, "expression", 0, &[domain(0x22, 9)]));
    assert_ne!(tuple, identity(0x12, "declaration", 0, &[domain(0x22, 9)]));
    assert_ne!(tuple, identity(0x11, "declaration", 1, &[domain(0x22, 9)]));

    // No bound: an empty entry list and no other difference.
    let unbounded = identity(0x11, "declaration", 0, &[]);
    assert_eq!(unbounded.declared_domains(), Some(&[][..]));
    assert_eq!(unbounded.node(), tuple.node());
    assert_eq!(unbounded.occurrence_role(), tuple.occurrence_role());
    assert_eq!(unbounded.ordinal(), tuple.ordinal());

    // Entries are held ascending by key, whatever order they are given in.
    let both = [domain(0x22, 9), domain(0x23, 9)];
    assert_eq!(
        identity(0x11, "declaration", 0, &both),
        identity(
            0x11,
            "declaration",
            0,
            &[bound_copy(&both[1]), bound_copy(&both[0])]
        )
    );

    // A repeated domain key is refused, not ordered by input position.
    assert!(matches!(
        ObligationIdentity::process_provider(
            fixture_node(0x11),
            &origin("declaration", 0),
            vec![domain(0x22, 9), domain(0x22, 8)],
        ),
        Err(ObligationIdentityError::DuplicateDomainKey)
    ));
}
