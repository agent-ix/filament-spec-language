// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1173 (FR-404): the context names an item by a member's request index, which
//! is also the index of the
//! item `items_from_requirements` writes for that member (FR-075). These
//! need `fsl-route`, which only the root crate's tests hold.

use filament_semantic_value::checking::CheckMode;

use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::supplied_stop::SuppliedLimits;
use fsl_foundation::{BackendId, SourceIdentity};
use fsl_replay::{
    run_with_replay_context, Call, CallArgument, CallerLimits, CanonicalAssignment,
    DependencyInput, InconclusiveCause, Integer, InvocationDocumentRef, ObjectEnvironment,
    ReplayLimits, ReplayRefusal, TerminalValue, Value, WitnessValue,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_route::request::items_from_requirements;
use fsl_route::Registry;
use fsl_semantics::check::PackageDeclarations;
use ix_trace_rs::trace;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function q using v(x: Int[0, 9]): Integer pure { x + 1 }\n";

/// A member's request, built from the item `items_from_requirements` writes
/// at the member's index and that item's real proof bounds, is an application
/// item: it builds, replays the application claim and settles
/// `inconclusive` with `replay-parity` (`x + 1` completes at `x = 9`).
#[trace("TC-1173", "FR-404-AC-2", "FR-071-AC-33")]
#[test]
fn a_members_item_bounds_build_a_request_that_replays() -> Result<(), ReplayRefusal> {
    let fixture = FixtureContext::new();
    let exec = fixture.exec();
    let invocation = invocation_ref("q-call");
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "call-replay-context-items".to_owned(),
    };
    let source_documents = crate::support::replay_source_documents::function_source_documents(
        &invocation,
        &observation,
    );
    let call = Call {
        clocks: Default::default(),
        wire_arguments: Vec::new(),
        canonical_values: false,
        snapshot: None,
        function: "q".to_owned(),
        arguments: vec![CallArgument {
            parameter: "x".to_owned(),
            value: Value::Integer(fixture_integer_value(3)),
        }],
        accounting: fsl_replay_base::limits::default_value_limits(),
        storage: filament_eval::StorageLimits::default(),
        supplied: SuppliedLimits::default(),
        backend: filament_eval::ExecutionBackendChoice::Interpreter,
        live_occurrences: fsl_replay::spine::DEFAULT_LIVE_OCCURRENCES,
    };
    let result = run_with_replay_context(fsl_replay::ReplayContextRun {
        unit: fsl_replay::CompileUnit {
            source: SourceIdentity::new("a", "u"),
            package_name: "fixture".to_owned(),
            path: "unit.native",
            bytes: SOURCE.as_bytes(),
        },
        packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
        dependencies: &DependencyInput::default(),
        limits: CallerLimits::default(),
        source_invocation: invocation.clone(),
        invocation: invocation.clone(),
        observation,
        source_documents,
        call: &call,
        objects: &ObjectEnvironment::default(),
        exec: &exec,
    })
    .expect("the call runs");

    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("a", "u"),
        "unit.native",
        SOURCE.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the model is admitted");
    let graph = PackageDeclarations::assemble(
        raw,
        "fixture".to_string(),
        unit,
        models,
        Vec::new(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the unit checks");
    let items = items_from_requirements(graph.requirements(), &Registry::new(), None);

    let member = &result.requirements().members()[0];
    let item = &items[member.request_index().get()];
    assert_eq!(item.occurrence(), member.occurrence());
    let plugin = BackendId::new("acme");
    let callable = graph.checked().functions().callable("q").expect("declared");
    let parameter = graph
        .semantic_graph()
        .node(callable.identity().clone())
        .and_then(|node| node.function_parameters())
        .expect("a function node")[0]
        .clone();
    let assignments = vec![CanonicalAssignment {
        parameter,
        value: WitnessValue::Integer(9),
    }];
    let wire = result
        .context()
        .request(
            result.context().run_token(),
            member.request_index(),
            item.proof_bounds(),
            &plugin,
            assignments,
            &exec,
        )
        .expect("an application item builds a request");
    assert_eq!(
        wire.replay_target.occurrence_key.as_ref(),
        Some(member.occurrence())
    );
    assert_eq!(wire.invocation.as_ref(), Some(&invocation));
    assert_eq!(wire.source_invocation.as_ref(), Some(&invocation));
    let record = crate::support::settle_plugin_request(
        wire,
        member.request_index(),
        plugin.clone(),
        ReplayLimits::default(),
    )?;
    assert!(
        matches!(
            record.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
        ),
        "member replay settles its actual outcome: {record:?}"
    );
    assert_eq!(record.backend(), Some(&plugin));
    Ok(())
}

fn invocation_ref(identity: &str) -> InvocationDocumentRef {
    InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "1".to_owned(),
    }
}
