// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cancellation at the actual proved-package association walk.
use super::*;
use filament_exact::Identifier;
use fsl_foundation::SourceIdentity;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::limits::AccountingLimits;
use fsl_replay_base::request::{ReplayPackage, StateEnvironment};
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::target::RequestTargetWire;
use fsl_replay_spine::spine::call_site::CallSiteUnit;
use fsl_replay_spine::spine::{DependencyInput, RequestClocks};
use ix_trace_rs::trace;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

fn identifier(text: &str) -> Identifier {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    Identifier::construct(text.to_owned(), exec.bounds(), exec.storage().budget())
        .expect("a valid identifier")
}

fn request() -> ReplayRequestWire {
    let model = include_bytes!("../../../examples/config-version/model.semantic-ir.json");
    let source = b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = \"example/config-version\";\npre Guard using v on Config::ConfigVersion::attemptUpdate { true }\n";
    let models = fsl_model_intake::package_input([model.as_slice()]).unwrap();
    let site = crate::spine::call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "unit"),
        CallSiteUnit::new("fixture", "unit.native", source),
        &models,
        &DependencyInput::default(),
        &RequestClocks::default(),
        &OperationName {
            model: identifier("Config"),
            object: identifier("ConfigVersion"),
            operation: identifier("attemptUpdate"),
        },
    )
    .unwrap();
    ReplayRequestWire {
        certificate: None,
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap(),
        profile_selections: vec![],
        dependencies: vec![],
        replay_target: RequestTargetWire::frame_operation(site.site.frame_operation.clone()),
        source: ReplaySource::ClaimFree,
        invocation: None,
        observation: None,
        source_invocation: None,
        obligation_identity: site.site.obligation_identity().clone(),
        backend: "fixture".into(),
        state_environment: StateEnvironment::new(vec![]),
        accounting_limits: AccountingLimits::default().0,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: vec![],
        byte_provision: vec![("test".into(), "unit".into(), source.to_vec())],
        documents: vec![model.to_vec()],
    }
}

#[test]
#[trace("FR-121-AC-43")]
fn association_walk_cancels_before_remaining_genuine_proved_rows() {
    let wire = request();
    let caller = CallerLimits::default();
    let prepared = prepare_frame_replay_selection(&wire, &caller, &Cancel::new()).unwrap();
    let total = prepared.proved_package().graph().nodes().count();
    assert!(total > 2, "the final return poll must not suffice");
    drop(prepared);
    for cause in [CancelCause::Deadline, CancelCause::Requested] {
        let cancel = Cancel::new();
        let token = cancel.clone();
        let visited = Rc::new(Cell::new(0));
        let observed = Rc::clone(&visited);
        let _scope = association_observer::Scope::install(move |index| {
            observed.set(index + 1);
            if index == 1 {
                token.cancel(cause);
            }
        });
        let result = prepare_frame_replay_selection(&wire, &caller, &cancel);
        assert!(
            matches!(
                &result,
                Err(FrameReplayPreparationRefusal::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::from(cause)
            )
        );
        assert_eq!(
            visited.get(),
            2,
            "association must stop at the cancelled row, before the final return poll"
        );
    }
}
