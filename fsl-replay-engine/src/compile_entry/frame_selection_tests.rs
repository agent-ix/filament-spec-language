// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cancellation at the actual proved-package association walk.
use super::*;
use filament_exact::{Cancel, CancelCause, Identifier, ValueLimits};
use fsl_foundation::SourceIdentity;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::request::{ReplayPackage, StateEnvironment};
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::target::RequestTargetWire;
use fsl_replay_spine::spine::call_site::CallSiteUnit;
use fsl_replay_spine::spine::{DependencyInput, RequestClocks};
use ix_trace_rs::trace;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::rc::Rc;

fn request() -> ReplayRequestWire {
    let model = include_bytes!("../../../examples/config-version/model.semantic-ir.json");
    let source = b"language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = \"example/config-version\";\npre Guard using v on Config::ConfigVersion::attemptUpdate { true }\n";
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let models = fsl_model_intake::package_input(
        [model.as_slice()],
        &bounds,
        exec.storage().budget(),
    )
    .unwrap();
    let dependencies = DependencyInput::default();
    let clocks = RequestClocks::default();
    let site = crate::spine::call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "unit"),
        CallSiteUnit::new("fixture", "unit.native", source),
        fsl_replay_spine::spine::call_site::CallSiteInputs {
            packages: &models,
            dependencies: &dependencies,
            clocks: &clocks,
        },
        &OperationName {
            model: Identifier::construct("Config".into(), &bounds, exec.storage().budget())
                .unwrap(),
            object: Identifier::construct(
                "ConfigVersion".into(),
                &bounds,
                exec.storage().budget(),
            )
                .unwrap(),
            operation: Identifier::construct(
                "attemptUpdate".into(),
                &bounds,
                exec.storage().budget(),
            )
            .unwrap(),
        },
        &exec,
    )
    .unwrap();
    ReplayRequestWire {
        certificate: None,
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap(),
        profile_selections: vec![],
        dependencies: vec![],
        replay_target: RequestTargetWire::frame_operation(site.site.frame_operation.clone()),
        source: ReplaySource::ClaimFree.into(),
        invocation: None,
        observation: None,
        source_invocation: None,
        obligation_identity: site.site.obligation_identity().clone(),
        backend: "fixture".into(),
        state_environment: StateEnvironment::new(vec![]),
        value_limits: ValueLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        },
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
    {
        let cancel = Cancel::new();
        let token = cancel.clone();
        let visited = Rc::new(Cell::new(0));
        let observed = Rc::clone(&visited);
        let _scope = association_observer::Scope::install(move |index| {
            observed.set(index + 1);
            if index == 1 {
                token.cancel(CancelCause::Requested);
            }
        });
        let result = prepare_frame_replay_selection(&wire, &caller, &cancel);
        assert!(
            matches!(result, Err(FrameReplayPreparationRefusal::Stopped(_)))
        );
        assert_eq!(
            visited.get(),
            2,
            "association must stop at the cancelled row, before the final return poll"
        );
    }
}
