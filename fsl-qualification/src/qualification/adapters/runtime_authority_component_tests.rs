// SPDX-License-Identifier: AGPL-3.0-or-later
//! Component reference controls; no generated expected artifact is published.

#[path = "../../../../fsl-qualification/tests/it/runtime_authority/input.rs"]
mod owner_input;

use filament_contract_model::{
    CheckedPackageReadLimits, NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use fsl_analyze::monitor_root::{PlanAuthoritySelection, PlanAuthorityValidationCaps};
use fsl_foundation::node_wire::WireNodeId;
use fsl_replay::spine::SpineLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::super::super::{
    json_equal, settle_execution, ConsumerType, Expected, Input, Operation, Subject, Vector,
    VectorApplicability, VectorOutcome,
};
use super::super::{InputFile, InputKind, Inputs};

#[test]
#[trace("FR-1062-AC-1", "FR-1062-AC-2", "FR-1062-AC-3")]
fn staged_authority_matches_a_separate_direct_native_owner_call_in_complete_bytes() {
    let fixture = owner_input::fixture();
    let (model, program) = owner_input::assets();
    let maximum = filament_observation::authority::Limits::owner_max();
    let descriptor = json!({"fixture":"plan-authority",
        "authority_limits":[maximum.max_input_bytes,maximum.max_output_bytes,maximum.max_depth,maximum.max_string_bytes,maximum.max_population_entries,maximum.max_positions,maximum.max_capture_bindings,maximum.max_required_sources,maximum.max_bundle_components,maximum.max_replacements,maximum.max_conflicts,maximum.max_lineage_children,maximum.max_visited_fields],
        "read_limits":[67108864,1000000,10000000,10000000,10000,1000000000],
        "order_bytes":1048576,"budget":[100000000,100000000,100000000],"locus":[37,"fsl_authority_selection"],
        "program":"monitor.native","models":["model.json"],"progress":"progress.json","events":null,
        "source":["agent-ix","monitor-root"],"checked_source":["agent-ix","monitor-root"],
        "package":"fixture","clause":"C",
        "checked_claim":[fixture.claim.package().as_str(),WireNodeId(fixture.claim.clause_node().clone()),{"role":fixture.claim.occurrence().origin().role().to_string(),"ordinal":fixture.claim.occurrence().origin().ordinal()},fixture.claim.clause_name()],
        "target":["counter","us",12,{"kind":"rational","numerator":"0","denominator":"1"},{"kind":"rational","numerator":"1","denominator":"500"},3600,8],"agreement_horizon":8
    });
    let descriptor = serde_json::to_vec(&descriptor).unwrap();
    let files = [
        InputFile {
            kind: InputKind::Input,
            path: "inputs/authority.json".into(),
        },
        InputFile {
            kind: InputKind::Source,
            path: "inputs/monitor.native".into(),
        },
        InputFile {
            kind: InputKind::Model,
            path: "inputs/model.json".into(),
        },
        InputFile {
            kind: InputKind::Bytes,
            path: "inputs/progress.json".into(),
        },
    ];
    let inputs = Inputs {
        files: vec![
            (&files[0], descriptor.clone()),
            (&files[1], program.as_bytes().to_vec()),
            (&files[2], model),
            (&files[3], fixture.progress_request.clone()),
        ],
        unreadable_bytes: vec![],
    };
    // The reference reaches the owners directly, bypassing corpus staging,
    // descriptor decoding, the shared composition and the adapter under test.
    let progress = filament_observation::authority::admission::admit_progress(
        &fixture.progress_request,
        None,
        maximum,
    )
    .unwrap();
    let (progress, selection, _) = progress.into_parts();
    let caps = PlanAuthorityValidationCaps {
        read: CheckedPackageReadLimits {
            bytes: 67108864,
            nodes: 1000000,
            edges: 10000000,
            occurrences: 10000000,
            diagnostics: 10000,
            work: 1000000000,
        },
        order: filament_canonical::Limits::new(1048576),
    };
    let mut ledger = NativeJoinBudget::new(100000000, 100000000).with_read_storage_limit(100000000);
    let direct = fixture
        .root
        .admit_authority(
            PlanAuthoritySelection {
                source: &fixture.source,
                claim: &fixture.claim,
                observation_subject: selection.subject(),
                observation_clock: selection.clock(),
                observation_source: selection.source(),
            },
            Some(progress),
            caps,
            &mut ledger,
            NativeJoinLocus {
                source: NativeJoinLocusSource::ReachedRow(37),
                form: "fsl_authority_selection",
            },
        )
        .unwrap();
    let expected = super::super::runtime_authority_observation::observe(&Ok(direct), &ledger)
        .unwrap_or_else(|failure| {
            panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            )
        });
    let mut compilation = SpineLimits::default();
    compilation.imports.work = 100000000;
    let expected = Expected::Value { value: expected };
    let (selected_file, selected_bytes) = super::request(&inputs)
        .unwrap_or_else(|failure| {
            panic!(
                "fixture ingress: {}",
                serde_json::to_string(&failure).expect("serialize fixture ingress diagnostic")
            )
        })
        .unwrap();
    let vector = Vector {
        id: "authority-component-lifetime".into(),
        capability_id: "V1-RUN-006".into(),
        class: "positive".into(),
        mutation_of: None,
        subject: Subject {
            consumer_type: ConsumerType::Runtime,
            operation: Operation::Run,
        },
        applicability: VectorApplicability {
            consumer_types: vec![ConsumerType::Runtime],
        },
        input: Input { files: vec![] },
        expected: expected.clone(),
    };
    let (report, _) = super::with_settlement(
        &inputs,
        selected_file,
        selected_bytes,
        &expected,
        compilation,
        &fsl_replay::Cancel::new(),
        |execution, native, budget| {
            let native = native.expect("the actual native authority result is alive");
            let admitted = native
                .as_ref()
                .expect("the positive component is actually admitted");
            let budget = budget.expect("the original paid ledger is alive");
            let original_order = admitted.admitted_order().as_ptr();
            let original_progress = admitted.progress().bytes().as_ptr();
            let original_association = admitted.progress_context().as_ptr();
            let original_charge = budget.consumed();
            let original_read = budget.read_storage_consumed();
            let report = settle_execution(&vector, execution);
            assert_eq!(report.0.outcome, VectorOutcome::Passed);
            // These real owner borrows remain usable after full comparison and
            // construction of the actual VectorReport, not only projection.
            assert_eq!(admitted.admitted_order().as_ptr(), original_order);
            assert_eq!(admitted.progress().bytes().as_ptr(), original_progress);
            assert_eq!(admitted.progress_context().as_ptr(), original_association);
            assert_eq!(
                admitted.checked_tick_period().unwrap().numerator.as_ref(),
                "2"
            );
            assert_eq!(budget.consumed(), original_charge);
            assert_eq!(budget.read_storage_consumed(), original_read);
            report
        },
    );
    let Expected::Value { value } = expected else {
        unreachable!()
    };
    assert!(json_equal(&value, &report.actual));
    assert_eq!(
        report.actual["payload"]["checked_tick_period"],
        json!({"numerator":"2","denominator":"1"})
    );
    for pointer in [
        "/payload/package_bytes",
        "/payload/order_bytes",
        "/payload/progress_bytes",
        "/payload/association_bytes",
        "/payload/original_source/identity",
        "/payload/checked_tick_period/numerator",
        "/budget/consumed/work",
        "/budget/read_storage_consumed",
    ] {
        let mut changed = value.clone();
        *changed.pointer_mut(pointer).unwrap() =
            Value::String("different-independent-expectation".into());
        assert!(!json_equal(&changed, &report.actual), "{pointer}");
    }
    // Full listed-closure staging fails before any owner can accept the bytes.
    let unlisted = Inputs {
        files: inputs
            .files
            .iter()
            .filter(|(file, _)| file.kind != InputKind::Model)
            .cloned()
            .collect(),
        unreadable_bytes: vec![],
    };
    assert!(super::with_settlement(
        &unlisted,
        &files[0],
        &descriptor,
        &Expected::Value { value },
        compilation,
        &fsl_replay::Cancel::new(),
        |execution, native, budget| {
            assert!(native.is_none());
            assert!(budget.is_some());
            execution
        },
    )
    .is_err());
}
