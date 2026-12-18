// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parity accounting covers the resolved eligible identities only.

use super::*;
use crate::{parity, ParityInputs, ParityLimits, ParityRefusal};
use filament_eval::ExecutionBackendChoice;
use fsl_eval::execution::Interpreter;
use ix_trace_rs::trace;
use serde_json::json;

fn fixture() -> tempfile::TempDir {
    let root = tempfile::tempdir().unwrap();
    std::fs::write(root.path().join("good.native"), "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Keep using v(): Boolean pure { true }\n").unwrap();
    std::fs::write(
        root.path().join("call.json"),
        br#"{"function":"Keep","arguments":[],"accounting":{}}"#,
    )
    .unwrap();
    std::fs::write(root.path().join("native.json"), br#"{"format":"native-run/2","accounting_policy":"filament.value.accounting/v2","request":{"program":{"source":{"file":"good.native","authority":"test","identity":"native","document":"Native","formal_revision":1}},"models":[],"call":{"function":"Keep","arguments":[],"accounting":{"work_units":0}}}}"#).unwrap();
    let vector = |id, files| json!({"id":id,"subject":{"consumer_type":"runtime","operation":"run"},"applicability":{"consumer_types":["runtime"]},"input":{"files":files},"expected":{"disposition":"value","value":null}});
    let mut native = vector(
        "outside-native",
        json!([{"kind":"input","path":"native.json"},{"kind":"source","path":"good.native"}]),
    );
    native["expected"]["value"] = json!({"format":"filament-outcome/2","accounting_policy":"filament.value.accounting/v2","category":"incomplete","operation":"execute","last_stage":"S6a","artifacts":[],"diagnostics":[],"items":[],"result":{"kind":"incomplete","limit":{"kind":"work_units","field":"work_units","setting":"accounting.work_units","bound":"0","counter":"1"}}});
    let document = json!({"vectors":[
        vector("selected-function",json!([{"kind":"source","path":"good.native"},{"kind":"call","path":"call.json"}])),
        {"id":"selected-nonfunction","subject":{"consumer_type":"tool","operation":"format"}},
        vector("outside-poison",json!([{"kind":"source","path":"absent.native"},{"kind":"call","path":"call.json"}])),
        native
    ]});
    std::fs::write(
        root.path().join("complete-v1.json"),
        serde_json::to_vec(&document).unwrap(),
    )
    .unwrap();
    root
}

#[test]
#[trace("FR-563-AC-21", "FR-563-AC-19")]
fn resolved_parity_counts_exclude_outsiders_and_restore_selected_native_mismatch() {
    let root = fixture();
    let mut inputs = ParityInputs::new(root.path());
    inputs.count = 2;
    let selection = ResolvedSelection {
        vector_ids: BTreeSet::from(["selected-function".into(), "selected-nonfunction".into()]),
    };
    let backends = [(
        ExecutionBackendChoice::Jit,
        &Interpreter as &dyn fsl_eval::execution::SuppliedBackend,
        None,
    )];
    let report = parity::run_selected(
        &backends,
        &inputs,
        &ParityLimits::default(),
        &filament_exact::Cancel::new(),
        &selection,
    )
    .unwrap();
    assert_eq!(report.exit_code(), 0, "{report:#?}");
    assert_eq!(report.units, 3);
    assert_eq!(report.not_selected, 1);
    assert!(report.unbuildable.is_empty());
    assert!(report.native_outcomes.is_empty());
    let report = crate::run_parity(
        &backends,
        &inputs,
        &ParityLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    assert_eq!(report.exit_code(), 1);
    assert_eq!(report.units, 4);
    assert_eq!(report.not_selected, 1);
    assert_eq!(report.unbuildable.len(), 1);
    assert_eq!(report.unbuildable[0].id, "outside-poison");
    assert_eq!(report.native_outcomes.len(), 1);
    assert_eq!(report.native_outcomes[0].id, "outside-native");
    assert!(!report.native_outcomes[0].matched);
    let selection = ResolvedSelection {
        vector_ids: BTreeSet::from(["selected-function".into(), "outside-native".into()]),
    };
    let report = parity::run_selected(
        &backends,
        &inputs,
        &ParityLimits::default(),
        &filament_exact::Cancel::new(),
        &selection,
    )
    .unwrap();
    assert_eq!(report.units, 4);
    assert_eq!(report.not_selected, 0);
    assert!(report.unbuildable.is_empty());
    assert_eq!(report.native_outcomes.len(), 1);
    assert!(!report.native_outcomes[0].matched);
    assert_eq!(report.exit_code(), 1);
}

#[test]
#[trace("FR-563-AC-21", "FR-563-AC-10")]
fn selected_parity_still_validates_outside_vector_identity_before_filtering() {
    let root = fixture();
    let path = root.path().join("complete-v1.json");
    let mut document: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    document["vectors"][3]["id"] = json!("outside-poison");
    std::fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
    let selection = ResolvedSelection {
        vector_ids: BTreeSet::from(["selected-function".into()]),
    };
    assert!(matches!(
        parity::run_selected(
            &[(ExecutionBackendChoice::Jit, &Interpreter, None)],
            &ParityInputs::new(root.path()),
            &ParityLimits::default(),
            &filament_exact::Cancel::new(),
            &selection
        ),
        Err(ParityRefusal::UnreadableCorpus(_))
    ));
}
