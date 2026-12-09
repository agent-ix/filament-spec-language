// SPDX-License-Identifier: AGPL-3.0-or-later
//! Specialized native requests are deliberately outside function-entry parity.

use super::{corpus_only, inc_corpus};
use fsl_qualification::conformance_support::filament_eval::ExecutionBackendChoice;
use fsl_qualification::conformance_support::filament_exact::Cancel;
use fsl_qualification::conformance_support::fsl_eval::execution::Interpreter;
use fsl_qualification::{run_parity, BackendEntry, ParityLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[test]
#[trace("FR-350-AC-42", "FR-567-AC-15")]
fn three_genuine_specialized_packets_are_not_selected_beside_a_real_function() {
    let corpus = inc_corpus();
    let path = corpus.path().join("complete-v1.json");
    let mut document: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let vectors = document["vectors"].as_array_mut().unwrap();
    vectors.truncate(1);
    for number in ["014", "017", "019"] {
        let request = format!("run-{number}-positive-run.json");
        let mut names = vec![format!("run-{number}.native"), request.clone()];
        if number != "019" {
            names.extend([
                format!("run-{number}-model.json"),
                format!("run-{number}-start.json"),
            ]);
        }
        let mut files = Vec::new();
        for name in names {
            let bytes = fsl_qualification::specialized_test_assets::file(&name).expect(
                "the tracked packet supplies the complete genuine independent native input",
            );
            std::fs::write(corpus.path().join(&name), bytes).unwrap();
            let kind = if name.ends_with(".native") {
                "source"
            } else if name.ends_with("-model.json") {
                "model"
            } else {
                "input"
            };
            files.push(json!({"kind":kind,"path":name}));
        }
        vectors.push(json!({
            "id":format!("specialized-{number}"),
            "applicability":{"consumer_types":["runtime"]},
            "subject":{"consumer_type":"runtime","operation":"run"},
            "input":{"files":files},
            "expected":{"disposition":"value","value":null}
        }));
    }
    std::fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
    let interpreter = Interpreter;
    let backends: [BackendEntry<'_>; 1] = [(ExecutionBackendChoice::Jit, &interpreter, None)];
    let report = run_parity(
        &backends,
        &corpus_only(corpus.path()),
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(report.units, 1);
    assert_eq!(report.not_selected, 3);
    assert_eq!(report.backends[0].compared, 1);
    assert_eq!(report.backends[0].total_findings, 0);
    assert!(report.unbuildable.is_empty());
    assert_eq!(report.exit_code(), 0);
}
