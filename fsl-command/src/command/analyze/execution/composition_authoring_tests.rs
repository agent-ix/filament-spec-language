// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native-context structural-key authoring, without settlement output.

use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::provider::ProviderOptions;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::Package;
use crate::command::{self, CommandLimits, RunLimits};

struct NativeOnly;

impl Negotiate for NativeOnly {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::Disposition,
        Option<fsl_analyze::analyze::Diagnostic>,
    ) {
        if item.kind != fsl_semantics::check::Capability::TemporalSatisfaction {
            return (fsl_route::routing::Disposition::InvalidRequest, None);
        }
        let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
            panic!("native component has a candidate");
        };
        let [candidate] = set.candidates() else {
            panic!("native component has one candidate");
        };
        assert_eq!(
            candidate.id().as_str(),
            fsl_analyze::model_check::manifest::BACKEND_ID
        );
        (
            fsl_route::routing::Disposition::Supported(candidate.clone()),
            None,
        )
    }
}

#[test]
#[trace(
    "FSpec-FR-492-AC-18",
    "FSpec-FR-520-AC-18",
    "FR-621-AC-39",
    "FSpec-FR-331-AC-11",
    "FSpec-FR-331-AC-89",
    "FSpec-FR-491-AC-11"
)]
fn original_composition_context_authors_structural_keys_without_settlement() {
    let directory = tempfile::tempdir().unwrap();
    let prefix = "proposals/conformance-corpus-v1/drafts/protocol-residuals/inputs/";
    for (path, bytes) in filament_specification::published_files(prefix) {
        let name = path.strip_prefix(prefix).unwrap();
        if name.starts_with("composition-") {
            std::fs::write(directory.path().join(name), bytes).unwrap();
        }
    }
    command::with_analyze_execution(
        &directory.path().join("composition-context-analyze.json"),
        RunLimits::default(), &CommandLimits::analyze(), &NativeOnly, Vec::new(),
        &ProviderOptions::default(), &fsl_replay::Cancel::new(), |execution| {
            let meaning = execution.canonical_request(16_777_216).expect("explicit root plus actual derived echoes has canonical meaning");
            assert!(!meaning.is_empty());
            assert!(execution.selection().requests().len() > 1, "actual resolver emitted component requests");
            let declaration = match &execution.inputs.package {
                Package::Source(package) => execution.admitted.source_composition_for_authoring(0, package),
                Package::Admitted(_, _, _, package) => execution.admitted.admitted_composition_for_authoring(0, package),
            }.expect("same original owner and spent-ledger factory used by settlement");
            let keys = declaration.slots().iter().map(|slot| slot.key.to_wire()).collect::<Result<Vec<_>, _>>().unwrap();
            assert_eq!(keys.len(), 3);
            assert_eq!(keys[0]["component_package"], "test/part-a");
            assert_eq!(keys[1]["component_package"], "test/part-b");
            assert_eq!(keys[0]["assumptions"], json!([]));
            assert_eq!(keys[1]["assumptions"], json!([0]));
            for key in &keys[..2] {
                assert_eq!(key["temporal"]["subject"]["initial_states"].as_array().unwrap().len(), 1);
                assert_eq!(key["temporal"]["subject"]["universes"].as_array().unwrap().len(), 1);
                assert!(key["temporal"]["subject"].get("identity").is_none());
                assert!(key["temporal"]["subject"].get("assumptions").is_none());
            }
            for request in execution.selection().requests() {
                let index = request["request_index"].as_u64().and_then(|index| usize::try_from(index).ok()).unwrap();
                assert_eq!(execution.selection().required(fsl_foundation::RequestIndex::new(index)), Some(true));
                if index == 0 {
                    assert_eq!(request["kind"], "composition");
                    assert_eq!(request["extent"], json!({
                        "classification":"unbounded", "domains":[], "finite_bound_available":false,
                    }));
                }
                if matches!(index, 1 | 2) {
                    assert_eq!(request["extent"]["classification"], "unbounded");
                    assert_eq!(request["extent"]["finite_bound_available"], false);
                    let domains = request["extent"]["domains"].as_array().expect("original requirement domains survive native echo");
                    assert_eq!(domains.len(), 1);
                    assert_eq!(domains[0]["kind"], "infinite-trace");
                    assert_eq!(domains[0]["domain"]["type"], "node");
                    assert_eq!(domains[0]["domain"]["node"], request["claim"]["node"]);
                    assert_eq!(domains[0]["domain"]["path"], json!([]));
                }
            }
            let authored: Value = json!({
                "package": declaration.package(), "item": {"role": declaration.role().as_str(), "node": fsl_foundation::node_wire::node_key_to_json(declaration.node()).unwrap()},
                "slots": keys, "requests": execution.selection().requests(),
            });
            println!("QSL4273_ORIGINAL_CONTEXT={authored}");
        },
    ).expect("actual original native admission");
}
