// SPDX-License-Identifier: AGPL-3.0-or-later
//! Edge-owned writer for the FR-286 output document.

use ix_trace_rs::implements;
use serde::ser::SerializeStruct;
use serde::{Serialize, Serializer};

/// Encode the already assembled FR-621 analyze result at the command edge.
#[implements("FR-621-AC-5")]
pub(crate) fn settled_run_bytes(
    run: &fsl_analyze::analyze::document::SettledRun,
) -> Result<Vec<u8>, fsl_foundation::canonical_json::CanonicalJsonError> {
    fsl_foundation::canonical_json::encode(&run.document)
}

/// Encode an outcome document as canonical `filament-outcome/2` bytes.
#[implements(
    "FR-286-AC-44",
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-4",
    "FR-355-AC-5",
    "FR-963-AC-1",
    "FSpec-FR-833-AC-20",
    "FR-662-AC-1"
)]
pub fn outcome_document_bytes(
    document: &fsl_replay::OutcomeDocument,
) -> Result<Vec<u8>, fsl_foundation::canonical_json::CanonicalJsonError> {
    fsl_foundation::canonical_json::encode(&OutcomeDocumentWriter(document))
}

/// Project an outcome document to the edge's JSON value representation.
#[implements(
    "FR-286-AC-44",
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-4",
    "FR-355-AC-5",
    "FR-963-AC-1",
    "FSpec-FR-833-AC-20",
    "FR-662-AC-1"
)]
pub(crate) fn outcome_document_value(
    document: &fsl_replay::OutcomeDocument,
) -> Result<serde_json::Value, serde_json::Error> {
    serde_json::to_value(OutcomeDocumentWriter(document))
}

struct OutcomeDocumentWriter<'a>(&'a fsl_replay::OutcomeDocument);

impl Serialize for OutcomeDocumentWriter<'_> {
    #[implements(
        "FR-286-AC-44",
        "FR-355-AC-1",
        "FR-355-AC-2",
        "FR-355-AC-3",
        "FR-355-AC-4",
        "FR-355-AC-5",
        "FR-963-AC-1",
        "FSpec-FR-833-AC-20",
        "FR-662-AC-1"
    )]
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let document = self.0;
        let generated_items = document.generate_items_data();
        let requirements = document.requirement_items();
        let empty_lifecycle_members = document.empty_lifecycle_members();
        let fields = if generated_items.is_some() || empty_lifecycle_members {
            10
        } else if requirements.is_some() {
            9
        } else {
            8
        };
        let mut output = serializer.serialize_struct("OutcomeDocument", fields + 1)?;
        output.serialize_field("format", fsl_replay::OUTCOME_FORMAT)?;
        output.serialize_field("accounting_policy", "filament.value.accounting/v2")?;
        output.serialize_field("operation", &document.operation())?;
        output.serialize_field("last_stage", &document.last_stage())?;
        output.serialize_field("category", document.category().as_str())?;

        if let Some(items) = generated_items {
            output.serialize_field("items", items)?;
        } else if let Some((entries, _)) = requirements {
            output.serialize_field("items", entries)?;
        } else {
            #[cfg(feature = "filament-extraction")]
            if let Some(items) = document.filament_fence_items_data() {
                output.serialize_field("items", items)?;
            } else if let Some(items) = document.native_fence_items_data() {
                output.serialize_field("items", items)?;
            } else {
                output.serialize_field("items", document.items())?;
            }
            #[cfg(not(feature = "filament-extraction"))]
            output.serialize_field("items", document.items())?;
        }

        output.serialize_field("diagnostics", document.diagnostics())?;
        output.serialize_field("artifacts", &[(); 0])?;
        output.serialize_field("result", &document.result_data())?;
        if generated_items.is_some() {
            let (Some(registry), Some(aggregate)) = (
                document.generate_registry_data(),
                document.generate_aggregate_data(),
            ) else {
                return Err(serde::ser::Error::custom(
                    "generated outcome data is incomplete",
                ));
            };
            output.serialize_field("registry", registry)?;
            output.serialize_field("aggregate", aggregate)?;
        } else if let Some((_, registry)) = requirements {
            output.serialize_field("registry", registry)?;
        } else if empty_lifecycle_members {
            output.serialize_field("registry", &[(); 0])?;
            output.serialize_field(
                "aggregate",
                &serde_json::json!({"status": "incomplete", "gaps": []}),
            )?;
        }
        output.end()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use filament_semantic_value::catalog::{CatalogCode, Category, InternalFault};
    use fsl_analyze::analyze::AnalyzeRefusal;
    use fsl_analyze::monitor::MonitorRefusal;
    use fsl_replay::outcome::{
        GenerateArtifact, GenerateItemRecord, GenerateItemResult, GenerateOutcomeItem,
        GenerateSourceMapEntry, GenerateTarget,
    };
    use fsl_replay::{Operation, OutcomeDocument, OutcomeStage};
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
    use ix_trace_rs::trace;

    use super::outcome_document_bytes;

    /// FR-286-AC-44: the edge writer preserves the canonical outcome bytes.
    #[trace("FR-286-AC-44")]
    #[test]
    fn outcome_document_byte_format_is_pinned() {
        let document =
            OutcomeDocument::new(Operation::Check, Some(OutcomeStage::S4), Category::Success);
        let bytes = outcome_document_bytes(&document).expect("outcome document encodes");

        assert_eq!(
            bytes,
            br#"{"accounting_policy":"filament.value.accounting/v2","artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/2","items":[],"last_stage":"S4","operation":"check","result":null}"#
        );
        assert_eq!(
            bytes,
            outcome_document_bytes(&document).expect("same document encodes identically")
        );
    }

    // Successor intake is not executable on this cohort. Check its actual
    // refusal on the public writer, rather than relabelling a legacy result.
    #[trace("FR-286-AC-44")]
    #[test]
    fn route_capability_refusal_uses_the_one_accounting_format() {
        let refusal = crate::command::RunError::new(
            Operation::Analyze,
            crate::command::RunCause::AccountingRequest {
                kind: crate::command::AccountingRequestRefusal::Unsupported,
                member: "/format".to_owned(),
                reason: "the execution route is not yet available".to_owned(),
            },
            crate::Sources::default(),
        );
        let document = refusal.outcome_document();
        let bytes = outcome_document_bytes(&document).unwrap();
        let json: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(json["format"], "filament-outcome/2");
        assert_eq!(json["accounting_policy"], "filament.value.accounting/v2");
        assert_eq!(
            json["diagnostics"][0]["cause"],
            "unsupported-requested-capability"
        );
        assert!(json["result"].is_null());
    }

    /// FR-286-AC-44: generated items, artifact bytes, registry and aggregate
    /// remain part of the canonical edge document.
    #[trace("FR-286-AC-44")]
    #[test]
    fn generated_outcome_bytes_are_pinned() {
        let item = GenerateOutcomeItem::new(
            0,
            GenerateTarget::ProofHarness,
            true,
            GenerateItemResult::Generated,
            GenerateItemRecord::Backend {
                backend: "kani".to_owned(),
            },
            Vec::new(),
            vec![GenerateArtifact::new(
                0,
                "proof-harness".to_owned(),
                "Counter::step".to_owned(),
                b"fn harness() {}".to_vec(),
                vec![GenerateSourceMapEntry::new(
                    "test/input/Counter/step".to_owned(),
                    "declaration:0".to_owned(),
                    0,
                    15,
                )],
            )],
        );
        let document = OutcomeDocument::from_generate(vec![item], Vec::new());

        assert_eq!(
            outcome_document_bytes(&document).expect("generated outcome encodes"),
            br#"{"aggregate":{"gaps":[],"status":"complete"},"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/2","items":[{"artifacts":[{"bytes":"Zm4gaGFybmVzcygpIHt9","identity":"Counter::step","kind":"proof-harness","request_index":0,"source_map":[{"end":15,"node":"test/input/Counter/step","occurrence":"declaration:0","start":0}]}],"category":"success","diagnostics":[],"record":{"backend":"kani","settled_by":"backend"},"request_index":0,"required":true,"result":"generated","target":"proof-harness"}],"last_stage":"S5","operation":"generate","registry":[],"result":null}"#
        );
    }

    /// FR-963: requirement entries and their selected registry keep the
    /// existing canonical wire shape.
    #[trace("FR-963-AC-1")]
    #[test]
    fn requirements_outcome_bytes_are_pinned() {
        let document = OutcomeDocument::new(Operation::Execute, None, Category::Success)
            .with_requirement_items(
                Category::Success,
                vec![serde_json::json!({"request_index": 0})],
                serde_json::json!({"backend": "native"}),
            );

        assert_eq!(
            outcome_document_bytes(&document).expect("requirements outcome encodes"),
            br#"{"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/2","items":[{"request_index":0}],"last_stage":null,"operation":"execute","registry":{"backend":"native"},"result":null}"#
        );
    }

    /// FSpec FR-833: empty lifecycle aggregate and registry are written even
    /// when the document has no items.
    #[trace("FSpec-FR-833-AC-20")]
    #[test]
    fn empty_lifecycle_members_bytes_are_pinned() {
        let document = OutcomeDocument::new(Operation::Prove, None, Category::Success)
            .with_empty_lifecycle_members();

        assert_eq!(
            outcome_document_bytes(&document).expect("empty lifecycle outcome encodes"),
            br#"{"aggregate":{"gaps":[],"status":"incomplete"},"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/2","items":[],"last_stage":null,"operation":"prove","registry":[],"result":null}"#
        );
    }

    /// FR-355: Filament fence items remain under the outcome's `items` member.
    #[cfg(feature = "filament-extraction")]
    #[trace("FR-355-AC-1")]
    #[test]
    fn filament_fence_items_bytes_are_pinned() {
        let document = OutcomeDocument::from_filament_fences(&fsl_replay::spine::FenceReport {
            fences: vec![fsl_replay::spine::FenceResult {
                request_index: 0,
                result: "checked",
                path: "src/example.fsl".to_owned(),
                clause: "Invariant".to_owned(),
                first_line: 3,
                category: Category::Success,
                diagnostics: Vec::new(),
            }],
        });

        assert_eq!(
            outcome_document_bytes(&document).expect("fence outcome encodes"),
            br#"{"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/2","items":[{"category":"success","clause":"Invariant","diagnostics":[],"first_line":3,"path":"src/example.fsl","request_index":0,"result":"checked"}],"last_stage":"S3","operation":"check_fences","result":null}"#
        );
    }

    /// FR-662: native fence reports use their dedicated serialized item shape.
    #[trace("FR-662-AC-1")]
    #[test]
    fn native_fence_items_bytes_are_pinned() {
        let source = fsl_foundation::SourceIdentity::new("test", "doc");
        let document = OutcomeDocument::from_native_fences(&fsl_replay::spine::NativeFenceReport {
            fences: vec![fsl_replay::spine::NativeFenceResult {
                document: source.clone(),
                path: "src/example.md".to_owned(),
                clause: Some("Invariant".to_owned()),
                body: fsl_foundation::SourceIdentity::new("test", "body"),
                first_line: 3,
                category: Category::Success,
                diagnostics: Vec::new(),
                actual: None,
            }],
        });

        assert_eq!(
            outcome_document_bytes(&document).expect("native fence outcome encodes"),
            br#"{"artifacts":[],"category":"success","diagnostics":[],"format":"filament-outcome/2","items":[{"category":"success","diagnostics":[],"first_line":3,"unit":{"body":{"authority":"test","identity":"body"},"clause":"Invariant","document":{"authority":"test","identity":"doc"},"path":"src/example.md"}}],"last_stage":"S4","operation":"check","result":null}"#
        );
    }

    /// FR-283-AC-3: the exact bytes of the whole-request document of each
    /// admission refusal arm.
    #[trace("FR-283-AC-3")]
    #[test]
    fn a_monitor_admission_refusal_document_has_these_exact_bytes() {
        let record = || {
            AdmissionFailure::Refused(Box::new(AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "invalid-value"),
                fields: BTreeMap::from([("member", "trace".to_owned())]),
                path: Vec::new(),
                kernel: None,
            }))
        };
        let bytes = |refusal: MonitorRefusal| {
            String::from_utf8(outcome_document_bytes(&refusal.document()).expect("encodes"))
                .expect("UTF-8")
        };
        assert_eq!(
            bytes(MonitorRefusal::Admission {
                position: 3,
                failure: Box::new(record()),
            }),
            r#"{"artifacts":[],"category":"refusal","diagnostics":[{"cause":"invalid-value","code":"invalid_runtime_input","details":{"member":"trace"},"locus":null,"message":"trace position 3: admission refused: invalid_runtime_input/invalid-value (member=trace)"}],"format":"filament-outcome/2","items":[],"last_stage":"S6a","operation":"monitor","result":null}"#
        );
        assert_eq!(
            bytes(MonitorRefusal::ClauseRefused {
                clause: "c".to_owned(),
                failure: Box::new(AdmissionFailure::Fault(InternalFault::new(
                    "test",
                    "a-broken-invariant"
                ))),
            }),
            r#"{"artifacts":[],"category":"internal-failure","diagnostics":[{"cause":"established-invariant-broken","code":"runtime_invariant","details":null,"locus":null,"message":"clause `c`: internal fault in admission: test: a-broken-invariant"}],"format":"filament-outcome/2","items":[],"last_stage":"S6a","operation":"monitor","result":null}"#
        );
        assert_eq!(
            bytes(MonitorRefusal::State {
                failure: Box::new(AdmissionFailure::Refused(Box::new(AdmissionRecord {
                    catalog: CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    fields: BTreeMap::new(),
                    path: Vec::new(),
                    kernel: None,
                }))),
            }),
            r#"{"artifacts":[],"category":"refusal","diagnostics":[{"cause":"invalid-value","code":"invalid_runtime_input","details":null,"locus":null,"message":"the checkpoint does not fit the package and request"}],"format":"filament-outcome/2","items":[],"last_stage":"S6a","operation":"monitor","result":null}"#
        );
    }

    /// FR-286-AC-43: the exact bytes of the two whole-request refusals that
    /// carry an admission failure, and of an incomplete one.
    #[trace("FR-286-AC-43")]
    #[test]
    fn an_analyze_admission_refusal_document_has_these_exact_bytes() {
        let failure = || {
            AdmissionFailure::Refused(Box::new(AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "invalid-value"),
                fields: BTreeMap::from([("member", "items".to_owned())]),
                path: Vec::new(),
                kernel: None,
            }))
        };
        let bytes = |refusal: AnalyzeRefusal| {
            String::from_utf8(outcome_document_bytes(&refusal.document()).expect("encodes"))
                .expect("UTF-8")
        };
        assert_eq!(
            bytes(AnalyzeRefusal::Document(failure())),
            r#"{"aggregate":{"gaps":[],"status":"incomplete"},"artifacts":[],"category":"refusal","diagnostics":[{"cause":"invalid-value","code":"invalid_runtime_input","details":{"member":"items"},"locus":null,"message":"admission refused: invalid_runtime_input/invalid-value"}],"format":"filament-outcome/2","items":[],"last_stage":null,"operation":"analyze","registry":[],"result":null}"#
        );
        assert_eq!(
            bytes(AnalyzeRefusal::Binding(failure())),
            r#"{"aggregate":{"gaps":[],"status":"incomplete"},"artifacts":[],"category":"refusal","diagnostics":[{"cause":"invalid-value","code":"invalid_runtime_input","details":{"member":"items"},"locus":null,"message":"admission refused: invalid_runtime_input/invalid-value"}],"format":"filament-outcome/2","items":[],"last_stage":"S4","operation":"analyze","registry":[],"result":null}"#
        );
        let exhausted = AdmissionFailure::Incomplete(Box::new(AdmissionRecord {
            catalog: CatalogCode::new("resource_exhausted", "allocation-failed"),
            fields: BTreeMap::new(),
            path: Vec::new(),
            kernel: None,
        }));
        assert_eq!(
            bytes(AnalyzeRefusal::Document(exhausted)),
            r#"{"aggregate":{"gaps":[],"status":"incomplete"},"artifacts":[],"category":"incomplete","diagnostics":[{"cause":"allocation-failed","code":"resource_exhausted","details":null,"locus":null,"message":"admission incomplete: resource_exhausted/allocation-failed"}],"format":"filament-outcome/2","items":[],"last_stage":null,"operation":"analyze","registry":[],"result":null}"#
        );
    }
}
