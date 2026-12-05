// SPDX-License-Identifier: AGPL-3.0-or-later
//! Outer adapter from FCD package documents to FSL's FCD-free model input.

use std::sync::Arc;

pub use agent_ix_extraction_frontend::ArtifactInput;
use fsl_forms::cst::ParserContext;
pub use fsl_foundation::IntakeLimits;
pub use fsl_semantics::model::intake::{ModelPackageDocument, ModelPackageInput};
pub use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
use ix_trace_rs::implements;

mod inventory;
mod model_unit;
pub use inventory::{
    package_input_from_inventory, InventoryArtifact, InventoryPackage, InventoryPackageFailure,
};
pub use model_unit::{
    compile_model_unit, compile_model_unit_with_causes, is_model_unit_source,
    package_input_from_sources, CompiledModelUnit,
};

/// Reads Semantic IR documents or compiles model units into FSL's neutral input.
///
/// FCD parsing and semantic validation happen at this outer boundary. The
/// returned documents contain only serde values; FSL still performs its own
/// selection and reader checks.
#[implements("NFR-141-AC-10", "NFR-141-AC-5", "NFR-141-AC-30")]
pub fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<ModelPackageInput, ModelRefusal> {
    let mut input = ModelPackageInput::new();
    let context = ParserContext::new();
    for bytes in documents {
        if model_unit::looks_like_model_unit(&context, bytes) {
            let compiled = model_unit::compile_model_unit_bytes(&context, bytes)?;
            insert_compiled_document(&mut input, compiled)?;
        } else {
            insert_document(&mut input, bytes)?;
        }
    }
    Ok(input)
}

/// Reads the domain-package documents from a replay provision, leaving state
/// snapshot documents for the observation reader.
pub fn package_input_from_documents<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<ModelPackageInput, ModelRefusal> {
    package_input(
        documents
            .into_iter()
            .filter(|bytes| fsl_semantics::model::observation::document_reference(bytes).is_none()),
    )
}

/// Parses, validates, and converts one FCD-backed package document into the
/// neutral document consumed by FSL semantics.
#[implements("FR-260-AC-2", "FR-506-AC-2")]
pub fn parse_document(
    bytes: &[u8],
    limits: IntakeLimits,
) -> Result<ModelPackageDocument, ModelRefusal> {
    let actual = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if actual > limits.input_bytes {
        return Err(ModelRefusal {
            code: fsl_foundation::Code::ResourceExhausted,
            cause: ModelRefusalCause::IntakeLimitExceeded {
                limit: fsl_semantics::model::normalize::IntakeLimit::InputBytes,
                bound: limits.input_bytes,
                actual,
            },
            detail: format!(
                "package document is {actual} bytes; limit is {}",
                limits.input_bytes
            ),
        });
    }
    let value = parse_and_validate(bytes)?;
    let document = ModelPackageDocument::from_value(value);
    document.check_collection_maxima(limits.sequence_maximum)?;
    Ok(document)
}

/// Reads shared input buffers without copying them before parsing or compilation.
#[implements("NFR-141-AC-5", "NFR-141-AC-10", "NFR-141-AC-30")]
pub fn package_input_shared(
    documents: impl IntoIterator<Item = Arc<Vec<u8>>>,
) -> Result<ModelPackageInput, ModelRefusal> {
    let mut input = ModelPackageInput::new();
    let context = ParserContext::new();
    for bytes in documents {
        if model_unit::looks_like_model_unit(&context, bytes.as_slice()) {
            let compiled = model_unit::compile_model_unit_bytes(&context, bytes.as_slice())?;
            insert_compiled_document(&mut input, compiled)?;
        } else {
            insert_document(&mut input, bytes.as_slice())?;
        }
    }
    Ok(input)
}

fn insert_compiled_document(
    input: &mut ModelPackageInput,
    compiled: CompiledModelUnit,
) -> Result<(), ModelRefusal> {
    let document = parse_document(
        compiled.bytes(),
        IntakeLimits {
            input_bytes: u64::MAX,
            sequence_maximum: u32::MAX,
        },
    )?;
    input
        .insert(
            compiled.identity().to_owned(),
            document,
            compiled.bytes().len() as u64,
        )
        .map_err(|_| ModelRefusal {
            code: fsl_foundation::Code::InvalidPackage,
            cause: ModelRefusalCause::ConflictingPackage {
                identity: compiled.identity().to_owned(),
            },
            detail: format!(
                "two supplied domain packages declare identity {:?}; one domain package is supplied per identity",
                compiled.identity()
            ),
        })
}

fn insert_document(input: &mut ModelPackageInput, bytes: &[u8]) -> Result<(), ModelRefusal> {
    let document = parse_document(
        bytes,
        IntakeLimits {
            input_bytes: u64::MAX,
            sequence_maximum: u32::MAX,
        },
    )?;
    let identity = document
        .tree()
        .get("package")
        .and_then(|package| package.get("identity"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| refusal("package document has no package.identity"))?
        .to_owned();
    input
        .insert(identity.clone(), document, bytes.len() as u64)
        .map_err(|_| ModelRefusal {
            code: fsl_foundation::Code::InvalidPackage,
            cause: ModelRefusalCause::ConflictingPackage {
                identity: identity.clone(),
            },
            detail: format!("two supplied domain packages declare identity {identity:?}"),
        })
}

fn refusal(detail: impl Into<String>) -> ModelRefusal {
    ModelRefusal {
        code: fsl_foundation::Code::InvalidModelBinding,
        cause: ModelRefusalCause::MalformedDeclaration,
        detail: detail.into(),
    }
}

#[implements("FR-260-AC-2")]
fn parse_and_validate(bytes: &[u8]) -> Result<serde_json::Value, ModelRefusal> {
    let text = std::str::from_utf8(bytes).map_err(|error| refusal(error.to_string()))?;
    let parsed = agent_ix_semantic_ir::json::parse_rejecting_duplicates_with(
        text,
        agent_ix_semantic_ir::json::ReadLimits {
            max_bytes: bytes.len(),
            max_depth: None,
        },
    )
    .map_err(|error| {
        refusal(format!(
            "package document is malformed JSON at byte {}: {}",
            error.offset, error.message
        ))
    })?;
    let envelope = agent_ix_semantic_ir::json::Json::Object(vec![("ir".to_owned(), parsed)]);
    if let Some(diagnostic) = agent_ix_semantic_ir::decide(&envelope)
        .diagnostics
        .into_iter()
        .find(|diagnostic| diagnostic.severity == agent_ix_semantic_ir::diag::Severity::Error)
    {
        return Err(refusal(format!(
            "FCD validation refused package: {diagnostic:?}"
        )));
    }
    let agent_ix_semantic_ir::json::Json::Object(members) = &envelope else {
        unreachable!("the validation envelope is an object")
    };
    let ir = members
        .iter()
        .find_map(|(key, value)| (key == "ir").then_some(value))
        .expect("the validation envelope contains ir");
    value_from_json(ir).map_err(|error| refusal(error))
}

fn value_from_json(root: &agent_ix_semantic_ir::json::Json) -> Result<serde_json::Value, String> {
    use agent_ix_semantic_ir::json::Json;

    enum Work<'a> {
        Visit(&'a Json),
        Array(usize),
        Object(&'a [(String, Json)]),
    }
    let mut work = vec![Work::Visit(root)];
    let mut values = Vec::<serde_json::Value>::new();
    while let Some(item) = work.pop() {
        match item {
            Work::Visit(Json::Null) => values.push(serde_json::Value::Null),
            Work::Visit(Json::Bool(value)) => values.push(serde_json::Value::Bool(*value)),
            Work::Visit(Json::Str(value)) => values.push(serde_json::Value::String(value.clone())),
            Work::Visit(Json::Number(lexeme)) => {
                let number = lexeme.parse::<serde_json::Number>().ok();
                let Some(number) = number else {
                    return Err(format!(
                        "package number {lexeme} has no serde_json representation"
                    ));
                };
                values.push(serde_json::Value::Number(number));
            }
            Work::Visit(Json::Array(items)) => {
                work.push(Work::Array(items.len()));
                work.extend(items.iter().rev().map(Work::Visit));
            }
            Work::Visit(Json::Object(members)) => {
                work.push(Work::Object(members));
                work.extend(members.iter().rev().map(|(_, value)| Work::Visit(value)));
            }
            Work::Array(length) => {
                let children = values.split_off(values.len() - length);
                values.push(serde_json::Value::Array(children));
            }
            Work::Object(members) => {
                let children = values.split_off(values.len() - members.len());
                let mut object = serde_json::Map::new();
                for ((key, _), value) in members.iter().zip(children) {
                    object.insert(key.clone(), value);
                }
                values.push(serde_json::Value::Object(object));
            }
        }
    }
    values
        .pop()
        .ok_or_else(|| "package document has no root value".to_owned())
}

#[cfg(test)]
mod conversion_tests {
    use super::value_from_json;
    use ix_trace_rs::trace;

    fn parsed(text: &str) -> agent_ix_semantic_ir::json::Json {
        agent_ix_semantic_ir::json::parse_rejecting_duplicates_with(
            text,
            agent_ix_semantic_ir::json::ReadLimits {
                max_bytes: text.len(),
                max_depth: None,
            },
        )
        .expect("the fixture is valid JSON")
    }

    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn adapter_converts_a_hundred_thousand_deep_reader_tree_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 100_000;
                let text = format!("{}null{}", "[".repeat(depth), "]".repeat(depth));
                let reader_tree = parsed(&text);
                let value = value_from_json(&reader_tree).expect("the value converts");
                let mut nested = &value;
                for _ in 0..depth {
                    nested = nested
                        .as_array()
                        .and_then(|items| items.first())
                        .expect("the nested array is present at each level");
                }
                assert_eq!(nested, &serde_json::Value::Null);
                filament_canonical::drop_value(value);
            })
            .expect("the test thread starts")
            .join()
            .expect("the adapter conversion does not overflow the stack");
    }

    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn shallow_reader_tree_preserves_serde_value_semantics() {
        let text = r#"{"a":[1,2.50,"x\\n",null,true,[],{}],"b":{"c":[[false]]},"z":0}"#;
        let expected = serde_json::from_str::<serde_json::Value>(text).unwrap();
        assert_eq!(value_from_json(&parsed(text)).unwrap(), expected);
    }
}
