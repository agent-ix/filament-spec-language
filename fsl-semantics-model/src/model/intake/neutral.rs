// SPDX-License-Identifier: AGPL-3.0-or-later
//! Neutral byte admission before canonical tree conversion.

use super::super::ModelPackageDocument;
use super::number_lexeme_inexactness;
use crate::model::normalize::{ModelRefusal, ModelRefusalCause};
use crate::model::refusal::{Inexact, IntakeLimit};
use filament_canonical::{Node, ReadError};
use fsl_foundation::diagnostic::JsonPointer;
use ix_trace_rs::implements;

fn malformed(detail: impl Into<String>) -> ModelRefusal {
    ModelRefusal {
        code: fsl_foundation::Code::InvalidModelBinding,
        cause: ModelRefusalCause::MalformedDeclaration,
        detail: detail.into(),
    }
}

fn inexact(pointer: JsonPointer, kind: Inexact, lexeme: &str) -> ModelRefusal {
    ModelRefusal {
        code: fsl_foundation::Code::NoncanonicalWire,
        detail: format!(
            "package document number {lexeme} at {:?} has no exact RFC 8785 spelling",
            pointer.as_str()
        ),
        cause: ModelRefusalCause::NoncanonicalNumber {
            inexact: kind,
            document_pointer: pointer,
        },
    }
}

/// Read duplicate-free neutral JSON while preserving exact source-number admission.
/// No domain schema or semantic selection is performed here.
///
/// # Errors
/// Original typed number, allocation, byte-reader or malformed-document refusal.
#[implements("FR-056-AC-13", "FR-056-AC-14")]
pub fn parse_neutral_document(bytes: &[u8]) -> Result<ModelPackageDocument, ModelRefusal> {
    let bound = u64::try_from(bytes.len()).map_err(|error| malformed(error.to_string()))?;
    // The native reader retains source member order and original lexemes. Its
    // out-of-range double refusal precedes every finite inexact-number refusal.
    let document = filament_canonical::read(bytes, bound).map_err(|error| match error {
        ReadError::NumberOutOfRange {
            pointer, lexeme, ..
        } => match pointer.parse() {
            Ok(pointer) => inexact(
                pointer,
                number_lexeme_inexactness(&lexeme).unwrap_or(Inexact::Number),
                &lexeme,
            ),
            Err(_) => malformed(format!(
                "package number has an invalid reader pointer: {pointer}"
            )),
        },
        ReadError::Allocation { requested } => ModelRefusal {
            code: fsl_foundation::Code::ResourceExhausted,
            cause: ModelRefusalCause::AllocationFailed { requested },
            detail: format!("package document read could not allocate {requested} bytes"),
        },
        ReadError::Limit(limit) => ModelRefusal {
            code: fsl_foundation::Code::ResourceExhausted,
            cause: ModelRefusalCause::IntakeLimitExceeded {
                limit: IntakeLimit::InputBytes,
                bound,
                actual: limit.required,
            },
            detail: "package document read exceeded its input byte bound".to_owned(),
        },
        other => malformed(format!("package document could not be read: {other}")),
    })?;
    enum Step<'a> {
        Member(&'a str),
        Element(usize),
    }
    enum Task<'a> {
        Read(filament_canonical::NodeRef<'a>, Option<Step<'a>>),
        Leave,
    }
    let mut path = Vec::new();
    let mut pending = vec![Task::Read(document.root(), None)];
    while let Some(task) = pending.pop() {
        let (node, step) = match task {
            Task::Leave => {
                path.pop();
                continue;
            }
            Task::Read(node, step) => (node, step),
        };
        if let Some(step) = step {
            path.push(step);
            pending.push(Task::Leave);
        }
        match node.node() {
            Node::Number(number) => {
                if let Some(kind) = number_lexeme_inexactness(number.text()) {
                    let pointer =
                        path.iter()
                            .fold(JsonPointer::root(), |pointer, step| match step {
                                Step::Member(name) => pointer.key(name),
                                Step::Element(index) => pointer.key(&index.to_string()),
                            });
                    return Err(inexact(pointer, kind, number.text()));
                }
            }
            Node::Array(items) => {
                let children = items.enumerate().collect::<Vec<_>>();
                pending.extend(
                    children
                        .into_iter()
                        .rev()
                        .map(|(index, child)| Task::Read(child, Some(Step::Element(index)))),
                );
            }
            Node::Object(members) => {
                let children = members.collect::<Vec<_>>();
                pending.extend(
                    children
                        .into_iter()
                        .rev()
                        .map(|(name, child)| Task::Read(child, Some(Step::Member(name)))),
                );
            }
            Node::Null | Node::Bool(_) | Node::String(_) => {}
        }
    }
    // Canonical spelling can grow (for example 1e15). This is the original
    // neutral conversion, not semantic schema admission or a new byte grant.
    let canonical =
        filament_canonical::to_vec(&document.root(), filament_canonical::Limits::new(u64::MAX))
            .map_err(|error| malformed(error.to_string()))?;
    let tree = fsl_foundation::unique_json::read(&canonical)
        .map_err(|error| malformed(error.to_string()))?;
    Ok(ModelPackageDocument::from_value(tree.into_inner()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn pointer(bytes: &[u8]) -> (Inexact, String) {
        let error = parse_neutral_document(bytes).unwrap_err();
        match error.cause {
            ModelRefusalCause::NoncanonicalNumber {
                inexact,
                document_pointer,
            } => (inexact, document_pointer.as_str().to_owned()),
            other => panic!("original typed number refusal required: {other:?}"),
        }
    }

    #[trace("FR-056-AC-13", "FR-056-AC-14", "FR-121-AC-41")]
    #[test]
    fn neutral_numbers_keep_source_order_escaped_paths_and_out_of_range_precedence() {
        assert_eq!(
            pointer(br#"{"b":9007199254740993,"a":[9007199254740993]}"#).1,
            "/b"
        );
        assert_eq!(pointer(br#"{"a/b":[{"c~d":1e20}]}"#).1, "/a~1b/0/c~0d");
        assert_eq!(
            pointer(br#"{"b":0.1000000000000000000001}"#),
            (Inexact::Number, "/b".to_owned())
        );
        assert_eq!(pointer(br#"{"b":9007199254740993,"a":[1e400]}"#).1, "/a/0");
    }

    #[trace("FR-056-AC-13", "FR-056-AC-14", "FR-121-AC-41")]
    #[test]
    fn neutral_exact_controls_retain_canonical_values_without_semantic_admission() {
        let document = parse_neutral_document(
            br#"{"a":[9007199254740992,0.1,0.5,1e15],"package":{"identity":"bad identity"}}"#,
        )
        .unwrap();
        assert_eq!(document.tree()["a"][0], 9007199254740992_u64);
        assert_eq!(document.tree()["a"][3], 1000000000000000_u64);
        assert!(parse_neutral_document(br#"{"a":1,"a":1}"#).is_err());
    }
}
