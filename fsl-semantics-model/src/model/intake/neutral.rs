// SPDX-License-Identifier: AGPL-3.0-or-later
//! Neutral byte admission before canonical tree conversion.

use super::{number_lexeme_inexactness, ModelPackageDocument};
use crate::model::normalize::{ModelRefusal, ModelRefusalCause};
use crate::model::refusal::{Inexact, IntakeLimit};
use filament_canonical::{Node, ReadError};
use fsl_foundation::diagnostic::JsonPointer;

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
    let mut pending = vec![(JsonPointer::root(), document.root())];
    while let Some((pointer, node)) = pending.pop() {
        match node.node() {
            Node::Number(number) => {
                if let Some(kind) = number_lexeme_inexactness(number.text()) {
                    return Err(inexact(pointer, kind, number.text()));
                }
            }
            Node::Array(items) => {
                let children = items.enumerate().collect::<Vec<_>>();
                pending.extend(
                    children
                        .into_iter()
                        .rev()
                        .map(|(index, child)| (pointer.clone().key(&index.to_string()), child)),
                );
            }
            Node::Object(members) => {
                let children = members.collect::<Vec<_>>();
                pending.extend(
                    children
                        .into_iter()
                        .rev()
                        .map(|(name, child)| (pointer.clone().key(name), child)),
                );
            }
            Node::Null | Node::Bool(_) | Node::String(_) => {}
        }
    }
    let canonical =
        filament_canonical::to_vec(&document.root(), filament_canonical::Limits::new(bound))
            .map_err(|error| malformed(error.to_string()))?;
    let tree = fsl_foundation::unique_json::read(&canonical)
        .map_err(|error| malformed(error.to_string()))?;
    Ok(ModelPackageDocument::from_value(tree.into_inner()))
}
