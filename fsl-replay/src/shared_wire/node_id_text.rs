// SPDX-License-Identifier: AGPL-3.0-or-later
//! The canonical string of a checked node id (ADR-036 PA-24) and its strict
//! reader.

use filament_contract_model::CheckedNodeId;

/// Why a string is no canonical node-id text.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum NodeTextError {
    /// The id does not encode.
    #[error("a node id does not encode: {0}")]
    Encoding(String),
    /// The text does not read as a checked node id.
    #[error("the text does not read as a checked node id")]
    NotANodeId,
    /// The text reads as a node id but is not its canonical encoding.
    #[error("the text is not the canonical encoding of the node id it reads as")]
    NotCanonical,
}

/// The canonical string of a checked node id (ADR-036 PA-24): the RFC 8785
/// text of its `CheckedNodeId` V2 wire object, `filament_canonical::to_vec`.
///
/// # Errors
///
/// [`NodeTextError::Encoding`] when the id does not encode.
pub fn node_text(id: &CheckedNodeId) -> Result<String, NodeTextError> {
    let bytes = filament_canonical::to_vec(id, filament_canonical::Limits::new(u64::MAX))
        .map_err(|error| NodeTextError::Encoding(error.to_string()))?;
    String::from_utf8(bytes).map_err(|error| NodeTextError::Encoding(error.to_string()))
}

/// The checked node id a canonical string names.
///
/// # Errors
///
/// [`NodeTextError::NotANodeId`] when the text does not read as a node id,
/// [`NodeTextError::NotCanonical`] when re-encoding the id does not give the
/// same bytes.
pub fn read_node_text(text: &str) -> Result<CheckedNodeId, NodeTextError> {
    let id: CheckedNodeId = serde_json::from_str(text).map_err(|_| NodeTextError::NotANodeId)?;
    if node_text(&id)? == text {
        Ok(id)
    } else {
        Err(NodeTextError::NotCanonical)
    }
}
