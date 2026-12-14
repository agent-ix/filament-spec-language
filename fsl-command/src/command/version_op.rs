// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-661: the `version` operation over a caller's registry.

use fsl_replay::{InventoryList, UnknownInventoryList};
use ix_trace_rs::implements;

/// The form `version` writes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum VersionFormat {
    /// The text form; the driver's default output (FSpec FR-718).
    #[default]
    Text,
    /// The `filament.build-inventory/v1` JSON document.
    Json,
}

/// A `version` request: the form, and the one list to write if any.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct VersionRequest {
    /// The output form.
    pub format: VersionFormat,
    /// The one list to write, or the full inventory when absent.
    pub kind: Option<InventoryList>,
}

/// A `version` request or run that refuses.
#[derive(Debug, thiserror::Error)]
pub enum VersionRefusal {
    /// `--kind` named none of the five lists.
    #[error(transparent)]
    UnknownList(#[from] UnknownInventoryList),
    /// `--format` named neither `text` nor `json`.
    #[error("unknown version format {0:?}; expected text or json")]
    UnknownFormat(String),
    /// The inventory document could not be written.
    #[error("the inventory could not be written: {0}")]
    Write(#[from] serde_json::Error),
}

/// The bytes `version` writes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VersionOutput {
    /// The document or text bytes.
    pub bytes: Vec<u8>,
}

impl VersionRequest {
    /// Read the `--format` and `--kind` values a caller holds as text.
    ///
    /// # Errors
    ///
    /// [`VersionRefusal::UnknownFormat`] or [`VersionRefusal::UnknownList`].
    #[implements("FR-661-AC-6", "FSpec-FR-560-AC-3")]
    #[ix_trace_rs::string_edge]
    pub fn from_wire(format: Option<&str>, kind: Option<&str>) -> Result<Self, VersionRefusal> {
        let format = match format {
            None | Some("text") => VersionFormat::Text,
            Some("json") => VersionFormat::Json,
            Some(other) => return Err(VersionRefusal::UnknownFormat(other.to_owned())),
        };
        let kind = kind.map(InventoryList::from_wire).transpose()?;
        Ok(Self { format, kind })
    }
}

/// Write the build inventory of the registry the caller passes. The
/// operation builds no registry of its own: a binary passes the set of every
/// provider it links, and FSL alone passes [`crate::linked_registry`].
///
/// # Errors
///
/// [`VersionRefusal::Write`] when the JSON document cannot be written.
#[implements("FR-661-AC-7", "FSpec-FR-560-AC-1", "FSpec-FR-560-AC-3")]
pub fn version(
    request: &VersionRequest,
    registry: &fsl_route::Registry,
) -> Result<VersionOutput, VersionRefusal> {
    let inventory = fsl_replay::build_inventory(registry);
    let selection = match request.kind {
        Some(list) => inventory.select(list),
        None => inventory.full(),
    };
    let bytes = match request.format {
        VersionFormat::Json => selection.to_bytes()?,
        VersionFormat::Text => selection.to_text().into_bytes(),
    };
    Ok(VersionOutput { bytes })
}
