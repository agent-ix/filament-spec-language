// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a refused or incomplete call records (FR-100, FR-277): the data the
//! spine's `run` returns and the outcome document reads.

use std::collections::BTreeMap;

use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::stop_record::StopRecord;

/// A refusal's [`Locus::Region`](fsl_foundation::diagnostic::Locus::Region),
/// resolved to the path of the source it points into and its span rendered
/// over that source's bytes (FR-096, FR-100).
#[derive(Clone, Debug)]
pub struct CallLocus {
    /// Authored path of the source containing the region (FR-100's wire).
    pub file: String,
    /// The region's span, rendered over that source.
    pub span: fsl_foundation::LocatedSpan,
}

/// FR-100's `refused` outcome, one variant per refusal-table row (ADR-013
/// O-17, FR-096).
#[derive(Debug)]
pub enum CallRefusal {
    /// FR-096 builds a `RefusalRecord` for this refusal, kernel or family
    /// (`kernel_refusal_record`/`CatalogCoded::refusal_record`).
    Record {
        /// The record's catalog code and cause.
        code: CatalogCode,
        /// The record's catalog fields, keyed by the catalog's payload
        /// names.
        fields: BTreeMap<&'static str, String>,
        /// The record's locus, resolved over a supplied source, when it
        /// carries one.
        locus: Option<CallLocus>,
        /// Where the outcome arose, when known.
        location: Option<Location>,
    },
    /// A family cause with no FR-096 key-table row: its catalog code and
    /// cause, no fields.
    Family {
        /// The cause's catalog code and cause.
        code: CatalogCode,
        /// Where the outcome arose, when known.
        location: Option<Location>,
    },
}

impl CallRefusal {
    /// The ADR-013 O-16 category of the record's or cause's typed code
    /// (FR-100): refusal, unsupported for a profile-gated construct, or
    /// incomplete for an exhausted resource. A code naming no native `Code`
    /// is a refusal.
    pub fn category(&self) -> Category {
        let (Self::Record { code, .. } | Self::Family { code, .. }) = self;
        Code::from_code(code.code()).map_or(Category::Refusal, Code::category)
    }
}

/// FR-277's stopped outcome for `execute`: the bound, deadline or
/// cancellation that stopped the call, with everything the caller needs to
/// raise the bound. A stop has no verdict.
#[derive(Debug)]
pub struct CallIncomplete {
    /// The common stop record: its cause, the setting that raises the bound,
    /// the configured bound and what was needed.
    pub stop: StopRecord,
    /// Where the outcome arose, when the evaluation knows.
    pub location: Option<Location>,
}

impl CallIncomplete {
    /// The setting that raises this bound at every entry point (FR-255), when
    /// the stop has one; a cancellation has none.
    #[must_use]
    pub fn setting_name(&self) -> Option<&'static str> {
        self.stop.setting
    }
}
