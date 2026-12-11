// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a refused or incomplete call records (FR-100, FR-277): the data the
//! spine's `run` returns and the outcome document reads.

use std::collections::BTreeMap;

use filament_exact::{Incomplete, Integer};
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::diagnostic::Code;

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

/// FR-277's accounting-limit outcome for `execute`: the counter that could
/// not take its charge, with everything the caller needs to raise it.
#[derive(Debug)]
pub struct CallIncomplete {
    /// The kernel's incomplete record: the limit kind, the configured
    /// value, the counter before the denied charge, the denied amount and
    /// the charge point.
    pub record: Incomplete,
    /// Where the outcome arose, when the evaluation knows.
    pub location: Option<Location>,
}

impl CallIncomplete {
    /// The limit field reported for this incomplete call. Scalar accounting
    /// limits retain their counter name; the session limit reports its
    /// qualified setting name.
    pub fn limits_field(&self) -> &'static str {
        crate::limits::AccountingLimits::limit_field(self.record.limit_kind)
    }

    /// The setting that raises this bound at every entry point (FR-255
    /// Behavior 9): the exhausted counter's.
    pub fn setting(&self) -> Option<fsl_foundation::AccountingSetting> {
        crate::limits::AccountingLimits::setting_of(self.record.limit_kind)
    }

    /// The setting name, including `evaluation.live_occurrences`, which is
    /// configured outside the ten scalar accounting settings.
    #[must_use]
    pub fn setting_name(&self) -> &'static str {
        crate::limits::AccountingLimits::setting_name(self.record.limit_kind)
    }

    /// The counter at the failed charge: what the counter would have
    /// reached had the charge been admitted.
    pub fn counter(&self) -> Integer {
        let consumed = Integer::from(self.record.consumed);
        if self.record.limit_kind.is_cumulative() {
            consumed.add(&self.record.next_charge)
        } else {
            self.record.next_charge.clone()
        }
    }
}
