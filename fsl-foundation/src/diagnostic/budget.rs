// SPDX-License-Identifier: AGPL-3.0-or-later
//! A reached caller-owned limit, including model normalization and population
//! admission limits and the intake document size limit (FR-255 Behavior 1).

use alloc::{collections::BTreeMap, string::String};

use super::{Code, LimitExceeded};
use crate::Setting;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
use ix_trace_rs::implements;

/// A caller-budget ceiling that was reached: the setting that raises it, the
/// effective limit, and the size or visit count that did not fit.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct BudgetDenial {
    setting: Setting,
    limit: u64,
    actual: u128,
}

impl BudgetDenial {
    /// A named limit and the count that would have been needed to proceed.
    #[implements("FR-255-AC-1", "FR-255-AC-9")]
    pub fn size(setting: Setting, limit: u64, actual: u128) -> Self {
        Self {
            setting,
            limit,
            actual,
        }
    }

    /// The setting that raises the limit.
    pub fn setting(&self) -> Setting {
        self.setting
    }

    /// The effective limit.
    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// The size or visit count that did not fit.
    pub fn actual(&self) -> u128 {
        self.actual
    }

    /// The diagnostic catalog code for the named limit.
    pub fn catalog_code(&self) -> CatalogCode {
        let cause = match self.setting {
            Setting::IntakeInputBytes | Setting::ExtractionLines => "intake-limit-exceeded",
            _ => self.setting.kind().catalog_cause(),
        };
        CatalogCode::new(self.code().as_str(), cause)
    }

    /// The native diagnostic code for the named limit.
    pub fn code(&self) -> Code {
        match self.setting {
            Setting::IntakeInputBytes | Setting::ExtractionLines => Code::ResourceExhausted,
            _ => Code::StageLimitExceeded,
        }
    }

    /// The catalog payload (FR-255 Behavior 1): `kind`, `bound`, `actual`
    /// and `setting`.
    pub fn catalog_fields(&self) -> BTreeMap<&'static str, String> {
        LimitExceeded::new(self.setting, self.limit, self.actual)
            .catalog_fields()
            .unwrap_or_default()
    }

    /// Write the caller-owned limit through the native diagnostic formatter.
    /// # Errors
    /// The original caller or native formatter stop.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    pub fn project_catalog_fields(
        &self,
        output: &mut filament_semantic_value::catalog::projection::FieldFormatter<'_>,
    ) -> Result<Option<()>, filament_semantic_value::catalog::projection::ProjectionFailure> {
        LimitExceeded::new(self.setting, self.limit, self.actual).project_catalog_fields(output)
    }
}
