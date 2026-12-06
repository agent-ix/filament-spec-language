// SPDX-License-Identifier: AGPL-3.0-or-later
//! A reached ceiling of a caller's budget: the `resource_exhausted` record
//! FR-255 Behavior 1 gives `ModelNormalizationLimitsV1`,
//! `PopulationAdmissionLimitsV1` (ADR-014 section 1) and the intake byte
//! limit (FR-255 Behavior 1, FR-260 item 5). One builder serves every producer, so the field set is
//! written once.

use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, string::ToString};

use super::LimitExceeded;
use crate::setting::CountKind;
use crate::Setting;
use filament_semantic_value::catalog::CatalogCoded;
use ix_trace_rs::implements;

/// The stage and accounting contract that own a budget.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct BudgetOwner {
    /// The stage whose meter was charged.
    pub stage: &'static str,
    /// The accounting contract that defines the limits.
    pub accounting_contract: &'static str,
}

/// The denied charge a meter ceiling retains.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DeniedCharge {
    /// The budget's owner.
    pub owner: BudgetOwner,
    /// The counter whose limit was reached (`work_units`, `ancestor_steps`).
    pub limit_kind: &'static str,
    /// The named point that asked for the charge.
    pub charge_point: &'static str,
    /// The counter's value before the denied charge.
    pub consumed: u64,
    /// The denied amount: what the step adds for a cumulative counter, the
    /// size the step reaches for a high-water one
    /// ([`Setting::count_kind`]).
    pub next_charge: u64,
}

/// A caller-budget ceiling that was reached: the setting that raises it, the
/// effective limit, and the count the refused step would have reached.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct BudgetDenial {
    setting: Setting,
    limit: u64,
    actual: u128,
    charge: Option<DeniedCharge>,
}

impl BudgetDenial {
    /// A size ceiling (intake's document bytes): no charge is retained, and
    /// the record is the one a stage limit carries (`kind`, `bound`,
    /// `actual`, `setting`; FR-255 Behavior 1).
    pub fn size(setting: Setting, limit: u64, actual: u128) -> Self {
        Self {
            setting,
            limit,
            actual,
            charge: None,
        }
    }

    /// A denied meter charge: for a cumulative counter `charge.next_charge`
    /// more on top of `charge.consumed` would pass `limit`; for a high-water
    /// counter the size `charge.next_charge` passes it.
    #[implements("FR-255-AC-46")]
    pub fn charge(setting: Setting, limit: u64, charge: DeniedCharge) -> Self {
        Self {
            setting,
            limit,
            actual: match setting.count_kind() {
                CountKind::Cumulative => {
                    u128::from(charge.consumed) + u128::from(charge.next_charge)
                }
                CountKind::HighWater => u128::from(charge.next_charge),
            },
            charge: Some(charge),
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

    /// The count the refused step would have reached.
    pub fn actual(&self) -> u128 {
        self.actual
    }

    /// The catalog payload (FR-255 Behavior 1). A size ceiling carries
    /// `kind`, `bound`, `actual` and `setting`. A denied charge
    /// (`insufficient-next-charge`) carries `setting`, `limit` (FR-272's
    /// canonical name for the effective limit), `actual`, `stage`,
    /// `accounting_contract`, `limit_kind`, `consumed`, `next_charge` and `charge_point`.
    pub fn catalog_fields(&self) -> BTreeMap<&'static str, String> {
        let Some(charge) = &self.charge else {
            return LimitExceeded::new(self.setting, self.limit, self.actual)
                .catalog_fields()
                .unwrap_or_default();
        };
        let mut fields = BTreeMap::from([
            ("setting", self.setting.name().to_owned()),
            ("limit", self.limit.to_string()),
            ("actual", self.actual.to_string()),
        ]);
        fields.extend([
            ("stage", charge.owner.stage.to_owned()),
            (
                "accounting_contract",
                charge.owner.accounting_contract.to_owned(),
            ),
            ("limit_kind", charge.limit_kind.to_owned()),
            ("consumed", charge.consumed.to_string()),
            ("next_charge", charge.next_charge.to_string()),
            ("charge_point", charge.charge_point.to_owned()),
        ]);
        fields
    }

    /// Write the original fixed caller-budget record through its native owner.
    /// # Errors
    /// The original caller or native formatter stop, without a legacy map copy.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    pub fn project_catalog_fields(
        &self,
        output: &mut filament_semantic_value::catalog::projection::FieldFormatter<'_>,
    ) -> Result<Option<()>, filament_semantic_value::catalog::projection::ProjectionFailure> {
        let Some(charge) = &self.charge else {
            return LimitExceeded::new(self.setting, self.limit, self.actual)
                .project_catalog_fields(output);
        };
        output.text("setting", self.setting.name())?;
        output.field("limit", &mut |out| out.unsigned(u128::from(self.limit)))?;
        output.field("actual", &mut |out| out.unsigned(self.actual))?;
        output.text("stage", charge.owner.stage)?;
        output.text("accounting_contract", charge.owner.accounting_contract)?;
        output.text("limit_kind", charge.limit_kind)?;
        output.field("consumed", &mut |out| {
            out.unsigned(u128::from(charge.consumed))
        })?;
        output.field("next_charge", &mut |out| {
            out.unsigned(u128::from(charge.next_charge))
        })?;
        output.text("charge_point", charge.charge_point)?;
        Ok(Some(()))
    }
}

#[cfg(test)]
mod tests {
    use super::{BudgetDenial, BudgetOwner, DeniedCharge};
    use crate::Setting;
    use ix_trace_rs::trace;

    fn denied(setting: Setting, consumed: u64, next_charge: u64) -> BudgetDenial {
        BudgetDenial::charge(
            setting,
            10,
            DeniedCharge {
                owner: BudgetOwner {
                    stage: "test",
                    accounting_contract: "test",
                },
                limit_kind: "test",
                charge_point: "test",
                consumed,
                next_charge,
            },
        )
    }

    #[trace("FR-255-AC-46")]
    #[test]
    fn a_denied_high_water_charge_reports_its_size_and_a_cumulative_one_its_total() {
        for setting in [
            Setting::ModelDeclarationRecords,
            Setting::ModelDerivationFacts,
            Setting::ModelEffectiveDeclarations,
            Setting::ModelDispatchCandidates,
            Setting::AdmissionPopulationMembers,
        ] {
            assert_eq!(denied(setting, 10, 11).actual(), 11, "{setting:?}");
        }
        for setting in [
            Setting::ModelWorkUnits,
            Setting::ModelFamilySteps,
            Setting::AdmissionWorkUnits,
        ] {
            assert_eq!(denied(setting, 8, 3).actual(), 11, "{setting:?}");
        }
    }
}
